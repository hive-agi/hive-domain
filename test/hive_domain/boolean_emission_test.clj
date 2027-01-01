(ns hive-domain.boolean-emission-test
  "Emitted `:and` and `:or`: ordinary Clojure where no operand can be nil, the
   three-valued call everywhere else, and one meaning for both."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.walk :as walk]
            [hive-domain.emit.recife :as recife]
            [hive-domain.expr :as expr]
            [hive-domain.expr.collection :as collection]
            [hive-domain.refine.lower :as lower]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private kleene `collection/kleene-operands)

(defn- outcome
  "What `f` returns, or the reason of the fault it throws."
  [f & args]
  (try [:value (apply f args)]
       (catch clojure.lang.ExceptionInfo e [:fault (expr/fault-key (ex-data e))])))

(defn- evaluated [expression environment]
  (let [value (expr/evaluate expression environment)]
    (if (expr/fault? value) [:fault (expr/fault-key value)] [:value value])))

(defn- emitted [expression]
  (recife/expression-form expression {:x 'x :y 'y}))

(defn- function [form] (eval (list 'fn '[x y] form)))

(defn- three-valued
  "The outermost fold of `expression` as the three-valued call."
  [expression]
  (collection/operator-form expression (fn [_ operand] (emitted operand))))

(def ^:private fault [:= [:nth [:literal []] 0] 1])

(def ^:private boolean-operands
  "Operands that are true or false, or throw, whatever `x` and `y` are."
  [true false [:literal true] [:= [:var :x] true] [:not [:var :x]] [:not= [:var :y] nil]
   [:in [:var :y] #{true nil}] [:if [:var :x] [:= [:var :y] false] false]
   [:implies [:var :x] [:= [:var :y] true]]
   [:and [:not [:var :x]] [:not [:var :y]]] [:or] fault])

(def ^:private nullable-operands
  "Operands that can be nil."
  [nil [:literal nil] [:var :x] [:implies true [:var :y]] [:if [:var :x] nil true]
   [:get [:literal {true nil false true}] [:var :x]] [:nth [:literal [nil true]] 0]
   [:every [:e [:literal [true nil]]] [:var :e]]
   [:some [:e [:literal [false nil]]] [:var :e]] [:and [:var :x] true]])

(defn- operand-lists [operands]
  (concat [[]] (map vector operands)
          (for [a operands b operands] [a b])
          (for [a operands b operands c [[:not [:var :x]] fault]] [a b c])))

(deftest both-emissions-mean-what-the-evaluator-means
  (doseq [op [:and :or]
          operands (operand-lists boolean-operands)
          :let [expression (into [op] operands)
                form (emitted expression)
                plain (function form)
                checked (function (three-valued expression))]]
    (is (= (if (seq operands) (symbol "clojure.core" (name op)) kleene) (first form))
        (pr-str expression))
    (doseq [x [true false nil] y [true false nil]
            :let [expected (evaluated expression {:x x :y y})]]
      (is (= expected (outcome plain x y) (outcome checked x y))
          (pr-str [expression x y])))))

(deftest an-operand-that-can-be-nil-keeps-the-three-valued-call
  (doseq [op [:and :or] operand nullable-operands other [true false [:not [:var :y]] fault]
          operands [[operand other] [other operand]]
          :let [expression (into [op] operands)
                form (emitted expression)
                f (function form)]]
    (is (= kleene (first form)) (pr-str expression))
    (doseq [x [true false nil] y [true false nil]]
      (is (= (evaluated expression {:x x :y y}) (outcome f x y))
          (pr-str [expression x y])))))

(defn- heads
  "The folds `form` calls."
  [form]
  (into #{} (comp (filter seq?) (map first) (filter #{kleene 'clojure.core/and 'clojure.core/or}))
        (tree-seq coll? seq form)))

(deftest a-large-form-keeps-the-call-throughout
  (doseq [op [:and :or]
          :let [fold (fn [n] (into [op] (repeat n [:= [:var :x] true])))
                folds (fn [n] (into [:=] (repeat n (fold 15))))
                plain #{(symbol "clojure.core" (name op))}]]
    (is (= plain (heads (emitted (fold 20))) (heads (emitted (folds 2)))))
    (doseq [[label large] {"one fold with many operands" (fold 1000)
                           "many small folds in one method" (folds 150)}
            :let [form (emitted large)
                  f (function form)]]
      (is (= #{kleene} (heads form)) label)
      (doseq [x [true false]]
        (is (= (expr/evaluate large {:x x}) (f x nil)) label)))))

;; ------------------------------------------------- declared arguments

(def ^:private domain
  {:domain/id :emission/v1 :laws {} :machines {} :operations {}
   :types {:emission/flag {:schema :boolean}
           :emission/alias {:schema :emission/flag}
           :emission/maybe {:schema [:maybe :boolean]}
           :emission/any {:schema :any}}})

(defn- v [x] [:var x])

(defn- body
  "The `defn` a tree that runs `stmt` and returns `result` lowers to."
  ([result options] (body result #{} [:skip] options))
  ([result frame stmt options]
   (second (:form (lower/expansion 'refined
                                   {:pre true :post true :frame frame :result result :stmt stmt}
                                   (merge {:domain domain :require-stamp :unproven} options))))))

(defn- run [form] (eval (list* 'fn (drop 2 form))))

(deftest a-declared-boolean-argument-is-read-plainly
  (let [both [:and (v :a) (v :b)]
        flags {:a :emission/flag :b :emission/flag}]
    (is (= '#{clojure.core/and} (heads (body both {:vars flags}))))
    (is (= '#{clojure.core/and} (heads (body both {:vars (assoc flags :b :emission/alias)}))))
    (doseq [[label options]
            {"nothing is declared" {}
             "one can be nil" {:vars (assoc flags :b :emission/maybe)}
             "one is anything" {:vars (assoc flags :b :emission/any)}
             "only the samples are boolean" {:values {:a [true false] :b [true false]}}}]
      (is (= #{kleene} (heads (body both options))) label))
    (testing "over every declared value the two functions agree"
      (doseq [op [:and :or]
              :let [fast (run (body [op (v :a) (v :b)] {:vars flags}))
                    checked (run (body [op (v :a) (v :b)] {}))]
              a [true false] b [true false]]
        (is (= (expr/evaluate [op a b] {}) (fast a b) (checked a b)))))))

(deftest a-variable-the-tree-can-change-is-not-read-plainly
  (let [flags {:vars {:a :emission/flag :b :emission/flag}}
        both [:and (v :a) (v :b)]]
    (testing "written by an assignment, so nil before it"
      (is (= #{kleene} (heads (body both #{:b} [:assign {:b (v :a)}] flags)))))
    (testing "written by the effect of a call"
      (is (= #{kleene}
             (heads (body both #{:b} [:call :user/clear {}]
                          (assoc flags :contracts
                                 {:user/clear {:params [] :pre true :post true
                                               :frame #{:b} :effect {:b nil}}}))))))
    (testing "shadowed by a quantifier, where it is an argument as well"
      (let [e [:or [:not (v :a)] [:some [:a [:literal [nil]]] both]]
            form (body e flags)]
        (is (= #{kleene} (heads form)))
        (doseq [a [true false] b [true false]]
          (is (= (expr/evaluate e {:a a :b b}) ((run form) a b)) (pr-str [a b])))))))

(deftest a-large-tree-keeps-the-call-throughout
  (let [tree (fn [branches]
               (into [:case]
                     (for [b (range branches)]
                       [(into [:and] (for [x [:p :q :r]] [:= (v x) b])) [:assign {:y b}]])))]
    (is (= '#{clojure.core/and} (heads (body (v :y) #{:y} (tree 3) {}))))
    (is (= #{kleene} (heads (body (v :y) #{:y} (tree 40) {}))))))

(deftest an-argument-named-after-the-macro-does-not-capture-it
  (let [f (run (body [:and (v :and) (v :or)]
                     {:vars {:and :emission/flag :or :emission/flag}}))]
    (is (true? (f true true)))
    (is (false? (f true false)))))

(deftest a-quantified-tree-expands-to-the-same-locals-twice
  (let [expand #(walk/postwalk
                 (fn [x] (if (and (symbol? x) (re-matches #"state-arg\d+" (name x))) 'state x))
                 (body [:every [:x (v :xs)] [:some [:k 0 2] [:= (v :x) (v :k)]]] {}))]
    (is (= (expand) (expand)))))
