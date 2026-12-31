(ns hive-domain.emitted-names-test
  "No variable of a tree or a law shadows what the emitted code calls: every
   operator, macro and library function is a qualified symbol or a special form."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.emit.recife :as recife]
            [hive-domain.examples.refine :as rf]
            [hive-domain.expr :as expr]
            [hive-domain.refine.lower :as lower]
            [hive-domain.refine.assigned :as assigned]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- v [x] [:var x])

(defn- heads
  "The symbols `form` calls: the first of every list outside a quote."
  [form]
  (cond
    (and (seq? form) (= 'quote (first form))) #{'quote}
    (coll? form) (into (if (and (seq? form) (symbol? (first form))) #{(first form)} #{})
                       (mapcat heads) form)
    :else #{}))

(defn- capturable [form]
  (into (sorted-set) (remove #(or (qualified-symbol? %) (special-symbol? %))) (heads form)))

;; --------------------------------------------------------------- expressions

(def ^:private expressions
  "Operator -> an expression over the integers `a` and `b` that uses it."
  {:+ [:+ (v :a) (v :b)] :- [:- (v :a) (v :b)] :* [:* (v :a) 2]
   :min [:min (v :a) (v :b)] :max [:max (v :a) (v :b)]
   := [:= (v :a) (v :b)] :not= [:not= (v :a) (v :b)]
   :< [:< (v :a) (v :b)] :<= [:<= (v :a) (v :b)]
   :> [:> (v :a) (v :b)] :>= [:>= (v :a) (v :b)]
   :not [:not [:< (v :a) 1]] :if [:if [:< (v :a) 1] (v :b) 7]
   :get [:get [:literal {0 :zero 1 :one}] (v :a)]
   :and [:and [:< (v :a) 1] [:< (v :b) 1]] :or [:or [:< (v :a) 1] [:< (v :b) 1]]
   :nullable-and [:and [:if [:< (v :a) 1] nil true] [:< (v :b) 1]]
   :implies [:implies [:< (v :a) 1] [:< (v :b) 1]]
   :in [:in (v :a) #{0 2}] :count [:count [:literal [1 2]]]
   :nth [:nth [:literal [5 6 7 8]] (v :a)]
   :every [:every [:x [:literal [1 2]]] [:< (v :a) (v :x)]]
   :some [:some [:x 0 (v :b)] [:= (v :a) (v :x)]]})

(def ^:private recife-only
  {:quot [:quot (v :a) 2] :mod [:mod (v :a) 2]})

(def ^:private inputs (for [a (range 4) b (range 4)] {:a a :b b}))

;; -------------------------------------------------------------------- trees

(defn doubled "The function behind `:user/doubled`." [k] (* 2 k))

(def ^:private contracts
  {:user/doubled {:params [:k] :pre true :post true :frame #{:n}
                  :effect {:n [:+ (v :k) 1]} :result [:* 2 (v :k)]
                  :impl `doubled}})

(def ^:private statements
  "Every kind of statement over `a` and `b`, writing `y`."
  {:case [:case [[:< (v :a) (v :b)] [:assign {:y 1}]] [[:>= (v :a) (v :b)] [:assign {:y (v :b)}]]]
   :seq-loop [:seq [:assign {:i (v :a) :y (v :b)}] true
              [:loop {:guard [:> (v :i) 0] :inv true :variant (v :i)
                      :body [:assign {:i [:- (v :i) 1] :y [:+ (v :y) 1]}]}]]
   :call [:seq [:assign {:i 1}] true [:call :user/doubled {:k (v :a)} :into :y]]
   :effect [:seq [:call :user/doubled {:k (v :a)}] true [:assign {:y (v :n)}]]
   :wrapped [:weaken true [:strengthen true [:seq [:skip] true [:assign {:y (v :a)}]]]]})

(defn- tree
  "`stmt` as a complete tree that returns `y`; `shadow` is one more argument."
  [stmt shadow]
  {:pre [:not= (v shadow) :none] :post true :result (v :y) :stmt stmt
   :frame (into (assigned/writes {:stmt stmt})
                (assigned/effect-writes {:stmt stmt} contracts))})

(defn- definition [sym triple]
  (second (:form (lower/expansion sym triple {:contracts contracts :require-stamp :unproven}))))

(defn- all-trees [shadow]
  (concat (for [[op e] expressions] [op (tree [:assign {:y e}] shadow)])
          (for [[kind stmt] statements] [kind (tree stmt shadow)])))

(defn- outcome [f]
  (try (f)
       (catch clojure.lang.ExceptionInfo e (or (expr/fault-key (ex-data e)) (ex-data e)))
       (catch Throwable e [(class e) (ex-message (or (ex-cause e) e))])))

(defn- ended
  "What `f` returns, or `:no-end`: a loop whose `-` is shadowed runs for ever."
  [f]
  (let [answer (promise)]
    (doto (Thread. ^Runnable (fn [] (deliver answer (f)))) (.setDaemon true) (.start))
    (deref answer 5000 :no-end)))

(defn- interpreted [triple state]
  (let [final (rf/run (:stmt triple) state {:contracts contracts})]
    (if (rf/fault final) final (outcome #(expr/evaluate (:result triple) final)))))

;; ------------------------------------------------------------------- tests

(def ^:private names
  "What the emitted code calls, and the forms its macros expand to."
  '[+ - * min max = not= < <= > >= not if get and or quot mod assoc cond let
    loop recur fn defn quote do def var let* loop* fn* true? kleene-operands
    kleene-fold checked-collection member? consequent-value doubled note!])

(deftest every-emitted-call-is-qualified-or-a-special-form
  (testing "defrefined"
    (doseq [[label triple] (all-trees :other)
            :let [form (:form (lower/expansion 'f triple {:contracts contracts
                                                          :require-stamp :unproven}))]]
      (is (= #{} (capturable form)) (str label))
      (is (every? (set names) (map (comp symbol name) (heads form)))
          (str label " calls what `names` does not list: " (heads form)))))
  (testing "a Recife law"
    (doseq [[op e] (merge expressions recife-only)]
      (is (= #{} (capturable (recife/expression-form e '{:a a :b b}))) (str op))))
  (testing "the forms around a Recife machine"
    (doseq [plan [{:initial {:n 0} :transitions {}}
                  {:initial {:n 0} :transitions {} :terminal [:= (v :state) 0]}
                  {:initial {:n 0}
                   :transitions {:t/go {:state-domain [{:n 0}] :input-domain [:go] :fairness :weak}}}]]
      (is (= #{} (capturable (recife/process-support-forms 'fixture.model plan)))))))

(defn- using
  "The `entries` whose emitted code calls `n`; one of them for a name that only
   an expanded macro calls."
  [n entries emit]
  (or (seq (filter #(contains? (into #{} (map (comp symbol name)) (heads (emit %))) n) entries))
      (take 1 entries)))

(deftest an-argument-named-like-a-call-does-not-shadow-it
  (doseq [n names]
    (testing (str "defrefined, argument " n)
      (doseq [[label triple] (using n (all-trees (keyword n)) #(definition 'f (second %)))
              :let [form (definition 'f triple)
                    f (outcome #(eval (list* `fn (drop 2 form))))
                    arguments (map keyword (nth form 2))
                    state (fn [s] (assoc s (keyword n) :p :n 0))]]
        (if-not (fn? f)
          (is (fn? f) (pr-str [label f]))
          (is (= (mapv #(interpreted triple (state %)) inputs)
                 (ended (fn [] (mapv (fn [s] (outcome #(apply f (map (state s) arguments))))
                                     inputs))))
              (str label)))))
    (testing (str "Recife, variable " n)
      (doseq [[op e] (using n (merge expressions recife-only)
                            #(recife/expression-form (second %) '{:a a :b b}))
              :let [form (recife/expression-form e {:a 'a :b 'b (keyword n) n})
                    f (outcome #(eval (list `fn ['a 'b n] form)))]]
        (if-not (fn? f)
          (is (fn? f) (pr-str [op f]))
          (is (= (for [s inputs] (outcome #(expr/evaluate e s)))
                 (for [{:keys [a b]} inputs] (outcome #(f a b :p))))
              (str op)))))))

(deftest a-function-named-like-an-operator-does-not-call-itself
  (doseq [n '[min not assoc cond let]
          :let [scratch (create-ns (gensym "hive-domain.emitted-names-test.scratch"))]]
    (try
      (binding [*ns* scratch]
        (let [triple (tree [:case [[:not [:< (v :a) (v :b)]] [:assign {:y [:min (v :a) 2]}]]
                            [[:< (v :a) (v :b)] [:assign {:y 0}]]] :other)
              f (outcome #(deref (eval (:form (lower/expansion n triple {:require-stamp :unproven})))))]
          (is (fn? f) (pr-str [n f]))
          (when (fn? f)
            (is (= [2 0] [(f 3 1 :p) (f 1 3 :p)]) (str n)))))
      (finally (remove-ns (ns-name scratch))))))
