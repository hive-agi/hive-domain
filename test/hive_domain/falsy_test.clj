(ns hive-domain.falsy-test
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.test.check.clojure-test :refer [defspec]]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]
            [hive-domain.boundary :as boundary]
            [hive-domain.case-export :as cases]
            [hive-domain.check-machine :as check-machine]
            [hive-domain.core :as domain]
            [hive-domain.expr :as expr]
            [hive-domain.mutate :as mutate]
            [hive-domain.transition :as transition]
            [hive-domain.mutate.redundancy :as redundancy]
            [hive-domain.expr.collection :as collection]
            [hive-domain.emit.recife :as recife]
            [hive-domain.refine.lower :as lower]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private flag [:get [:var :state] :flag])

(deftest boundary-keeps-falsy-members-and-edges
  (let [states [{:flag nil} {:flag false} {:flag true}]]
    (doseq [member [false nil]]
      (is (= [{:flag member}] (boundary/boundary-cases [:in flag #{member}] states))))
    (is (= [{:flag true} {:flag nil}] (boundary/boundary-cases [:= flag true] states)))
    (is (= [{:flag nil} {:flag false}] (boundary/boundary-cases [:= flag nil] states)))
    (is (= [{:flag nil} {:flag false}] (boundary/boundary-cases [:not= flag [:literal nil]] states)))
    (is (= [{:flag false}] (boundary/boundary-cases [:= flag false] [{:flag false}])))))

(def ^:private law-id :falsy/invariant)
(def ^:private machine-id :falsy/machine)
(def ^:private state {:flag true})
(def ^:private spec
  {:domain/id :falsy/v1
   :types {:falsy/state [:map {:closed true} [:flag :boolean]]}
   :laws {law-id {:kind :invariant :params {:state :falsy/state} :assert false}}
   :machines {machine-id {:state :falsy/state :initial state :terminal true
                          :state-domain [state] :invariants [law-id] :transitions {}}}})

(deftest machine-check-rejects-a-bare-false-invariant
  (doseq [assertion [false [:literal false]]]
    (let [declared (assoc-in spec [:laws law-id :assert] assertion)
          {:keys [valid? errors]} (domain/check declared)
          normalized (domain/normalize declared)
          ctx (check-machine/context normalized machine-id (get-in normalized [:machines machine-id]))]
      (is (false? valid?))
      (is (some #(= {:subject [machine-id :initial law-id] :reason :initial-violates-invariant}
                    (select-keys % [:subject :reason]))
                errors))
      (is (empty? (#'check-machine/invariant-states ctx [state]))))))

(deftest case-export-keeps-a-present-falsy-assertion
  (let [artifact {:machines {machine-id {:state-domain [state] :invariants [law-id]}}}]
    (doseq [law [{:assert false :expression true} {:assert nil :expression true}
                 {:assert false} {:expression false} {:expression nil}]]
      (is (= [{:state state :valid? false}]
             (cases/state-validity (assoc-in artifact [:laws law-id] law) machine-id))))
    (is (= [{:state state :valid? true}]
           (cases/state-validity (assoc-in artifact [:laws law-id] {}) machine-id)))))

(deftest a-false-premise-is-not-an-absent-premise
  (let [law (get-in spec [:laws law-id])
        declaring (fn [law] (assoc (dissoc spec :machines) :laws {law-id law}))
        predicate (fn [law] (get-in (domain/compile-unchecked (domain/normalize (declaring law)))
                                    [:laws law-id :runtime :predicate]))]
    (doseq [premise [false [:literal false] nil]
            :let [premised (assoc law :when premise)]]
      (is (true? ((predicate premised) {:state state})))
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"premise-never-holds"
                            (domain/law-predicate (declaring premised) law-id))))
    (is (false? ((predicate law) {:state state})))
    (is (false? ((domain/law-predicate (declaring law) law-id) {:state state})))))

(deftest computed-integer-membership-refuses-falsy-members
  (doseq [member [false nil]]
    (is (= {:reason :non-integer-literal :value member}
           (expr/ansatz-refusal [:in [:+ [:var :x] 1] #{member}]))))
  (is (nil? (expr/ansatz-refusal [:in [:+ [:var :x] 1] #{0 1}]))))

(deftest dropping-one-conjunct-keeps-nil
  (is (= [:and nil true] (mutate/without-conjunct [nil true false] 2)))
  (is (nil? (mutate/without-conjunct [nil false] 1)))
  (is (false? (mutate/without-conjunct [nil false] 0)))
  (let [id :falsy/step
        declaration {:state-domain [state] :input-domain [nil]}
        machine (fn [transition] {:transitions {id transition}})
        mutants #(mutate/guard-mutants (machine %))
        claims #(redundancy/obligations {:machines {machine-id (machine %)}} machine-id)
        enabled? #(transition/enabled? (get-in % [:machine :transitions id]) state nil)]
    (testing "retaining nil disables the mutant; dropping nil can enable it"
      (let [guarded (assoc declaration :guard [:and nil true])
            [dropped-nil dropped-true] (mutants guarded)
            claim (first (filter #(= 1 (:conjunct %)) (vals (claims guarded))))]
        (is (true? (enabled? dropped-nil)))
        (is (false? (enabled? dropped-true)))
        (is (= {:rest nil :expression [:implies nil true]}
               (select-keys claim [:rest :expression])))))
    (testing "present nil and false are guard expressions, not omitted guards"
      (doseq [guard [nil false]
              :let [guarded (assoc declaration :guard guard)]]
        (is (true? (enabled? (first (mutants guarded)))))
        (is (= [guard] (mapv :removed (vals (claims guarded))))))
      (is (empty? (mutants declaration)))
      (is (empty? (claims declaration))))))

(def ^:private expression-gen
  "Every operator at every argument position over falsy leaves. A quantifier
   ranges over falsy elements or a small range, or over any child, and its
   body may read what it binds."
  (gen/recursive-gen
   (fn [child]
     (let [application (fn [ops arguments]
                         (gen/fmap (fn [[op args]] (into [op] args))
                                   (gen/tuple (gen/elements ops) arguments)))
           elements (gen/one-of [(gen/elements [[:literal []] [:literal [nil]] [:literal [false]]
                                                [:literal [true nil false]]
                                                [:literal [[nil false] []]] [:var :x]])
                                 child])
           bound (gen/one-of [(gen/elements [0 1 2]) child])]
       (gen/one-of
        [(application [:not :-] (gen/tuple child))
         (application [:and :or] (gen/vector child 0 4))
         (application [:implies :in :get :quot :mod] (gen/tuple child child))
         (application [:= :not= :< :<= :> :>= :+ :- :* :min :max] (gen/vector child 2 4))
         (application [:if] (gen/tuple child child child))
         (application [:every :some] (gen/tuple (gen/tuple (gen/return :x) elements) child))
         (application [:every :some] (gen/tuple (gen/tuple (gen/return :k) bound bound) child))
         (application [:count] (gen/tuple elements))
         (application [:nth] (gen/tuple elements bound))])))
   (gen/elements [false true nil 0 1 :flag #{false nil} [:var :state] [:var :x] [:var :k]
                  [:var :missing] [:literal {:flag false}] [:literal [nil false]]])))

(defn- leaf-paths
  "The paths of the leaves of `expression`. The name a quantifier binds is no
   leaf; the sources it ranges over are."
  [expression path]
  (if (or (not (vector? expression)) (#{:literal :var} (first expression)))
    [path]
    (mapcat (fn [operand] (leaf-paths (get-in expression operand) (into path operand)))
            (if (collection/quantifier? (first expression))
              (conj (mapv #(vector 1 %) (range 1 (count (second expression)))) [2])
              (map vector (range 1 (count expression)))))))

(deftest the-generated-expressions-reach-every-argument-position
  (let [application? #(and (vector? %) (not (#{:literal :var} (first %))))
        applications (->> (gen/generate (gen/vector expression-gen 900) 30 20261221)
                          (mapcat #(tree-seq application? collection/children %))
                          (filter application?))
        shape (fn [[op binder :as x]]
                (if (collection/quantifier? op) (count binder) (dec (count x))))
        shapes (reduce (fn [acc x] (update acc (first x) (fnil conj #{}) (shape x)))
                       {} applications)]
    (is (every? expr/expression? applications))
    (is (= (disj expr/operators :literal :var) (set (keys shapes))))
    (doseq [op [:and :or]] (is (= #{0 1 2 3 4} (shapes op)) (str op)))
    (is (= #{1 2 3 4} (shapes :-)))
    (doseq [op [:= :not= :< :<= :> :>= :+ :* :min :max]]
      (is (= #{2 3 4} (shapes op)) (str op)))
    (testing "both binders of both quantifiers"
      (doseq [op [:every :some]] (is (= #{2 3} (shapes op)) (str op))))))

(defn- evaluate-outcome
  [expression]
  (try [:value (expr/evaluate expression {:state state})]
       ;; Generated contexts need not be well typed. The representation must
       ;; make no difference to the value, a fault, or a host exception.
       (catch Exception e [:exception (class e) (ex-data e)])))

(defspec wrapping-falsy-values-at-every-expr-leaf-does-not-change-evaluation 200
  (prop/for-all [expression expression-gen]
    (every? true?
            (for [path (leaf-paths expression [])
                  value [false nil]
                  :let [replace-leaf #(if (empty? path) % (assoc-in expression path %))]]
              (= (evaluate-outcome (replace-leaf value))
                 (evaluate-outcome (replace-leaf [:literal value])))))))

(def ^:private proposition-gen
  "The connectives, quantifiers and membership over true, false and nil, with
   both bindable names read inside and outside their binders."
  (gen/recursive-gen
   (fn [child]
     (let [elements (gen/elements [[:literal []] [:literal [nil]] [:literal [false nil]]
                                   [:literal [nil true]] [:literal [true false]]])
           bound (gen/elements [0 1 2])]
       (gen/one-of
        [(gen/fmap (fn [[op args]] (into [op] args))
                   (gen/tuple (gen/elements [:and :or]) (gen/vector child 0 4)))
         (gen/tuple (gen/return :not) child)
         (gen/tuple (gen/return :implies) child child)
         (gen/tuple (gen/elements [:= :not=]) child child)
         (gen/tuple (gen/return :if) child child child)
         (gen/tuple (gen/return :in) child elements)
         (gen/tuple (gen/elements [:every :some]) (gen/tuple (gen/return :x) elements) child)
         (gen/tuple (gen/elements [:every :some])
                    (gen/tuple (gen/return :k) bound bound) child)])))
   (gen/elements [false true nil [:literal false] [:literal nil] [:var :x] [:var :k]])))

(defspec generated-clojure-reads-falsy-operands-as-the-evaluator-does 1000
  (prop/for-all [expression proposition-gen
                 x (gen/elements [nil false true])
                 k (gen/elements [nil false 0])]
    (let [state (gensym "state")]
      (= (expr/evaluate expression {:x x :k k})
         ((eval (list 'fn ['x 'k] (recife/expression-form expression {:x 'x :k 'k}))) x k)
         ((eval (list 'fn [state] (#'lower/walk-expr state expression))) {:x x :k k})))))
