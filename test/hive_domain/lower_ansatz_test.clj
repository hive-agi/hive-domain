(ns hive-domain.lower-ansatz-test
  "The Ansatz lowering: linear integer laws lower to a theorem over `Int`
   binders with their schema bounds as antecedents; everything else is refused
   with a reason rather than approximated."
  (:require [clojure.set :as set]
            [clojure.test :refer [deftest is testing]]
            [clojure.walk :as walk]
            [clojure.test.check.clojure-test :refer [defspec]]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]
            [hive-domain.expr :as expr]
            [hive-domain.lower.ansatz :as lower]
            [hive-domain.lower.bounds :as bounds]
            [hive-test.trifecta :refer [deftrifecta]]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def due [:state :bazaar.parcela/due-cents])
(def paid [:state :bazaar.parcela/paid-cents])

(def balance
  [:>= [:- [:get [:var :state] :bazaar.parcela/due-cents]
        [:get [:var :state] :bazaar.parcela/paid-cents]]
   0])

(defn- obligation
  ([expression] (obligation :demo/law expression))
  ([law expression] {:law law :status :ready-to-lower :expression expression})
  ([law expression bounds] (assoc (obligation law expression) :bounds bounds)))

(def expressions
  "Expressions covering the fragment and each family of refusal."
  [balance
   [:= [:var :x] 1]
   [:and [:<= [:var :x] 10] [:> [:var :x] 0]]
   [:implies [:> [:var :x] 0] [:>= [:* [:var :x] 2] [:var :x]]]
   [:not [:= [:var :x] 0]]
   [:not= [:var :x] 0]
   [:= [:get [:var :state] :k] [:min 1 2]]
   [:= [:get [:var :state] :k] 1.5]
   [:< [:var :a] [:var :b] [:var :c]]
   [:in [:var :x] 3]
   [:= [:* [:var :x] [:var :y]] 1]
   [:= [:get [:var :a] :x.y] 1]])

(deftrifecta lower-total-and-tagged
  hive-domain.lower.ansatz/lower
  {:golden-path "test/golden/lower_ansatz.edn"
   :cases {:balance (obligation :demo/balance balance)
           :bounded-balance (obligation :demo/bounded balance
                                        {due {:min 0} paid {:min 0 :max 500}})
           :conjunction (obligation :demo/range
                                    [:and [:<= [:var :x] 10] [:> [:var :x] 0]])
           :implication (obligation :demo/implies
                                    [:implies [:> [:var :x] 0]
                                     [:>= [:* [:var :x] 2] [:var :x]]])
           :min-split (obligation :demo/min
                                  [:= [:get [:var :s] :k] [:min 1 2]])
           :max-split (obligation :demo/max
                                  [:>= [:max [:var :x] [:var :y]] [:var :x]])
           :if-split (obligation :demo/if
                                 [:<= [:if [:< [:var :x] 0] 0 [:var :x]] 10])
           :if-proposition (obligation :demo/if-prop
                                       [:if [:< [:var :x] 0] [:= [:var :y] 0] true])
           :chain (obligation :demo/chain [:< [:var :a] [:var :b] [:var :c]])
           :chain-not-equal (obligation :demo/chain-neq [:not= [:var :a] [:var :b] 1])
           :integer-membership (obligation :demo/in [:in [:var :x] #{1 3}])
           :float-refused (obligation :demo/float [:= [:var :x] 1.5])
           :product-refused (obligation :demo/product
                                        [:= [:* [:var :x] [:var :y]] 1])
           :symbolic-member-refused (obligation :demo/symbol
                                                [:in [:+ [:var :x] 1] #{:a}])
           :term-as-proposition-refused (obligation :demo/term [:and [:+ 1 2] true])}
   :gen (gen/fmap obligation (gen/elements expressions))
   :pred (fn [result] (contains? #{:lowered :unsupported} (:status result)))
   :num-tests 50
   :mutations [["always-lowered" (fn [o] {:status :lowered :law (:law o)})]
               ["never-refuses" (fn [o] {:status :lowered :law (:law o)
                                         :prop (:expression o)})]]})

(deftest an-int-fragment-law-lowers-to-a-theorem
  (let [result (lower/lower (obligation :bazaar/nonnegative-balance balance))]
    (is (= :lowered (:status result)))
    (is (= 'bazaar_nonnegative_balance (:theorem result)))
    (is (= '[state_bazaar_parcela_due_cents :- Int
             state_bazaar_parcela_paid_cents :- Int]
           (:params result)))
    (is (= '(>= Int (- state_bazaar_parcela_due_cents
                       state_bazaar_parcela_paid_cents)
                0)
           (:prop result)))
    (is (= '[(omega)] (:tactics result)))
    (testing "the record-to-field weakening is reported, not hidden"
      (is (= {due 'state_bazaar_parcela_due_cents
              paid 'state_bazaar_parcela_paid_cents}
             (:binders result))))
    (testing "a law no schema bounds states no bound"
      (is (not (contains? result :bounds))))))

(deftest schema-bounds-become-leading-antecedents
  (let [result (lower/lower (obligation :demo/bounded balance
                                        {due {:min 0}
                                         paid {:min 0 :max 500}}))]
    (is (= '[state_bazaar_parcela_due_cents :- Int
             state_bazaar_parcela_paid_cents :- Int]
           (:params result)))
    (testing "each bound, in path order, lower before upper"
      (is (= '(=> (>= Int state_bazaar_parcela_due_cents 0)
                  (=> (>= Int state_bazaar_parcela_paid_cents 0)
                      (=> (<= Int state_bazaar_parcela_paid_cents 500)
                          (>= Int (- state_bazaar_parcela_due_cents
                                     state_bazaar_parcela_paid_cents)
                              0))))
             (:prop result))))
    (is (= '[(intro h0) (intro h1) (intro h2) (omega)] (:tactics result)))
    (is (= {due {:min 0} paid {:min 0 :max 500}} (:bounds result))))
  (testing "a negative bound is a negative numeral"
    (is (= '(=> (>= Int x -5) (> Int (+ x 6) 0))
           (:prop (lower/lower (obligation :demo/law [:> [:+ [:var :x] 6] 0]
                                           {[:x] {:min -5}}))))))
  (testing "a bound on a path the law does not read is not stated"
    (let [result (lower/lower (obligation :demo/law [:> [:var :x] 0]
                                          {[:x] {:min 3} [:y] {:min 0}}))]
      (is (= '(=> (>= Int x 3) (> Int x 0)) (:prop result)))
      (is (= {[:x] {:min 3}} (:bounds result))))))

(deftest connectives-lower-to-ansatz-surface-forms
  (let [prop #(:prop (lower/lower (obligation %)))]
    (is (= '(And (<= Int x 10) (> Int x 0))
           (prop [:and [:<= [:var :x] 10] [:> [:var :x] 0]])))
    (is (= '(Or (<= Int x y) (> Int x y))
           (prop [:or [:<= [:var :x] [:var :y]] [:> [:var :x] [:var :y]]])))
    (is (= '(Not (= Int x 0)) (prop [:not= [:var :x] 0])))
    (is (= '(Not (= Int x 0)) (prop [:not [:= [:var :x] 0]])))
    (is (= '(Not (And (< Int x 1) (>= Int y 2)))
           (prop [:not [:and [:< [:var :x] 1] [:>= [:var :y] 2]]])))
    (is (= '(=> (> Int x 0) (>= Int (* x 2) x))
           (prop [:implies [:> [:var :x] 0] [:>= [:* [:var :x] 2] [:var :x]]])))))

(deftest arithmetic-on-numerals-alone-is-computed
  (let [prop #(:prop (lower/lower (obligation %)))]
    (testing "an operator never reaches the prover with only numerals under it"
      (is (= '(< Int x 3) (prop [:< [:var :x] [:+ 1 2]])))
      (is (= '(< Int x -3) (prop [:< [:var :x] [:- 0 3]])))
      (is (= '(< Int x (* 6 y)) (prop [:< [:var :x] [:* 2 3 [:var :y]]])))
      (is (= '(< Int x (+ y 3)) (prop [:< [:var :x] [:+ [:var :y] [:* 3 1]]]))))
    (testing "a numeral after a path stays where the law put it"
      (is (= '(< Int x (+ (+ y 1) 2)) (prop [:< [:var :x] [:+ [:var :y] 1 2]]))))
    (testing "a negative literal is a negative numeral"
      (is (= '(>= Int x -3) (prop [:>= [:var :x] -3]))))))

;; --- constants past `Long` are exact BigInts -------------------------------

;; A law may fold past `Long/MAX_VALUE` (`[:+ Long/MAX_VALUE 1]` is `2^63`), and
;; a schema may bound a path past it. The kernel reads a `N`-suffixed numeral
;; EXACTLY (it elaborates it as `OfNat.ofNat Int 9223372036854775808`) and
;; rejects a bare decimal text with `For input string`, so the suffix is what
;; carries the constant and must survive. Measured on Ansatz 0.2.715; the
;; kernel proofs themselves are pinned in `hive-domain.proof-ansatz-live-test`.

(def ^:private past-long 9223372036854775808N)       ; 2^63, one past the Long range
(def ^:private past-long-neg -9223372036854775808N)  ; -2^63, one past it the other way

(deftest a-folded-constant-past-long-is-an-exact-numeral
  (let [prop #(:prop (lower/lower (obligation %)))]
    (testing "the reader's suffix is kept, and the constant stays an integer"
      (is (= '(= Int x 9223372036854775808N) (prop [:= [:var :x] past-long])))
      (is (instance? clojure.lang.BigInt (last (prop [:= [:var :x] past-long])))))
    (testing "folding past `Long/MAX_VALUE` is exact, not wrapped"
      (is (= '(= Int x 9223372036854775808N)
             (prop [:= [:var :x] [:+ Long/MAX_VALUE 1]])))
      (is (= '(= Int x 18446744073709551614N)
             (prop [:= [:var :x] [:+ Long/MAX_VALUE Long/MAX_VALUE]])))
      (is (= '(= Int x 18446744073709551614N)
             (prop [:= [:var :x] [:* Long/MAX_VALUE 2]])))
      (testing "a product far past it keeps every digit"
        (is (= '(= Int x 85070591730234615847396907784232501249N)
               (prop [:= [:var :x] [:* Long/MAX_VALUE Long/MAX_VALUE]])))))
    (testing "it folds past `Long/MIN_VALUE` the other way"
      (is (= '(= Int x -9223372036854775809N)
             (prop [:= [:var :x] [:- Long/MIN_VALUE 1]]))))))

(deftest a-constant-inside-the-long-range-is-a-plain-long
  (testing "an ordinary law states numerals with no suffix"
    (is (= '(= Int x 5) (:prop (lower/lower (obligation [:= [:var :x] 5])))))
    (is (= '(= Int x 9223372036854775807)
           (:prop (lower/lower (obligation [:= [:var :x] Long/MAX_VALUE])))))
    (is (= '(= Int x -9223372036854775808)
           (:prop (lower/lower (obligation [:= [:var :x] Long/MIN_VALUE]))))))
  (testing "a `BigInt` a `Long` holds is stated as a `Long`, so no stray suffix"
    (is (= '(= Int x 7) (:prop (lower/lower (obligation [:= [:var :x] (bigint 7)])))))
    (is (= '(= Int x -9223372036854775808)
           (:prop (lower/lower (obligation [:= [:var :x] (-' past-long)])))))))

(deftest a-bound-past-long-is-a-numeral-and-a-membership-is-too
  (testing "a schema bound is stated as a numeral, never a raw bound value"
    ;; `-2^63` is one past `Long/MIN_VALUE`, yet a `Long` still holds it, so it
    ;; is stated without the suffix; `2^63` is not, so it keeps one.
    (is (= '(=> (>= Int x 0)
                (=> (<= Int x 9223372036854775808N) (> Int x 0)))
           (:prop (lower/lower (obligation :demo/big-bound [:> [:var :x] 0]
                                           {[:x] {:min 0 :max past-long}})))))
    (is (= '(=> (>= Int x -9223372036854775808) (> Int x 0))
           (:prop (lower/lower (obligation :demo/big-low [:> [:var :x] 0]
                                           {[:x] {:min past-long-neg}}))))))
  (testing "an integer membership keeps its suffix, and still sorts numerically"
    (is (= '(Or (Or (= Int x -9223372036854775808) (= Int x 1))
                (= Int x 9223372036854775808N))
           (:prop (lower/lower (obligation [:in [:var :x]
                                           #{1 past-long-neg past-long}])))))
    (testing "sorting stays numeric: a suffix never sorts as text"
      (is (= '(Or (= Int x -9223372036854775808) (= Int x 9223372036854775808N))
             (:prop (lower/lower (obligation [:in [:var :x]
                                              #{past-long past-long-neg}]))))))))

;; `surface-holds?`, the surface evaluator below, is defined further down.
(declare surface-holds?)

(defn- all-numbers
  "Every number in the surface form `x`, anywhere."
  [x]
  (if (number? x) [x] (mapcat all-numbers (when (coll? x) x))))

(deftest every-emitted-constant-is-an-integer-and-the-surface-holds
  (doseq [law [[:= [:var :x] [:literal past-long]]
               [:> [:+ [:var :x] past-long] past-long]
               [:in [:var :x] #{past-long}]
               [:>= [:max [:var :x] past-long] [:var :x]]
               [:< [:if [:< [:var :x] 0] past-long 0] past-long]]]
    (let [result (lower/lower (obligation :demo/law law))]
      (is (= :lowered (:status result)) (pr-str law))
      (testing "no emitted constant is text the kernel would have to re-read"
        (is (every? integer? (all-numbers (:prop result))) (pr-str (:prop result))))
      (testing "the theorem agrees with the interpreter at a concrete value"
        (is (= (boolean ((expr/compile-predicate law) {:x 3}))
               (boolean (surface-holds? (:prop result) {'x 3})))
            (pr-str (:prop result)))))))

(deftest the-interpreter-and-the-lowering-fold-past-long-alike
  (doseq [[fold exact] [[[:+ Long/MAX_VALUE 1] 9223372036854775808N]
                        [[:* Long/MAX_VALUE 2] 18446744073709551614N]
                        [[:- Long/MIN_VALUE 1] -9223372036854775809N]]]
    (testing (pr-str fold)
      (is (= exact (expr/evaluate fold {})))
      (is (= (list '= 'Int 'x exact)
             (:prop (lower/lower (obligation [:= [:var :x] fold])))))
      (is (true? ((expr/compile-predicate [:= [:var :x] fold]) {:x exact}))))))

(deftest the-script-introduces-antecedents-and-splits-conjunctions
  (let [script #(:tactics (lower/lower (obligation %)))]
    (is (= '[(omega)] (script [:<= [:var :x] [:var :y]])))
    (is (= '[(intro h0) (omega)]
           (script [:implies [:< [:var :x] [:var :y]] [:<= [:var :x] [:var :y]]])))
    (is (= '[(intro h0) (intro h1) (omega)]
           (script [:implies [:< [:var :x] [:var :y]]
                    [:implies [:< [:var :y] [:var :z]]
                     [:< [:var :x] [:var :z]]]])))
    (testing "each half of a conjunction is closed on its own"
      (is (= '[(constructor) (omega) (omega)]
             (script [:and [:<= [:var :x] [:var :x]] [:>= [:var :x] [:var :x]]]))))
    (testing "hypotheses introduced in different halves keep distinct names"
      (is (= '[(intro h0) (constructor) (intro h1) (omega) (omega)]
             (script [:implies [:< [:var :x] [:var :y]]
                      [:and [:implies [:< [:var :y] [:var :z]]
                             [:< [:var :x] [:var :z]]]
                       [:<= [:var :x] [:var :y]]]]))))))

(deftest a-goal-equal-to-an-introduced-hypothesis-closes-by-exact
  ;; A frame obligation: the goal IS the inductive hypothesis, verbatim. `omega`
  ;; must case-split every disjunctive hypothesis in the context before it can
  ;; see that the goal is assumed, which blows its work budget on a large
  ;; machine; `(exact hN)` names the hypothesis, and the kernel still checks the
  ;; term. The match is syntactic on the lowered proposition, never by
  ;; provability, and an out-of-scope hypothesis is never named.
  (let [script #(:tactics (lower/lower (obligation %)))]
    (testing "the goal is the hypothesis itself"
      (is (= '[(intro h0) (exact h0)]
             (script [:implies [:< [:var :x] [:var :y]] [:< [:var :x] [:var :y]]]))))
    (testing "the match is syntactic, not by provability"
      (is (= '[(intro h0) (omega)]
             (script [:implies [:< [:var :x] [:var :y]]
                      [:<= [:var :x] [:var :y]]])))
      (is (= '[(intro h0) (omega)]
             (script [:implies [:< [:var :x] [:var :y]]
                      [:< [:var :y] [:var :x]]])))
      (is (= '[(intro h0) (omega)]
             (script [:implies [:< [:var :x] [:var :y]]
                      [:< [:var :x] [:var :z]]]))))
    (testing "the index is that hypothesis's own, however late it was introduced"
      (is (= '[(intro h0) (intro h1) (exact h0)]
             (script [:implies [:< [:var :x] [:var :y]]
                      [:implies [:< [:var :y] [:var :z]]
                       [:< [:var :x] [:var :y]]]])))
      (is (= '[(intro h0) (intro h1) (exact h1)]
             (script [:implies [:< [:var :x] [:var :y]]
                      [:implies [:< [:var :y] [:var :z]]
                       [:< [:var :y] [:var :z]]]]))))
    (testing "a schema bound is introduced first, so the frame index counts it"
      (is (= '[(intro h0) (intro h1) (exact h1)]
             (:tactics (lower/lower
                        (obligation :demo/frame
                                    [:implies [:< [:var :x] [:var :y]]
                                     [:< [:var :x] [:var :y]]]
                                    {[:x] {:min 0}}))))))
    (testing "a conjunction splits, and each half is closed on its own"
      (is (= '[(constructor) (intro h0) (exact h0) (intro h1) (exact h1)]
             (script [:and [:implies [:< [:var :x] [:var :y]]
                            [:< [:var :x] [:var :y]]]
                      [:implies [:> [:var :x] [:var :z]]
                       [:> [:var :x] [:var :z]]]]))))
    (testing "a hypothesis introduced before a split is in scope in both halves"
      (is (= '[(intro h0) (constructor) (exact h0) (exact h0)]
             (script [:implies [:< [:var :x] [:var :y]]
                      [:and [:< [:var :x] [:var :y]]
                       [:< [:var :x] [:var :y]]]]))))
    (testing "a hypothesis introduced in one half is not in scope in the other"
      (is (= '[(constructor) (intro h0) (exact h0) (intro h1) (omega)]
             (script [:and [:implies [:< [:var :x] [:var :y]]
                            [:< [:var :x] [:var :y]]]
                      [:implies [:> [:var :x] [:var :z]]
                       [:< [:var :x] [:var :y]]]]))))
    (testing "a goal that equals a hypothesis which is not an implication"
      (is (= '[(intro h0) (exact h0)]
             (script [:implies [:or [:< [:var :x] [:var :y]] [:= [:var :x] 3]]
                      [:or [:< [:var :x] [:var :y]] [:= [:var :x] 3]]])))
      (is (= '[(intro h0) (exact h0)]
             (script [:implies [:not [:= [:var :x] 0]]
                      [:not [:= [:var :x] 0]]]))))))

(deftest what-is-outside-the-fragment-is-refused-with-its-reason
  (testing "an indexed read has no path, so its operand is unbound"
    (let [result (lower/lower (obligation [:= [:get [:var :xs] [:var :i]] 1]))]
      (is (= :unsupported (:status result)))))
  (testing "an operator out of its place names itself"
    (let [result (lower/lower (obligation [:and [:+ [:var :x] 1] true]))]
      (is (= :unsupported (:status result)))
      (is (= :unsupported-operator (:reason result)))
      (is (= :+ (:operator result)))
      (is (= :prop (:position result)))
      (is (= :demo/law (:law result)))))
  (testing "a non-integer literal is not silently rounded"
    (let [result (lower/lower (obligation [:= [:var :x] 1.5]))]
      (is (= :non-integer-literal (:reason result)))
      (is (= 1.5 (:value result)))))
  (testing "a symbolic member of an integer membership is refused"
    (is (= {:reason :non-integer-literal :value :a}
           (select-keys (lower/lower (obligation [:in [:+ [:var :x] 1] #{:a}]))
                        [:reason :value]))))
  (testing "a product of two terms that each read a path is not linear"
    (is (= :nonlinear-product
           (:reason (lower/lower (obligation [:= [:* [:var :x] [:var :y]] 1])))))
    (is (= :nonlinear-product
           (:reason (lower/lower
                     (obligation [:= [:* [:+ [:var :x] 1] [:- [:var :y] 2]] 1])))))
    (is (= :lowered
           (:status (lower/lower (obligation [:= [:* 3 [:+ [:var :x] [:var :y]]] 1]))))))
  (testing "an implication takes exactly an antecedent and a consequent"
    (is (= :wrong-arity
           (:reason (lower/lower
                     (obligation [:implies [:< [:var :x] 1] [:< [:var :x] 2]
                                  [:< [:var :x] 3]]))))))
  (testing "a negation of something outside the fragment is not dropped"
    (is (= :unsupported (:status (lower/lower (obligation [:not [:in [:var :x] 3]])))))))

(deftest colliding-binders-are-refused
  (let [result (lower/lower (obligation [:= [:get [:var :a] :x.y] [:get [:var :a] :x_y]]))]
    (is (= :unsupported (:status result)))
    (is (= :colliding-binders (:reason result)))
    (is (= 'a_x_y (:symbol result)))
    (is (= [[:a :x.y] [:a :x_y]] (:paths result)))))

(deftest a-condition-nested-past-the-case-limit-is-refused-not-expanded
  ;; The case split copies the condition of an `:if` in the place of a
  ;; proposition into both cases, so conditions nested in conditions grow
  ;; the theorem as 2^depth: depth 20 exhausted a 2 GB heap.
  (let [x [:get [:var :state] :x]
        nested (fn nested [depth]
                 (if (zero? depth)
                   [:< x 0]
                   [:if (nested (dec depth)) [:< x 1] [:> x 2]]))]
    (is (= :lowered (:status (lower/lower {:law :t/at-the-limit
                                            :expression (nested expr/case-limit)}))))
    (is (= :too-many-cases
           (:reason (expr/ansatz-refusal (nested (inc expr/case-limit))))))
    (is (= :too-many-cases
           (:reason (lower/lower {:law :t/nested
                                  :expression (nested 14)}))))))

;; --- the operator dispatch is closed ---------------------------------------

(defn- multimethods
  "Names of the vars of `ns-sym` that hold a multimethod, public or not."
  [ns-sym]
  (set (for [[name v] (ns-interns ns-sym)
             :when (instance? clojure.lang.MultiFn @v)]
         name)))

(defn- table
  "The value of the table `name` of `ns-sym` when its var is private, else
   nil."
  [ns-sym name]
  (when-let [v (get (ns-interns ns-sym) name)]
    (when (:private (meta v)) @v)))

(deftest no-namespace-can-add-or-replace-an-operator
  (testing "no multimethod a defmethod from another namespace could extend"
    (is (= #{} (multimethods 'hive-domain.lower.ansatz)))
    (is (= #{} (multimethods 'hive-domain.expr))))
  (testing "each dispatch is a private table of named private functions"
    (doseq [[ns-sym name] [['hive-domain.lower.ansatz 'term-lowerings]
                           ['hive-domain.lower.ansatz 'proposition-lowerings]
                           ['hive-domain.expr 'side-conditions]]]
      (let [entries (table ns-sym name)]
        (is (map? entries) (str ns-sym "/" name " is a private map"))
        (is (not (contains? (ns-publics ns-sym) name)))
        (doseq [[op f] entries
                :let [named (some (fn [[_ v]] (when (identical? f @v) v))
                                  (ns-interns ns-sym))]]
          (is (and named (:private (meta named)))
              (str op " lowers through a named private function")))))))

(deftest every-operator-that-lowers-has-an-entry
  (let [terms (set (keys (table 'hive-domain.lower.ansatz 'term-lowerings)))
        props (set (keys (table 'hive-domain.lower.ansatz 'proposition-lowerings)))
        ;; Literals, case splitting and static collection expansion all
        ;; precede dispatch. Dynamic collections are explicitly refused.
        before-dispatch #{:literal :if :min :max :count :nth :every :some}]
    (is (= #{:+ :- :* :quot :mod} terms))
    (is (= expr/operators (set/union terms props before-dispatch)))
    (is (= #{:in :get :* :quot :mod :if}
           (set (keys (table 'hive-domain.expr 'side-conditions)))))
    (testing "an operator without an entry is refused by name"
      (is (= {:status :unsupported :reason :unsupported-operator
              :operator :min :position :term}
             (lower/term [:min 1 2] {})))
      (is (= {:status :unsupported :reason :unsupported-operator
              :operator :if :position :prop}
             (lower/proposition [:if true true true] {})))
      (is (= {:status :unsupported :reason :unsupported-operator
              :operator :frobnicate :position :prop}
             (lower/proposition [:frobnicate 1] {}))))))

;; --- the theorem says what the law says ------------------------------------

(defn- surface-value
  [term integers]
  (cond
    (integer? term) term
    (symbol? term) (get integers term)
    :else (let [[head a b] term]
            ((case head + + - - * *)
             (surface-value a integers) (surface-value b integers)))))

(defn- surface-holds?
  "Truth of a lowered proposition under an assignment of its binders."
  [prop integers]
  (let [[head a b c] prop
        compared (fn [f] (f (surface-value b integers) (surface-value c integers)))]
    (case head
      = (compared =)
      < (compared <)
      <= (compared <=)
      > (compared >)
      >= (compared >=)
      Not (not (surface-holds? a integers))
      And (and (surface-holds? a integers) (surface-holds? b integers))
      Or (or (surface-holds? a integers) (surface-holds? b integers))
      => (or (not (surface-holds? a integers)) (surface-holds? b integers)))))

(def ^:private gen-term
  (gen/recursive-gen
   (fn [inner]
     (gen/one-of [(gen/fmap (fn [[a b]] [:+ a b]) (gen/tuple inner inner))
                  (gen/fmap (fn [[a b]] [:- a b]) (gen/tuple inner inner))
                  (gen/fmap (fn [[k a]] [:* k a])
                            (gen/tuple (gen/choose -2 2) inner))]))
   (gen/one-of [(gen/elements [[:var :x] [:var :y] [:var :n]])
                (gen/choose -4 4)])))

(def ^:private gen-case-term
  "A linear term, or one conditional over linear terms: `:min` / `:max` of
   two, or `:if` on a comparison. An atom of at most four of them holds at
   most four conditionals, inside `expr/case-limit`."
  (gen/one-of
   [gen-term
    (gen/fmap (fn [[op a b]] [op a b])
              (gen/tuple (gen/elements [:min :max]) gen-term gen-term))
    (gen/fmap (fn [[op a b c d]] [:if [op a b] c d])
              (gen/tuple (gen/elements [:< :<= :=]) gen-term gen-term gen-term gen-term))]))

(def ^:private gen-law
  (gen/recursive-gen
   (fn [inner]
     (gen/one-of [(gen/fmap (fn [[a b]] [:and a b]) (gen/tuple inner inner))
                  (gen/fmap (fn [[a b]] [:or a b]) (gen/tuple inner inner))
                  (gen/fmap (fn [[a b]] [:implies a b]) (gen/tuple inner inner))
                  (gen/fmap (fn [a] [:not a]) inner)
                  (gen/fmap (fn [[a b c]] [:if a b c]) (gen/tuple inner inner inner))]))
   (gen/one-of
    [(gen/fmap (fn [[op a b]] [op a b])
               (gen/tuple (gen/elements [:= :not= :< :<= :> :>=])
                          gen-case-term gen-case-term))
     ;; a chained comparison of three or four terms
     (gen/fmap (fn [[op args]] (into [op] args))
               (gen/tuple (gen/elements [:= :not= :< :<= :> :>=])
                          (gen/vector gen-case-term 3 4)))
     (gen/fmap (fn [[t members]] [:in t (set members)])
               (gen/tuple gen-case-term (gen/vector (gen/choose -4 4) 0 3)))])))

(defspec the-lowered-theorem-holds-exactly-when-the-law-does 300
  (prop/for-all [law gen-law
                 x (gen/choose -6 6)
                 y (gen/choose -6 6)
                 n (gen/choose -6 6)]
    (let [result (lower/lower (obligation :demo/law law))]
      (or (not= :lowered (:status result))
          (= (boolean ((expr/compile-predicate law) {:x x :y y :n n}))
             (boolean (surface-holds? (:prop result) {'x x 'y y 'n n})))))))

(defspec a-bound-only-restricts-where-the-law-is-claimed 200
  (prop/for-all [law gen-law
                 x (gen/choose -6 6)
                 y (gen/choose -6 6)
                 n (gen/choose -6 6)
                 low (gen/choose -3 3)]
    (let [result (lower/lower (obligation :demo/law law {[:n] {:min low :max 4}}))
          admitted? (<= low n 4)
          stated (boolean (surface-holds? (:prop result) {'x x 'y y 'n n}))]
      (or (not= :lowered (:status result))
          (not (some #{[:n]} (lower/paths law)))
          (if admitted?
            (= stated (boolean ((expr/compile-predicate law) {:x x :y y :n n})))
            stated)))))

(defn- as-relation
  "`law` reading a relation's variables: `:x` is `:input`, `:y` is `:output`,
   and `:n` stays a variable no method types."
  [law]
  (walk/postwalk-replace {[:var :x] [:var :input] [:var :y] [:var :output]} law))

(def ^:private gen-method
  "A method over an `[:int {:min lo :max hi}]` input and an output that is
   either `nat-int?` or any integer."
  (gen/fmap (fn [[lo span natural?]]
              {:signature [[:int {:min lo :max (+ lo span)}]]
               :output (if natural? 'nat-int? :int)})
            (gen/tuple (gen/choose -3 3) (gen/choose 0 4) gen/boolean)))

(defn- admits?
  [{[[_ {:keys [min max]}]] :signature output :output} input output-value]
  (and (<= min input max)
       (or (= :int output) (<= 0 output-value))))

(defspec a-relation-law-is-claimed-for-every-value-its-methods-admit 200
  (prop/for-all [law (gen/fmap as-relation gen-law)
                 methods (gen/vector gen-method 1 2)
                 x (gen/choose -6 6)
                 y (gen/choose -6 6)
                 n (gen/choose -6 6)]
    (let [paths (lower/paths law)
          result (lower/lower (obligation :demo/law law
                                          (bounds/of-methods {} {} methods paths)))
          stated (boolean (surface-holds? (:prop result)
                                          {'input x 'output y 'n n}))
          holds (boolean ((expr/compile-predicate law) {:input x :output y :n n}))
          lows (map #(get-in % [:signature 0 1 :min]) methods)
          highs (map #(get-in % [:signature 0 1 :max]) methods)
          output-bounded? (every? #(= 'nat-int? (:output %)) methods)
          inside-hull? (and (or (not (some #{[:input]} paths))
                                (<= (apply min lows) x (apply max highs)))
                            (or (not (some #{[:output]} paths))
                                (not output-bounded?)
                                (<= 0 y)))]
      (or (not= :lowered (:status result))
          (cond
            (some #(admits? % x y) methods) (= stated holds)
            (not inside-hull?) stated
            :else true)))))

(deftest the-generated-laws-do-lower
  (testing "the equivalences above are not vacuous: the generator stays inside
            the fragment far more often than not"
    (let [laws (gen/sample gen-law 200)
          lowered (filter #(= :lowered (:status (lower/lower (obligation %)))) laws)]
      (is (< 150 (count lowered))))))
