(ns hive-domain.expr-test
  "The operators the refinement layer needed and did not have: unary `:-`,
   nullary and single-argument `:and` / `:or`, and `:quot` / `:mod`, plus the
   typed fault `evaluate` answers on an undeclared variable.

   Each operator is stated in all three places it can be: what it evaluates
   to, whether the Ansatz lowering takes it (and with which refusal when it
   does not), and the TLA+ text it emits."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.expr :as expr]
            [hive-domain.lower.ansatz :as ansatz]
            [hive-domain.lower.tla :as tla]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(deftest unary-minus-negates-one-term
  (testing "an integer literal and a read"
    (is (= -5 (expr/evaluate [:- 5] {})))
    (is (= -3 (expr/evaluate [:- [:var :x]] {:x 3}))))
  (testing "and it is a term wherever a term stands"
    (is (expr/expression? [:- [:var :x]]))
    (is (= -1 (expr/evaluate [:+ 2 [:- 3]] {})))
    (is (= -1 (expr/evaluate [:- [:var :x] 1 1] {:x 1})) "2+ arguments still fold from the left")
    (is (expr/ansatz-compatible? [:> [:- [:var :x]] 0])))
  (testing "the Ansatz lowering states the negation"
    (is (= :lowered (:status (ansatz/lower {:law :t/neg
                                            :expression [:> [:- [:var :x]] 0]})))))
  (testing "TLA+ emits the subtraction of one argument"
    (is (= "(-5)" (tla/expression [:- 5] {}))))
  (testing "a negative literal operand is parenthesized, so no `--5`"
    (is (= "(-(-5))" (tla/expression [:- [:literal -5]] {})))
    (is (= "(-(-(-5)))" (tla/expression [:- [:- [:literal -5]]] {})))
    (is (= "(-(-5))" (tla/expression [:- -5] {}))
        "a bare negative literal is parenthesized as the operand it is")
    (testing "beside a multiplicative operator it is parenthesized once"
      (is (= "(2 * (-5))" (tla/expression [:* 2 [:literal -5]] {})))))
  (testing "no argument is a wrong arity"
    (is (= {:reason :wrong-arity :operator :- :arity 0}
           (expr/ansatz-refusal [:-])))))

(deftest nil-on-a-declared-path-is-a-value-not-a-refutation
  ;; The nil rewrite: an implication over a nil antecedent holds, `:not` of the
  ;; same nil agrees, and a connective beside the nil stays undecided rather
  ;; than becoming false.
  (testing "a declared path bound to nil is decided true by an implication, as
            `:not` decides the same path"
    (is (true? (expr/evaluate [:implies [:var :x] false] {:x nil})))
    (is (true? (expr/evaluate [:not [:var :x]] {:x nil})))
    (is (true? (expr/evaluate [:implies [:get [:var :state] :k] false]
                              {:state {:k nil}}))))
  (testing "the consequent is still unread, so nothing else decides it"
    (is (nil? (expr/evaluate [:implies true [:var :x]] {:x nil}))))
  (testing "a decided implication is still a boolean"
    (is (false? (expr/evaluate [:implies true false] {})))
    (is (true? (expr/evaluate [:implies false false] {}))))
  (testing "a nil beside a connective stays undecided, it does not become false"
    (is (nil? (expr/evaluate [:and [:var :x] true] {:x nil})))
    (is (nil? (expr/evaluate [:or [:var :x] false] {:x nil})))))

(deftest empty-and-single-connectives-is-what-they-evaluate-to
  (testing "the empty conjunction is true and the empty disjunction is false"
    (is (true? (expr/evaluate [:and] {})))
    (is (false? (expr/evaluate [:or] {}))))
  (testing "one argument is that argument, for both"
    (is (true? (expr/evaluate [:and [:var :x]] {:x true})))
    (is (false? (expr/evaluate [:and [:var :x]] {:x false})))
    (is (true? (expr/evaluate [:or [:var :x]] {:x true})))
    (is (false? (expr/evaluate [:or [:var :x]] {:x false}))))
  (testing "they are propositions and stay inside the Ansatz fragment"
    (is (expr/expression? [:and]))
    (is (expr/ansatz-compatible? [:and]))
    (is (expr/ansatz-compatible? [:or]))
    (is (expr/ansatz-compatible? [:and [:< [:var :x] 1]]))
    (is (expr/ansatz-compatible? [:or [:< [:var :x] 1]])))
  (testing "the Ansatz lowering states a closed truth or falsity, and a single
            argument as itself"
    (is (= '[(= Int 0 0)] [(:prop (ansatz/lower {:law :t/and-0 :expression [:and]}))]))
    (is (= '[(= Int 0 1)] [(:prop (ansatz/lower {:law :t/or-0 :expression [:or]}))]))
    (is (= '(< Int x 1)
           (:prop (ansatz/lower {:law :t/and-1 :expression [:and [:< [:var :x] 1]]})))))
  (testing "TLA+ states the constant, and a single argument as itself"
    (is (= "(TRUE)" (tla/expression [:and] {})))
    (is (= "(FALSE)" (tla/expression [:or] {})))
    (is (= "((x > 0))" (tla/expression [:and [:> [:get [:var :state] :x] 0]] {})))))

(deftest quot-and-mod-are-integer-division
  (testing "the evaluator divides toward zero and takes the floor modulus"
    (is (= 3 (expr/evaluate [:quot 7 2] {})))
    (is (= 1 (expr/evaluate [:mod 7 2] {})))
    (is (= -3 (expr/evaluate [:quot -7 2] {})))
    (is (= 1 (expr/evaluate [:mod -7 2] {})))
    (is (= 2 (expr/evaluate [:quot [:var :a] [:var :b]] {:a 7 :b 3}))))
  (testing "both are integer terms"
    (is (expr/expression? [:quot [:var :x] 2]))
    (is (expr/expression? [:mod [:var :x] 2]))
    (is (expr/expression? [:= [:mod [:var :x] 2] 0]))
    (testing "and a proposition is not a term"
      (is (= {:reason :division-not-in-the-kernel :operator :quot}
             (expr/ansatz-refusal [:quot [:< [:var :x] 1] 2])))
      (is (= {:reason :division-not-in-the-kernel :operator :mod}
             (expr/ansatz-refusal [:mod [:< [:var :x] 1] 2])))))
  (testing "the Ansatz lowering refuses each by name: the kernel has no
            division operator, so the quotient is not guessed"
    (doseq [[op expression] [[:quot [:quot [:var :x] 2]]
                             [:mod [:mod [:var :x] 2]]]]
      (is (= {:reason :division-not-in-the-kernel :operator op}
             (expr/ansatz-refusal expression))
          (pr-str expression))
      (is (not (expr/ansatz-compatible? expression)) (pr-str expression))
      (is (= {:status :unsupported :reason :division-not-in-the-kernel
              :operator op :law :t/law}
             (ansatz/lower {:law :t/law :expression expression}))
          (pr-str expression))))
  (testing "TLA+ divides the absolute values and sets the sign; `%` is `:mod`"
    (is (= (str "(LET expr_q1 == (x) expr_q2 == (-2)"
                " expr_q3 == (IF expr_q1 < 0 THEN -expr_q1 ELSE expr_q1)"
                " \\div (IF expr_q2 < 0 THEN -expr_q2 ELSE expr_q2)"
                " IN IF (expr_q1 < 0) = (expr_q2 < 0) THEN expr_q3 ELSE -expr_q3)")
           (tla/expression [:quot [:get [:var :state] :x] -2] {})))
    (is (= "(7 % 2)" (tla/expression [:mod 7 2] {}))))
  (testing "each is exactly two arguments"
    (doseq [op [:quot :mod]]
      (doseq [args [[] [1] [1 2 3]]]
        (is (= :wrong-arity (:reason (tla/expression (into [op] args) {})))
            (pr-str (into [op] args)))
        (is (= {:reason :wrong-arity :operator op :arity (count args)}
               (expr/ansatz-refusal (into [op] args)))
            (pr-str (into [op] args)))))))

#?(:clj
   (deftest arithmetic-past-long-is-exact
     (let [top Long/MAX_VALUE
           bottom Long/MIN_VALUE
           past 9223372036854775808N
           value #(expr/evaluate % {:top top :past past})]
       (testing "a sum, a difference and a product keep every digit"
         (is (= past (value [:+ [:var :top] 1])))
         (is (= -9223372036854775809N (value [:- bottom 1])))
         (is (= 85070591730234615847396907784232501249N (value [:* top top]))))
       (testing "unary minus and the one quotient past Long"
         (is (= past (value [:- bottom])))
         (is (= past (value [:quot bottom -1])))
         (is (= -9223372036854775808 (value [:- [:var :past]]))))
       (testing "quot and mod of a large value"
         (is (= top (value [:quot [:* top top] top])))
         (is (= -4611686018427387904 (value [:quot [:- [:var :past]] 2])))
         (is (= 8 (value [:mod [:var :past] 10])))
         (is (= 2 (value [:mod [:- [:var :past]] 10])) "the floor modulus"))
       (testing "comparisons, min and max order large values"
         (is (true? (value [:< [:var :top] [:var :past] [:* top 2]])))
         (is (true? (value [:>= [:var :past] [:+ top 1]])))
         (is (true? (value [:not= [:var :past] top])))
         (is (= top (value [:min [:var :past] top])))
         (is (= past (value [:max [:var :past] top]))))
       (testing "a result a Long holds is that Long: equal, a member, a key, and printed alike"
         (doseq [back [[:- [:+ top 5] top] [:+ top 5 [:- top]] [:quot [:* top 5] top]
                       [:mod [:+ [:* 10 [:var :past]] 5] 10]]
                 :let [result (value back)]]
           (is (= 5 result) (pr-str back))
           (is (instance? Long result) (pr-str back))
           (is (= "5" (pr-str result)) (pr-str back))
           (is (contains? #{5} result) (pr-str back))
           (is (= :five (get {5 :five} result)) (pr-str back))
           (is (true? (value [:= 5 back])) (pr-str back))
           (is (true? (value [:in back #{5}])) (pr-str back))))))
   :cljs
   (deftest arithmetic-past-the-safe-integers-is-refused-by-name
     (let [top 9007199254740991
           refused #(try (expr/evaluate % {}) nil (catch ExceptionInfo e (:error (ex-data e))))]
       (is (= top (expr/evaluate [:+ [:- top 1] 1] {})))
       (doseq [expression [[:+ top 1] [:* top top] [:- [:- top] 1] [:- [:+ top 2] 2]
                           [:quot 9007199254740992 2] [:mod 9007199254740992 2]
                           [:- 9007199254740992]]]
         (is (= :hive-domain/unsafe-integer (refused expression)) (pr-str expression))))))

(deftest an-undeclared-variable-is-a-typed-fault
  (testing "reading one is a fault that names the variable"
    (is (= {:hive-domain/fault :unbound-variable :variable :missing}
           (expr/evaluate [:var :missing] {})))
    (is (expr/fault? (expr/evaluate [:var :missing] {}))))
  (testing "the fault is not swallowed by the operator around it"
    (is (expr/fault? (expr/evaluate [:> [:var :missing] 0] {})))
    (is (expr/fault? (expr/evaluate [:+ 1 [:var :missing]] {})))
    (is (expr/fault? (expr/evaluate [:get [:var :missing] :k] {})))
    (is (expr/fault? (expr/evaluate [:and true [:> [:var :missing] 0]] {})))
    (is (= :missing (:variable (expr/evaluate [:and true [:> [:var :missing] 0]] {})))))
  (testing "only the first fault is reported"
    (is (= :a (:variable (expr/evaluate [:> [:var :a] [:var :b]] {})))))
  (testing "a declared variable bound to nil is a value, not a fault"
    (is (nil? (expr/evaluate [:var :x] {:x nil})))
    (is (not (expr/fault? (expr/evaluate [:var :x] {:x nil})))))
  (testing "a fault is not `true`, so a caller asking `true?` sees it"
    (is (not (true? ((expr/compile-predicate [:> [:var :missing] 0]) {}))))
    (is (true? ((expr/compile-predicate [:>= [:var :x] 0]) {:x 1}))))
  (testing "short-circuiting still keeps a fault out of the way"
    (is (false? (expr/evaluate [:and false [:> [:var :missing] 0]] {})))
    (is (true? (expr/evaluate [:or true [:> [:var :missing] 0]] {})))))

(deftest in-tests-membership-on-every-collection
  (testing "a set, as before"
    (is (true? (expr/evaluate [:in [:var :x] [:var :s]] {:x :a :s #{:a :b}})))
    (is (false? (expr/evaluate [:in [:var :x] [:var :s]] {:x :c :s #{:a :b}}))))
  (testing "a vector or a list is searched for the element, never asked for an index"
    (is (true? (expr/evaluate [:in [:var :x] [:var :v]] {:x :a :v [:a :b]})))
    (is (false? (expr/evaluate [:in [:var :x] [:var :v]] {:x :c :v [:a :b]})))
    (is (true? (expr/evaluate [:in [:var :x] [:var :v]] {:x 0 :v [0]}))
        "an integer element is found by value, and 0 is not an index here")
    (is (false? (expr/evaluate [:in [:var :x] [:var :v]] {:x 0 :v [:a :b]}))
        "index 0 exists in the vector, which `contains?` would have taken for membership")
    (is (true? (expr/evaluate [:in [:var :x] [:var :v]] {:x :a :v '(:a :b)})))
    (is (false? (expr/evaluate [:in [:var :x] [:var :v]] {:x :a :v []}))))
  (testing "a law guarded by membership on a vector is not vacuous"
    (is (false? (expr/evaluate [:implies [:in [:var :c] [:var :classes]] [:= [:var :v] :ok]]
                               {:c :a :classes [:a :b] :v :bad})))))
