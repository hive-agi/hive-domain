(ns hive-domain.lower.tla-operand-test
  "Every operator printed in every operand place of every other one: the
   exported text must group as the expression does. TLC (alias :test-tla)
   judges the grouping; without it those tests print SKIP."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.expr :as expr]
            [hive-domain.lower.tla :as tla]
            [hive-domain.lowering-agreement.tools :as tools]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private b [:get [:var :state] :b])
(def ^:private x [:get [:var :state] :x])

(def ^:private shapes
  "Applications of every operator, by the type of their value."
  {:boolean [true [:literal false] b [:not b] [:not [:not b]] [:and b true] [:or b false]
             [:and b] [:implies b false] [:if b false true] [:in x [:literal #{1 2}]]
             [:in b [:literal [true]]] [:= x 1] [:not= x 1] [:< x 1] [:<= x 1] [:> x 1]
             [:>= x 1] [:every [:e [:literal [1]]] [:= [:var :e] x]]
             [:some [:k 0 2] [:= [:var :k] x]] [:nth [:literal [true false]] 1]]
   :integer [-2 [:literal 3] x [:- x] [:- -2] [:+ x 1] [:- x 1] [:* x 2] [:quot 7 2]
             [:mod x 2] [:min x 1] [:max x 1] [:if b x 2] [:count [:literal [1 2]]]
             [:nth [:literal [4 -5]] 1]]})

(defn- both-sides [ops e other]
  (mapcat (fn [op] [[op e other] [op other e]]) ops))

(defmulti ^:private placed
  "The expressions with `e`, a value of `type`, in each operand place that
   takes one."
  (fn [type _e] type))

(defmethod placed :boolean [_ e]
  (concat (both-sides [:= :not= :and :or :implies] e true)
          (both-sides [:= :not= :and :or :implies] e [:not false])
          (for [members [#{} #{true} #{false} #{true false} [] [true] [false] [true false]]]
            [:in e [:literal members]])
          [[:not e] [:if e 1 2] [:if true e false] [:if false true e]]))

(defmethod placed :integer [_ e]
  (concat (both-sides [:= :not= :< :<= :> :>= :+ :- :* :min :max] e 2)
          (both-sides [:= :< :+ :- :*] e -2)
          (for [members [#{} #{-2 1} [] [-2 1]]] [:in e [:literal members]])
          [[:- e] [:mod e 2] [:quot e 2] [:quot e -2] [:mod 7 e] [:quot 7 e] [:quot -7 e] [:nth [:literal [5 6 7]] e]
           [:some [:k e 2] [:= [:var :k] 1]] [:every [:k 0 e] [:< [:var :k] 1]]]))

(defn- outside-the-agreement?
  "True for a zero divisor, a negative divisor of `:mod` and an index out of
   range, where TLC has no value."
  [[op _left right] state]
  (let [value #(expr/evaluate % {:state state})]
    (case op
      :quot (zero? (value right))
      :mod (not (pos? (value right)))
      :nth (not (<= 0 (value right) 2))
      false)))

(defn- as-boolean
  "`e` itself when its value in `state` is a boolean, else its equality with
   that value."
  [e state]
  (let [value (expr/evaluate e {:state state})]
    (if (boolean? value) e [:= e value])))

(defn- text-in [e state]
  (str "LET b == " (if (:b state) "TRUE" "FALSE") " x == " (:x state)
       " IN " (tla/expression e {})))

(defn- values-in-tlc [texts]
  (into {} (map #(tools/tlc-values (into {} %)))
        (partition-all 200 (map-indexed vector texts))))

(defmacro ^:private with-tla [& body]
  `(if (tools/tla-available?)
     (do ~@body)
     (println "SKIP TLC operand agreement: tla2tools not on the classpath; add :test-tla.")))

(deftest the-shapes-use-every-operator
  (is (= expr/operators
         (into #{} (comp (mapcat val) (mapcat #(tree-seq vector? seq %)) (filter expr/operators))
               shapes))))

(deftest a-negation-is-parenthesized-where-an-operator-binds-tighter
  (testing "`~` binds looser than membership, comparison and arithmetic"
    (is (= "(~(b)) \\in {TRUE}" (tla/expression [:in [:not b] [:literal #{true}]] {})))
    (is (= "((~(b)) = TRUE)" (tla/expression [:= [:not b] true] {})))
    (is (= "(TRUE /= (~(b)))" (tla/expression [:not= true [:not b]] {})))
    (is (= "IF (~(b)) < 1 THEN (~(b)) ELSE 1" (tla/expression [:min [:not b] 1] {})))
    (is (= "(-(~(b)))" (tla/expression [:- [:not b]] {}))))
  (testing "and tighter than the connectives, which keep their text"
    (is (= "(~(b) /\\ TRUE)" (tla/expression [:and [:not b] true] {})))
    (is (= "(~(b) \\/ TRUE)" (tla/expression [:or [:not b] true] {})))
    (is (= "(~(b)) => (TRUE)" (tla/expression [:implies [:not b] true] {})))
    (is (= "~(~(b))" (tla/expression [:not [:not b]] {})))))

(deftest ^:integration tlc-agrees-on-every-operator-in-every-operand-place
  (with-tla
    (let [cases (vec (for [[type es] shapes
                           shape es
                           e (placed type shape)
                           state [{:b true :x 1} {:b false :x 2}]
                           :when (not (outside-the-agreement? e state))]
                       [(as-boolean e state) state]))
          actual (values-in-tlc (map #(apply text-in %) cases))]
      (is (< 1500 (count cases)))
      (is (= []
             (into [] (keep-indexed
                       (fn [i [e state]]
                         (let [expected (if (expr/evaluate e {:state state}) "TRUE" "FALSE")]
                           (when (not= expected (get actual i))
                             [e state expected (get actual i)]))))
                   cases))))))

(deftest ^:integration tlc-gives-no-value-where-the-evaluator-throws-on-a-negation
  (with-tla
    (let [cases (vec (cons [:- [:not 0]]
                           (both-sides [:< :<= :> :>= :+ :- :* :quot :mod :min :max] [:not 0] 1)))
          actual (values-in-tlc (map #(tla/expression % {}) cases))]
      (doseq [[i e] (map-indexed vector cases)]
        (is (thrown? ClassCastException (expr/evaluate e {})) (pr-str e))
        (is (:rejected (get actual i)) (pr-str [e (get actual i)]))))))
