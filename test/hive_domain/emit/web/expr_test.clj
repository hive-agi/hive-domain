(ns hive-domain.emit.web.expr-test
  "The lowering of one expression: it means what the model means, and the
   interval of every integer holds and stays in the safe range."
  (:require [clojure.test :refer [are deftest is testing]]
            [hive-domain.emit.web.expr :as expr]
            [hive-domain.emit.web.fixtures :as fixtures]
            [hive-domain.emit.web.types :as types]
            [hive-domain.expr :as model]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private n [:get [:var :state] :n])
(def ^:private p [:get [:var :state] :p])
(def ^:private color [:get [:var :state] :color])
(def ^:private m [:get [:var :input] :m])

(defn- env-of
  "The environment over ints of [lo, hi], a boolean and an enum."
  [dialect lo hi]
  (let [int-field (fn [k] {:key k :name (name k) :kind :int :min lo :max hi})]
    {:dialect dialect
     :enums {:x/color [:red :blue]}
     :state {:fields [(int-field :n) {:key :p :name "p" :kind :bool}
                      {:key :color :name "color" :kind :enum :enum-id :x/color
                       :members [:red :blue]}]}
     :input {:fields [(int-field :m)]}}))

(def ^:private environments
  (for [n (range -2 3) m (range -2 3) p [true false] color [:red :blue]]
    {:state {:n n :p p :color color} :input {:m m}}))

(def ^:private int-expressions
  [7 -7 [:literal 2] n
   [:+ n m] [:+ n m 1] [:- n] [:- n m] [:- n m 1] [:* n m] [:* n m -1]
   [:- [:- n] [:* m m]]
   [:min n m] [:max n m 0] [:if p n [:+ m 1]] [:if [:= color :red] 1 [:- 1]]])

(def ^:private bool-expressions
  [true false p
   [:= n m] [:= n m 1] [:not= n m] [:not= n m 1] [:= color :red] [:= :blue color]
   [:= p [:< n m]] [:not= color :red]
   [:< n m] [:<= n m] [:> n m] [:>= n m] [:< n m 2] [:<= n m 1] [:> n m 0] [:>= n m 0]
   [:and] [:or] [:and p] [:or p] [:and p [:< n m] [:= color :red]] [:or p [:< n m]]
   [:not p] [:implies p [:< n m]] [:if p [:< n m] [:> n m]]
   [:in n #{}] [:in n #{1}] [:in n #{1 -2}] [:in n [:literal #{0 2}]] [:in color #{:red}]
   [:in color #{:red :blue}] [:in p #{true}]
   [:= color [:if p :red color]]])

(def ^:private enum-expressions
  [:red color [:if p :red :blue] [:if p color [:if [:< n m] :red :blue]]])

(deftest the-lowering-means-what-the-model-means
  (let [env (env-of fixtures/reading-dialect -2 2)]
    (doseq [[expected expressions] [[:int int-expressions]
                                    [:bool bool-expressions]
                                    [[:enum :x/color] enum-expressions]]
            x expressions]
      (testing (pr-str x)
        (let [{:keys [text]} (expr/lower x expected env)]
          (is (= (map #(model/evaluate x %) environments) (map text environments))))))))

(deftest an-interval-holds-every-value
  (let [env (env-of fixtures/reading-dialect -2 2)]
    (doseq [x int-expressions]
      (testing (pr-str x)
        (let [{:keys [text lo hi]} (expr/lower x :int env)]
          (is (every? #(<= lo (text %) hi) environments)))))
    (testing "and is tight where each operand is read once"
      (are [x interval] (= interval ((juxt :lo :hi) (expr/lower x :int env)))
        [:+ n m 1] [-3 5]
        [:- n m]   [-4 4]
        [:- n]     [-2 2]
        [:* n m]   [-4 4]
        [:* n 3]   [-6 6]
        [:min n 1] [-2 1]
        [:max n 1] [1 2]
        [:if p n 9] [-2 9]))))

(defn- reason-of [x expected env]
  (try (expr/lower x expected env) nil
       (catch clojure.lang.ExceptionInfo e (:reason (ex-data e)))))

(def ^:private top types/safe-max)
(def ^:private bottom types/safe-min)

(deftest an-integer-stays-in-the-safe-range-over-the-type
  (is (= [9007199254740991 -9007199254740991] [top bottom]))
  (testing "the last safe interval is accepted, the next one refused"
    (are [ok lo hi past] (= [nil :web/unsafe-integer]
                            [(reason-of ok :int (env-of fixtures/text-dialect lo hi))
                             (reason-of past :int (env-of fixtures/text-dialect lo hi))])
      [:+ n 1]    0 (dec top)    [:+ n 2]
      [:+ n -1]   (inc bottom) 0 [:+ n -2]
      [:- n 1]    (inc bottom) 0 [:- n 2]
      [:- n -1]   0 (dec top)    [:- n -2]
      [:* n 1]    bottom top     [:* n 2]
      [:* n -1]   bottom top     [:* n -2]
      [:- n]      bottom top     [:+ [:- n] 1]
      top         0 1            (inc top)
      bottom      0 1            (dec bottom)))
  (testing "every intermediate counts, not only the result"
    (let [env (env-of fixtures/text-dialect 0 top)]
      (are [x] (= :web/unsafe-integer (reason-of x :int env))
        [:- [:+ n 1] 1]
        [:+ n 1 -1]
        [:- n -1 1]
        [:* n 2 0]
        [:min [:+ n 1] 0]
        [:if p 0 [:+ n 1]]))
    (is (= :web/unsafe-integer
           (reason-of [:<= [:+ n m] 0] :bool (env-of fixtures/text-dialect 0 top)))))
  (testing "a product past int64 is refused, not thrown"
    (is (= :web/unsafe-integer
           (reason-of [:* n m n m] :int (env-of fixtures/text-dialect 0 top))))))

(deftest an-expression-outside-the-slice-is-refused-by-name
  (let [env (env-of fixtures/text-dialect 0 3)]
    (are [reason x expected] (= reason (reason-of x expected env))
      :web/division-not-in-the-slice [:quot n 2] :int
      :web/division-not-in-the-slice [:mod n 2] :int
      :web/unsupported-operator [:abs n] :int
      :web/unsupported-literal "text" :int
      :web/unsupported-literal 1.5 :int
      :web/unsupported-literal nil :bool
      :web/unsupported-literal :x/red [:enum :x/color]
      :web/unsupported-read [:var :state] :int
      :web/unsupported-read [:get [:var :other] :n] :int
      :web/unsupported-read [:get [:get [:var :state] :n] :n] :int
      :web/unknown-field [:get [:var :state] :nope] :int
      :web/type-mismatch [:+ n p] :int
      :web/type-mismatch [:= n p] :bool
      :web/type-mismatch [:and n] :bool
      :web/type-mismatch [:if n 1 2] :int
      :web/type-mismatch p :int
      :web/not-an-enum-member [:= color :green] :bool
      :web/not-an-enum-member :green [:enum :x/color]
      :web/untyped-enum-literal [:= :red :blue] :bool
      :web/membership-outside-a-literal-set [:in n [:var :state]] :bool
      :web/membership-outside-a-literal-set [:in n [:literal [1 2]]] :bool
      :web/expression-inside-a-literal-set [:in n #{[:+ n 1]}] :bool
      :web/expression-inside-a-literal-set [:in n #{[:literal 2]}] :bool)
    (testing "an invariant has no input to read"
      (is (= :web/unknown-field (reason-of [:= m 1] :bool (dissoc env :input)))))
    (testing "two enums never compare, even with one member name in common"
      (is (= :web/type-mismatch
             (reason-of [:= color [:get [:var :input] :paint]] :bool
                        (-> env
                            (assoc-in [:enums :x/paint] [:red])
                            (update-in [:input :fields] conj
                                       {:key :paint :name "paint" :kind :enum
                                        :enum-id :x/paint :members [:red]}))))))))

(deftest a-value-is-written-by-the-dialect
  (are [text field x] (= text (expr/value-text fixtures/text-dialect field x))
    "-3" {:kind :int} -3
    "false" {:kind :bool} false
    "ColorRed" {:kind :enum :enum-id :x/color} :red))
