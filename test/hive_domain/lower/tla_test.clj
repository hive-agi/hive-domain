(ns hive-domain.lower.tla-test
  "Finite-schema and expression lowering examples and generated checks."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.test.check.generators :as gen]
            [hive-domain.lower.tla :as tla]
            [hive-test.trifecta :refer [deftrifecta]]))

(defn- arithmetic-expression-example [args]
  (let [[left right] args]
    (= (str "(" left " + " right ")")
       (tla/expression [:+ [:literal left] [:literal right]] {}))))

(defn- finite-integers-example [upper]
  (= (vec (range (inc upper)))
     (tla/values [:int {:min 0 :max upper}])))

(defn- enum-set-example [schema]
  (= :lowered (:status (tla/value-set schema))))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(deftrifecta expression-lowers-bounded-arithmetic
  #'hive-domain.lower.tla-test/arithmetic-expression-example
  {:gen (gen/tuple (gen/choose -20 20) (gen/choose -20 20))
   :pred identity
   :num-tests 40})

(deftrifecta values-enumerates-finite-integers
  #'hive-domain.lower.tla-test/finite-integers-example
  {:gen (gen/choose 0 12)
   :pred identity
   :num-tests 40})

(deftrifecta value-set-renders-enums
  #'hive-domain.lower.tla-test/enum-set-example
  {:gen (gen/elements [[:enum :one] [:enum :one :two] [:enum :alpha :beta :gamma]])
   :pred identity
   :num-tests 20})

(deftest portable-expression-operators-lower-to-tla
  (testing "state references, input substitutions, sets and boolean operators"
    (is (= "((balance + 4) >= 0)"
           (tla/expression [:>= [:+ [:get [:var :state] :balance]
                                  [:get [:var :input] :delta]] 0]
                           {:delta 4})))
    (is (= "status \\in {\":open\", \":paid\"}"
           (tla/expression [:in [:get [:var :state] :status]
                            [:literal #{:open :paid}]] {})))
    (is (= "(~(ready) \\/ (count > 0))"
           (tla/expression [:or [:not [:get [:var :state] :ready]]
                            [:> [:get [:var :state] :count] 0]] {}))))
  (testing "a missing input and unknown operator are refused explicitly"
    (is (= :missing-input-value
           (:reason (tla/expression [:get [:var :input] :delta] {}))))
    (is (= :unsupported-operator
           (:reason (tla/expression [:mystery 1 2] {}))))))

(deftest finite-schema-values-include-record-products-and-multi-unions
  (testing "bounded primitive and closed-map domains are enumerated"
    (is (= [:small :large] (tla/values [:enum :small :large])))
    (is (= [false true] (tla/values :boolean)))
    (is (= [-1 0 1] (tla/values [:int {:min -1 :max 1}])))
    (is (= [{:flag false} {:flag true}]
           (tla/values [:map {:closed true} [:flag :boolean]]))))
  (testing "Malli multi ADT branches lower as a union of tagged record values"
    (let [schema [:multi {:dispatch :variant}
                  [:created [:map {:closed true}
                   [:variant [:= :created]]
                   [:count [:int {:min 0 :max 1}]]]]
                  [:finished [:map {:closed true}
                   [:variant [:= :finished]]]]]
          finite (tla/values schema)
          lowered (tla/value-set schema)]
      (is (= [{:variant :created :count 0}
              {:variant :created :count 1}
              {:variant :finished}]
             finite))
      (is (= :lowered (:status lowered)))
      (is (= "{[count |-> 0, variant |-> \":created\"], [count |-> 1, variant |-> \":created\"], [variant |-> \":finished\"]}"
             (:text lowered))))))

(deftest unsupported-schemas-are-not-approximated
  (doseq [schema [:string :any :int [:int {:min 1}]
                  [:map {:closed false} [:x [:enum 1 2]]]
                  [:map {:closed true} [:x :string]]]]
    (let [result (tla/values schema)]
      (is (= :unsupported (:status result)) (pr-str schema))
      (is (some? (:reason result)) (pr-str schema))))
  (is (= :unbounded-integer
         (:reason (tla/value-set [:int]))))
  (is (= :unsupported
         (:status (tla/value-set :string)))))

(defn- limit-refusal? [result]
  (= {:status :unsupported :reason :enumeration-limit :limit 10000}
     (select-keys result [:status :reason :limit])))

(deftest enumeration-stops-at-the-shared-limit
  (testing "exactly the limit is enumerated"
    (is (= 10000 (count (tla/values [:int {:min 1 :max 10000}]))))
    (is (= 10000 (count (tla/values [:map {:closed true}
                                     [:a [:int {:min 0 :max 99}]]
                                     [:b [:int {:min 0 :max 99}]]])))))
  (testing "one value past the limit is refused with the limit named"
    (is (limit-refusal? (tla/values [:int {:min 0 :max 10000}])))
    (is (limit-refusal? (tla/values [:map {:closed true}
                                     [:a [:int {:min 0 :max 99}]]
                                     [:b [:int {:min 0 :max 99}]]
                                     [:c :boolean]])))
    (is (limit-refusal? (tla/values [:multi {:dispatch :k}
                                     [:x [:map {:closed true} [:n [:int {:min 0 :max 5000}]]]]
                                     [:y [:map {:closed true} [:n [:int {:min 0 :max 5000}]]]]])))
    (is (limit-refusal? (tla/value-set [:int {:min 0 :max 10000}]))))
  (testing "a huge product is refused before it is materialized"
    (let [wide (into [:map {:closed true}]
                     (map (fn [i] [(keyword (str "f" i)) [:int {:min 0 :max 999}]]))
                     (range 6))
          started (System/nanoTime)]
      (is (limit-refusal? (tla/values wide)))
      (is (< (- (System/nanoTime) started) 2000000000))))
  (is (limit-refusal? (tla/values [:int {:min 0 :max 1000000000000}]))))

(deftest invalid-schemas-are-refused
  (is (= :unsupported (:status (tla/values [:not-a-real-schema-type]))))
  (is (= :invalid-schema (:reason (tla/values [:not-a-real-schema-type])))))

(deftest comparison-operators-require-exactly-two-arguments
  (doseq [operator [:= :not= :< :<= :> :>=]]
    (doseq [args [[] [1] [1 2 3]]]
      (let [result (tla/expression (into [operator] args) {})]
        (is (= :unsupported (:status result)))
        (is (= :wrong-arity (:reason result)))
        (is (= operator (:operator result)))
        (is (= (count args) (:arity result))))))
  (is (= "(1 + 2 + 3)" (tla/expression [:+ 1 2 3] {})))
  (is (= (str "(TRUE " "/\\" " FALSE " "/\\" " TRUE)")
         (tla/expression [:and true false true] {}))))
