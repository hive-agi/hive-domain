(ns hive-domain.compat-names-test
  "A parameter whose value before the call an assertion speaks of is state, also
   when the parameter has a namespace."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.compat :as compat]
            [hive-domain.compat-named-pairs :as named]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- report [{:keys [required provided param-map domain]}]
  (compat/check-compatibility {:model domain} required provided param-map))

(defn- refusals [id]
  (let [{:keys [required provided param-map]} (get named/misnamed id)]
    (mapv :refusal (compat/compatibility-obligations required provided param-map))))

(deftest a-pair-with-the-old-value-of-a-parameter-is-refused-under-each-spelling
  (is (= 16 (count named/misnamed)))
  (doseq [[id {:keys [why] :as pair}] named/misnamed]
    (testing (str id ": " why)
      (let [{:keys [compatible? results obligations]} (report pair)]
        (is (false? compatible?))
        (is (= [:unsupported :unsupported] (map :status (vals results))) "neither half is stated")
        (is (some #{:parameter-is-state :parameter-in-a-reserved-namespace}
                  (map :reason (vals results))))
        (is (every? #(m/validate compat/Obligation %) (vals obligations)))))))

(deftest a-pair-whose-names-have-one-role-each-and-fit-stays-compatible
  (doseq [[id pair] named/compatible]
    (testing id
      (let [{:keys [results]} (report pair)]
        (is (= [:checked :checked] (map :status (vals results))) (pr-str results))))))

(deftest a-name-that-may-be-state-is-never-the-result
  (is (= 30 (count named/misplaced)))
  (doseq [[id {:keys [why] :as pair}] named/misplaced]
    (testing (str id ": " why)
      (let [{:keys [compatible? results obligations]} (report pair)]
        (is (false? compatible?))
        (is (some #{:refuted :unsupported} (map :status (vals results))))
        (is (every? #(m/validate compat/Obligation %) (vals obligations)))))))

(deftest a-name-with-no-clear-role-is-refused-by-name
  (let [refusal (fn [id]
                  (let [{:keys [required provided param-map]} (get named/misplaced id)
                        [pre post] (map :refusal (compat/compatibility-obligations
                                                  required provided param-map))]
                    (is (= pre post) "neither half is stated")
                    pre))]
    (is (= {:reason :result-not-clear :side :provided :names [:m :n]} (refusal :two-names-left)))
    (is (= {:reason :result-not-clear :side :provided :names [:a/n]}
           (refusal :state-another-namespace-hides)))
    (is (= {:reason :result-not-clear :side :provided :names [:a/n]}
           (refusal :short/state-one-side-knows)))
    (is (= {:reason :old-value-not-clear :side :provided :variable :old/n :names [:a/n :b/n]}
           (refusal :one-old-value-of-two-variables)))))

(deftest a-name-the-other-side-uses-for-something-else-is-not-the-result
  (let [refusals (fn [required provided param-map]
                   (distinct (map :refusal (compat/compatibility-obligations
                                            required provided param-map))))
        wants-two {:params {} :post [:>= [:var :result] 2]}]
    (testing "not even one of the names a result has"
      (is (= [{:reason :two-names-for-the-result :variable :output}]
             (refusals (assoc wants-two :frame #{:output})
                       {:params {} :frame #{} :post [:>= [:var :output] 2]} nil))))
    (testing "nor one the map says is another name of the caller"
      (is (= [{:reason :result-not-clear :side :provided :names [:s]}]
             (refusals wants-two {:params {} :post [:>= [:var :s] 2]} {:n :s}))))
    (testing "without the map it is the result"
      (is (= [nil] (refusals wants-two {:params {} :post [:>= [:var :s] 2]} nil))))))

(deftest an-old-value-that-may-be-that-of-a-parameter-makes-it-state
  (doseq [[id {:keys [required provided]}] named/refused-although-compatible]
    (testing id
      (is (= [{:reason :parameter-is-state :parameter :a/n :old-value :old/n}]
             (distinct (map :refusal (compat/compatibility-obligations required provided))))))))

(deftest a-name-only-the-map-has-is-paired-with-its-old-value
  (doseq [[y n old-y old-n] [[:y :n :old/y :old/n] [:b/y :d/n :old.b/y :old.d/n]
                             [:b/y :d/n :old/y :old/n]]]
    (testing (str old-y " is the old value of " y)
      (let [side {:params {} :post [:= [:var n] [:+ [:var :result] 1]]}]
        (is (= {:reason :names-mapped-together :names (vec (sort [n y])) :onto n}
               (:refusal (first (compat/compatibility-obligations
                                 side side {y n old-y old-n})))))))))

(deftest the-refusal-names-the-parameter-and-its-old-value
  (let [changed {:reason :parameter-is-state :parameter :a/n :old-value :old/n}]
    (is (= [changed changed] (refusals :old/decrement)))
    (is (= [changed changed] (refusals :old/old-value-only-the-caller-reads))))
  (is (= {:reason :parameter-in-a-reserved-namespace :parameter :old/n}
         (first (refusals :old/parameter-named-like-an-old-value))))
  (is (= {:reason :parameter-in-a-reserved-namespace :parameter :old.a/n}
         (first (refusals :old.a/old-value-given-as-a-parameter)))))

(deftest the-refusal-names-the-old-value-under-its-full-name-too
  (let [side {:params [:a/n] :post [:>= [:var :result] [:var :old.a/n]]}]
    (is (= [{:reason :parameter-is-state :parameter :a/n :old-value :old.a/n}]
           (distinct (map :refusal (compat/compatibility-obligations side side)))))))

(deftest a-caller-whose-own-parameter-may-change-is-refused-in-the-providers-names
  (let [required {:params [:a/n] :post [:>= [:var :a/n] [:var :old/n]]}]
    (is (= {:reason :parameter-is-state :parameter :x :old-value :old/n}
           (:refusal (first (compat/compatibility-obligations
                             required {:params [:x]} {:a/n :x})))))))
