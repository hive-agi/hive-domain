(ns hive-domain.compat-quantified-test
  "A contradiction is found under a quantifier as it is when written out."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.compat :as compat]
            [hive-domain.compat.call :as call]
            [hive-domain.compat-quantified-pairs :as quantified]
            [hive-domain.expr :as expr]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- refusals [{:keys [required provided]}]
  (mapv :refusal (compat/compatibility-obligations required provided)))

(defn- written-out
  "`pair` with every quantifier of its assertions expanded."
  [pair]
  (let [expanded (fn [contract half]
                   (cond-> contract (contains? contract half) (update half expr/unrolled)))
        side #(reduce expanded % [:pre :post])]
    (-> pair (update :required side) (update :provided side))))

(deftest a-contradiction-under-a-quantifier-is-refused-by-name
  (doseq [[id {:keys [why] :as pair}] quantified/refused]
    (testing (str id ": " why)
      (is (= (:refusals pair) (refusals (written-out pair))) "written out")
      (is (= (:refusals pair) (refusals pair))))))

(deftest a-pair-that-can-call-and-end-is-stated-under-a-quantifier
  (doseq [[id pair] quantified/fitting]
    (testing id
      (is (= [nil nil] (refusals pair))))))

(deftest an-assertion-that-cannot-be-expanded-is-read-as-it-is-written
  (let [impossible? (fn [pre]
                      (call/impossible? {:types {:q/digit {:schema [:int {:min 0 :max 9}]}}
                                         :params {:x :q/digit} :pre pre}))
        below-x (fn [quantifier assertion] [quantifier [:k 0 [:var :x]] assertion])]
    (testing "it hides none beside it"
      (is (true? (impossible? [:and (below-x :every [:>= [:var :k] 0]) [:> [:var :x] 9]]))))
    (testing "it is evaluated itself"
      (is (true? (impossible? (below-x :some [:> [:var :k] 9]))))
      (is (false? (impossible? (below-x :some [:> [:var :k] 7])))))))
