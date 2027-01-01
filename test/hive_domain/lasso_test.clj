(ns hive-domain.lasso-test
  (:require [clojure.test :refer [are deftest is testing]]
            [hive-domain.lasso :as lasso]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- n= [n] [:= [:get [:var :state] :n] n])

(defn- broken [law ns loop-to]
  (seq (lasso/broken-laws [(assoc law :id :x/law)]
                          {:states (mapv #(hash-map :n %) ns) :loop-to loop-to})))

(deftest a-law-is-broken-by-what-the-endless-run-visits
  (are [law ns loop-to broken?] (= broken? (some? (broken law ns loop-to)))
    ;; something happens in the end: anywhere on the run
    {:kind :liveness :expression (n= 2)} [0 1] 0 true
    {:kind :liveness :expression (n= 0)} [0 1] 1 false
    {:expression (n= 2)} [0 1] 0 true
    ;; again and again: inside the loop
    {:kind :always-eventually :expression (n= 0)} [0 1] 1 true
    {:kind :always-eventually :expression (n= 0)} [0 1] 0 false
    ;; an answer: at the same state, later, or before it in the loop
    {:kind :leads-to :antecedent (n= 1) :expression (n= 0)} [0 1] 1 true
    {:kind :leads-to :antecedent (n= 1) :expression (n= 0)} [0 1] 0 false
    {:kind :leads-to :antecedent (n= 1) :expression (n= 1)} [0 1] 1 false
    {:kind :leads-to :antecedent (n= 3) :expression (n= 2)} [0 1] 0 false))

(deftest a-run-without-a-loop-breaks-nothing
  (doseq [loop-to [nil -1 2]]
    (is (nil? (broken {:kind :liveness :expression (n= 2)} [0 1] loop-to))))
  (is (= [] (lasso/broken-laws nil nil))))

(deftest a-counterexample-of-recife-keeps-the-state-in-its-slot
  (testing "every law that is false on the run is named, in order"
    (is (= [:x/a :x/c]
           (lasso/refuted-laws
            [{:id :x/a :kind :liveness :expression (n= 2)}
             {:id :x/b :kind :liveness :expression (n= 1)}
             {:id :x/c :kind :always-eventually :expression (n= 3)}]
            {:states [{:hive-domain/state {:n 0}} {:hive-domain/state {:n 1}}] :loop-to 0})))))
