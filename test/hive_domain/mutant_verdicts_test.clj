(ns hive-domain.mutant-verdicts-test
  "The guard mutants that are killed, those that survive and why each mutated
   spec is refused stay as `test/fixtures/mutants/verdicts.edn` records them.
   The file was written by `bench-mutants/profile.clj` before the check was made
   faster, so the faster check judges the same."
  (:require [clojure.edn :as edn]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.adapter.malli :as adapter]
            [hive-domain.core :as domain]
            [hive-domain.examples.caixa :as caixa]
            [hive-domain.mutant-speed-fixture :as fixture]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private recorded
  (delay (edn/read-string (slurp "test/fixtures/mutants/verdicts.edn"))))

(deftest the-same-mutants-are-killed-and-the-same-survive
  (let [spec (fixture/spec)
        machines (fixture/machine-verdicts (domain/compile-domain spec))]
    (testing "each mutated machine"
      (is (= (keys (:machines @recorded)) (keys machines)))
      (doseq [[id verdicts] (:machines @recorded)]
        (is (= verdicts (get machines id)) (pr-str id))))
    (testing "each mutated spec, with the subject and reason of every refusal"
      (is (= (:specs @recorded) (fixture/spec-verdicts spec :caixa/machine))))
    (testing "the record holds mutants of both kinds"
      (is (= #{true false}
             (into #{} (comp (mapcat (comp :dropped val)) (map :killed?)) (:machines @recorded)))))))

(defn- raises
  "How many forms `check` of `spec` raises to neutral types."
  [spec]
  (let [calls (atom 0)
        raise adapter/raise]
    (with-redefs [adapter/raise (fn [form] (swap! calls inc) (raise form))]
      (domain/check spec))
    @calls))

(deftest a-type-no-machine-reads-costs-check-no-typing
  (let [spec (caixa/spec)
        unread (into {} (map (fn [n] [(keyword "unread" (str "t" n)) :int])) (range 50))
        added (- (raises (update spec :types merge unread)) (raises spec))]
    (is (<= added (* 10 (count unread)))
        (str added " more forms raised for " (count unread) " types no machine reads"))))
