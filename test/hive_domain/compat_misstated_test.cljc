(ns hive-domain.compat-misstated-test
  "A contract that is wrong in itself is refused by name, never judged."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.compat :as compat]
            [hive-domain.compat-misstated-pairs :as misstated]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(deftest a-contract-wrong-in-itself-is-refused-by-name
  (doseq [[id {:keys [why refusal required provided param-map]}] misstated/refused]
    (testing (str id ": " why)
      (is (= [refusal refusal]
             (map :refusal (compat/compatibility-obligations required provided param-map)))))))

(deftest a-type-wrong-in-itself-is-refused-by-name
  (doseq [[id {:keys [why refusals required provided]}] misstated/wrong-types]
    (testing (str id ": " why)
      (is (= refusals (map :refusal (compat/compatibility-obligations required provided))))))
  (testing "one value is enough for a type"
    (let [side {:types {:p/one {:schema [:int {:min 1 :max 1}]}} :params {:x :p/one}}]
      (is (= [nil nil] (map :refusal (compat/compatibility-obligations side side))))))
  (testing "one that neither side uses is left alone"
    (let [side {:types {:p/unused {:type :double} :p/int {:schema :int}} :params {:x :p/int}}]
      (is (= [nil nil] (map :refusal (compat/compatibility-obligations side side)))))))

(deftest what-the-effect-of-the-provider-assigns-counts-as-changed
  (let [report (fn [{:keys [required provided param-map]}]
                 (compat/check-compatibility {:lower true} required provided param-map))]
    (doseq [[id {:keys [why variables] :as pair}] misstated/outside-the-frame]
      (testing (str id ": " why)
        (is (= [{:reason :frame-not-contained :variables variables}]
               (keep :refusal (vals (:results (report pair))))))))
    (doseq [[id pair] misstated/within-the-frame]
      (testing id
        (is (true? (:lowerable? (report pair))))))
    (testing "a provider that declares no frame is told that first"
      (is (= [{:reason :frame-not-declared}]
             (keep :refusal (vals (:results (report {:required {:frame #{:n}}
                                                     :provided {:effect {:k 1}}})))))))
    (testing "what it assigns outside its frame is not reported as unchanged"
      (is (= {} (select-keys (report {:required {:post [:>= [:var :k] 1]}
                                      :provided {:frame #{} :effect {:k 1}
                                                 :post [:>= [:var :k] 1]}})
                             [:not-assumed-unchanged]))))))
