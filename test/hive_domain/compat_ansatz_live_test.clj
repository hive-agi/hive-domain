(ns hive-domain.compat-ansatz-live-test
  "`compat/check-compatibility` over the REAL Ansatz kernel, on every pair of
   `hive-domain.compat-pairs`: no incompatible pair is `:compatible? true`, and
   every compatible one is, with a kernel-verified certificate for each half.

   A theorem name is installed in the kernel environment of the JVM, so each
   run proves under fresh names."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.compat :as compat]
            [hive-domain.compat-pairs :as pairs]
            [hive-domain.kernel-skip :as kernel]
            [hive-domain.proof :as proof]
            [hive-domain.tools :as tools])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- live-backend
  "The backend over the live kernel and a fresh store, or nil without one."
  []
  (some-> (tools/ansatz-ports
           (.toFile (Files/createTempDirectory "hive-domain-compat-live"
                                               (make-array FileAttribute 0))))
          proof/ansatz-backend))

(defn judge
  "The report on `pair` through `backend`, its two sides under names no other
   run has used."
  [backend [id {:keys [required provided param-map]}]]
  (let [run (str (name id) "-" (System/nanoTime))]
    (compat/check-compatibility backend
                                (assoc required :name (keyword (str "r-" run)))
                                (assoc provided :name (keyword (str "p-" run)))
                                param-map)))

(defn- outcomes [report]
  (mapv #(select-keys % [:status :reason :refusal :error]) (vals (:results report))))

(deftest ^:kernel the-kernel-proves-no-incompatible-pair
  (if-let [backend (live-backend)]
    (doseq [[id {:keys [why]} :as pair] pairs/incompatible]
      (testing (str id ": " why)
        (let [report (judge backend pair)]
          (is (false? (:compatible? report)))
          (is (seq (:open report)))
          (is (not-any? #{:error} (map :status (vals (:results report))))
              "judged, not merely failed"))))
    (kernel/skip! "no pair was judged")))

(deftest ^:kernel the-kernel-proves-every-compatible-pair
  (if-let [backend (live-backend)]
    (doseq [[id :as pair] pairs/compatible]
      (testing id
        (let [report (judge backend pair)]
          (is (true? (:compatible? report)) (pr-str (outcomes report)))
          (is (every? :verified? (vals (:results report)))))))
    (kernel/skip! "no pair was judged")))

(deftest ^:kernel the-kernel-proves-no-pair-once-misread
  (if-let [backend (live-backend)]
    (do
      (doseq [[id {:keys [kind why]} :as pair] pairs/misread]
        (testing (str kind " " id ": " why)
          (let [report (judge backend pair)]
            (is (false? (:compatible? report)))
            (is (not-any? #{:error} (map :status (vals (:results report))))))))
      (doseq [[id :as pair] pairs/compatible-too]
        (testing id
          (let [report (judge backend pair)]
            (is (true? (:compatible? report)) (pr-str (outcomes report)))
            (is (every? :verified? (vals (:results report))))))))
    (kernel/skip! "no pair was judged")))
