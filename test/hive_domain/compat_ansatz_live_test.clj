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
            [hive-domain.tools :as tools]
            [hive-domain.compat-named-pairs :as named]
            [hive-domain.compat-field-pairs :as fields]
            [hive-domain.compat-misstated-pairs :as misstated]
            [hive-domain.compat-quantified-pairs :as quantified])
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
    (doseq [[id {:keys [why]} :as pair] (concat pairs/incompatible pairs/beyond-the-precondition)]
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
      (doseq [[id {:keys [kind why]} :as pair] (concat pairs/misread named/misnamed named/misplaced
                                                     named/refused-although-compatible
                                                     fields/without-a-type misstated/refused
                                                     misstated/outside-the-frame
                                                     misstated/wrong-types
                                                     quantified/refused)]
        (testing (str kind " " id ": " why)
          (let [report (judge backend pair)]
            (is (false? (:compatible? report)))
            (is (not-any? #{:error} (map :status (vals (:results report))))))))
      (doseq [[id :as pair] (concat pairs/compatible-too named/compatible
                                    misstated/within-the-frame fields/with-a-type
                                    quantified/fitting)]
        (testing id
          (let [report (judge backend pair)]
            (is (true? (:compatible? report)) (pr-str (outcomes report)))
            (is (every? :verified? (vals (:results report))))))))
    (kernel/skip! "no pair was judged")))

(deftest ^:kernel only-a-proof-over-the-declared-types-establishes-compatibility
  (let [types {:q/mid {:schema [:int {:min 0 :max 3}]}
               :q/row {:schema [:map [:n [:int {:min 2 :max 3}]]]}
               :q/empty {:schema [:map]}}
        r {:types types :params {:a :q/mid} :pre [:>= [:var :a] 2]
           :post [:>= [:var :result] 2]}
        p {:params {:x :q/mid} :post [:= [:var :result] [:var :x]]}
        pair {:required r :provided p :param-map {:a :x}}
        narrow (get pairs/incompatible :narrower-parameter)]
    (doseq [backend [{:lower true} {:lower false} {:model [0 1]}]]
      (let [report (judge backend [:narrow narrow])]
        (is (false? (:compatible? report)))
        (is (= 2 (count (:open report))))
        (is (not-any? #(= :proven (:status %)) (vals (:results report))))
        (is (= (true? (:lower backend)) (true? (:lowerable? report))))
        (when (:model backend) (is (= :model (:checked report))))))
    (if-let [backend (live-backend)]
      (do
        (doseq [[id candidate]
                [[:caller-pre pair]
                 [:field {:required {:params {:a :q/row} :types types
                                     :post [:>= [:get [:var :a] :n] 2]}
                          :provided {:params {:a :q/row}}}]
                 [:open-map {:required {:params {:a :q/row} :types types}
                             :provided {:params {:a :q/empty}}}]]]
          (let [report (judge backend [id candidate])]
            (is (:compatible? report) (pr-str [id (outcomes report)]))
            (is (every? :verified? (vals (:results report))))))
        (doseq [[id candidate]
                [[:unconstrained (assoc-in pair [:required :pre] true)]
                 [:changing-state {:required {:frame #{:n} :pre [:>= [:var :n] 2]
                                              :post [:>= [:var :n] 2]}
                                   :provided {:frame #{:n} :post [:>= [:var :n] 0]}}]]]
          (is (false? (:compatible? (judge backend [id candidate])))))
        (doseq [side [{:params {:x :q/missing}} {:output :q/missing}]]
          (let [report (judge backend [:missing {:required side :provided side}])]
            (is (false? (:compatible? report)))
            (is (some #(= {:reason :undefined-type :type :q/missing} (:refusal %))
                      (vals (:results report))))))
        (doseq [pre [false [:> [:var :a] 3]]]
          (let [report (judge backend [:empty (assoc-in pair [:required :pre] pre)])]
            (is (some #(= :no-possible-call (:reason %)) (vals (:results report)))))))
      (kernel/skip! "no pair was judged"))))
