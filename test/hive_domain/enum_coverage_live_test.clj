(ns hive-domain.enum-coverage-live-test
  "The kernel decides a coverage goal over two enums of four values whose
   guards mix `:=` and `:in`, inside the heap of the kernel gate."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.kernel-skip :as kernel]
            [hive-domain.lower-enum-test :refer [four-valued-coverage]]
            [hive-domain.lower.ansatz :as ansatz]
            [hive-domain.lowering-agreement.tools :as tools]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- refusal
  "What the kernel says against `expression`, or nil when it proves it."
  [{:keys [prove]} label expression]
  (let [law (keyword (str "coverage" (System/nanoTime)) label)
        {:keys [theorem params prop tactics]}
        (ansatz/lower (assoc four-valued-coverage :law law :expression expression))]
    (prove theorem params prop tactics)))

(deftest ^:kernel the-kernel-decides-a-coverage-over-four-valued-enums
  (if-let [kernel (tools/kernel)]
    (let [[_ _ [_ & branches] :as covered] (:expression four-valued-coverage)]
      (is (nil? (refusal kernel "whole" covered)))
      (testing "without a branch the goal is false, and is refused"
        (is (string? (refusal kernel "partial"
                              [:implies true (into [:or] (rest branches))])))))
    (kernel/skip! "the coverage over four-valued enums was not measured")))
