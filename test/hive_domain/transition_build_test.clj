(ns hive-domain.transition-build-test
  "Properties of the transition validator's pure stages: the derived facts, the
   ordered check table and the artifact refusal railway."
  (:require [clojure.edn :as edn]
            [clojure.test :refer [deftest is]]
            [clojure.test.check.generators :as gen]
            [hive-domain.transition-build :as build]
            [hive-domain.transition-test :as fixture]
            [hive-test.trifecta :refer [deftrifecta]]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; The stages are private to hive-domain.transition-build; bind them here as
;; values so the trifecta facets can name them.
(def ^:private transition-facts @#'build/transition-facts)
(def ^:private transition-errors @#'build/transition-errors)
(def ^:private closed-under-steps? @#'build/closed-under-steps?)
(def ^:private artifact-refusal @#'build/artifact-refusal)
(def ^:private artifact-context @#'build/artifact-context)

(def ^:private machine-id :settlement/retry-machine)

(def ^:private gen-input-domain
  "Subsets of the retry inputs, including attempts outside the input type."
  (gen/fmap (comp vec distinct)
            (gen/vector (gen/fmap (fn [n] {:kind :retry :attempt n})
                                  (gen/choose 0 3))
                        0 4)))

(def ^:private gen-transition
  (gen/fmap #(assoc fixture/settlement-retry :input-domain %) gen-input-domain))

(deftrifecta facts-are-derived-for-every-input-domain
  hive-domain.transition-build-test/transition-facts
  {:apply? true
   :gen (gen/fmap (fn [t] [t fixture/settlement-domain machine-id]) gen-transition)
   :pred (fn [facts] (every? boolean? (map facts [:input-valid? :enabled-total?])))
   :num-tests 50})

(deftrifecta an-input-outside-its-type-is-reported
  hive-domain.transition-build-test/transition-errors
  {:gen (gen/fmap #(transition-facts % fixture/settlement-domain machine-id)
                  gen-transition)
   :pred vector?
   :num-tests 50})

(deftrifecta the-fixture-retry-is-closed-under-its-steps
  hive-domain.transition-build-test/closed-under-steps?
  {:gen (gen/return fixture/settlement-retry)
   :pred true?
   :num-tests 1})

(deftest errors-follow-the-check-table-order
  (let [facts (transition-facts (assoc fixture/settlement-retry :input :settlement/missing)
                                fixture/settlement-domain machine-id)]
    (is (= [:missing-input-type :input-domain-outside-type
            :enabled-transition-leaves-finite-state-domain]
           (mapv :kind (transition-errors facts))))))

(def ^:private artifact-data
  (delay (edn/read-string (build/artifact machine-id fixture/settlement-retry
                                          fixture/settlement-domain))))

(deftrifecta a-faithful-artifact-is-never-refused
  hive-domain.transition-build-test/artifact-refusal
  {:gen (gen/fmap (fn [_] (artifact-context @artifact-data fixture/settlement-domain))
                  (gen/return nil))
   :pred nil?
   :num-tests 1})

(deftest the-first-failing-artifact-check-wins
  (let [ctx (artifact-context (assoc @artifact-data :model/version "v0"
                                     :model/provenance {})
                              fixture/settlement-domain)]
    (is (= :hive-domain/unsupported-model-version
           (:error (second (artifact-refusal ctx)))))))
