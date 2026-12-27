(ns hive-domain.mutate-relation-test
  "The mutant checker reads the declared step laws. A `:relation` law
   `:checked-on` a transition must hold at every move the mutation adds to
   that transition; a guard mutant that adds only a move the law forbids,
   here a self-loop no invariant, dead end or goal can see, is KILLED by it,
   with the witness the certificate writes for the same kill.

   RED on staging before this change: `mutate/unjustified` read invariants,
   goals and domain exits only, so the Close mutant below survived and
   `prove` reported it as `:mutant-survived`."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.mutate :as mutate]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private phase [:get [:var :state] :phase])
(def ^:private rows [:get [:var :state] :rows])

(def ^:private close-only-pending
  {:kind :relation :params {:state :t/state}
   :checked-on {:transition :t/close}
   :assert [:= phase :pending]})

(def ^:private toy
  "Insert writes the row, Close lands a pending charge with its row. Close's
   guard holds `phase = pending`; dropping it enables only the self-loop
   landed -> landed, which no invariant, dead end or goal sees."
  {:domain/id :t/v1
   :domain/version "1.0.0"
   :types {:t/state {:schema [:map {:closed true}
                              [:phase [:enum :pending :landed]]
                              [:rows [:int {:min 0 :max 1}]]]}
           :t/input {:schema [:enum :go]}}
   :operations {}
   :laws {:t/landed-has-its-row {:kind :invariant :params {:state :t/state}
                                 :assert [:implies [:= phase :landed] [:= rows 1]]}}
   :machines {:t/charge
              {:state :t/state
               :initial {:phase :pending :rows 0}
               :invariants [:t/landed-has-its-row]
               :terminal [:= phase :landed]
               :transitions
               {:t/insert {:id :t/insert :state :t/state :input :t/input :input-domain [:go]
                           :guard [:and [:= rows 0] [:= phase :pending]]
                           :updates {:rows [:+ rows 1]}}
                :t/close {:id :t/close :state :t/state :input :t/input :input-domain [:go]
                          :guard [:and [:= phase :pending] [:= rows 1]]
                          :updates {:phase :landed}}}}}})

(def ^:private with-law (assoc-in toy [:laws :t/close-only-pending] close-only-pending))

(def ^:private close-mutant [:t/close [:= phase :pending]])

(defn- machine [spec] (get-in (domain/compile-domain spec) [:machines :t/charge]))

(defn- survivors [spec]
  (set (map (juxt :transition :dropped) (mutate/unjustified (machine spec)))))

(deftest a-mutant-only-a-step-law-forbids-is-killed
  (testing "without the law the Close mutant survives: it adds only landed -> landed"
    (is (contains? (survivors toy) close-mutant)))
  (testing "with the step law declared the mutant checker kills it"
    (is (not (contains? (survivors with-law) close-mutant))))
  (testing "the other mutants keep their verdicts"
    (is (= (disj (survivors toy) close-mutant) (survivors with-law)))))

(deftest the-kill-names-the-law-the-state-and-the-step
  (let [original (machine with-law)
        mutant (some #(when (= close-mutant [(:transition %) (:dropped %)]) (:machine %))
                     (mutate/guard-mutants original))
        result (mutate/check-mutant original mutant)]
    (is (:refuted? result))
    (is (= [] (:invariant-violations result)) "no invariant sees the added move")
    (is (= [{:kind :relation :law :t/close-only-pending
             :state {:phase :landed :rows 1} :step [:t/close :go]}]
           (:relation-violations result)))))

(deftest a-law-is-read-only-at-the-moves-the-mutation-adds
  (testing "a move the original already takes is not judged on the mutant"
    (let [original (machine with-law)
          result (mutate/check-mutant original original)]
      (is (= [] (:relation-violations result)))
      (is (:ok? result)))))

(deftest a-law-checked-on-one-input-reads-only-that-input
  (let [two-inputs (-> with-law
                       (assoc-in [:types :t/input :schema] [:enum :go :retry])
                       (assoc-in [:machines :t/charge :transitions :t/close :input-domain]
                                 [:go :retry]))
        on-retry (assoc-in two-inputs [:laws :t/close-only-pending :checked-on :input] :retry)
        original (machine on-retry)
        mutant (some #(when (= close-mutant [(:transition %) (:dropped %)]) (:machine %))
                     (mutate/guard-mutants original))]
    (is (= [[:t/close :retry]]
           (mapv :step (:relation-violations (mutate/check-mutant original mutant)))))))

(deftest a-machine-with-no-step-law-carries-no-relations
  (is (not (contains? (machine toy) :relations)))
  (is (= {:t/close-only-pending {:transition :t/close :expression [:= phase :pending]
                                 :state-params [:state]}}
         (:relations (machine with-law)))))
