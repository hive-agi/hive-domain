(ns hive-domain.mutate-view-test
  "mutate/explore and mutate/classify on a certificate view whose finite state
   domain is declared at machine level only. The view keeps `:state-domain` on
   the machine, so a lowering that reads it off each transition sees no state
   at all: every guard is false, the original explores one state and no move,
   and every guard mutant reads as stutter-equivalent. The machine is the
   shape of an allocation machine where this was found."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.certificate :as cert]
            [hive-domain.core :as domain]
            [hive-domain.mutate :as mutate]
            [hive-domain.stateful :as stateful]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private st [:get [:var :state] :a/status])
(def ^:private lc [:get [:var :state] :a/lifecycle])

(def ^:private none {:a/status :available :a/lifecycle :none})
(def ^:private active {:a/status :allocated :a/lifecycle :active})
(def ^:private returned {:a/status :available :a/lifecycle :returned})

(def ^:private allocation-spec
  "Allocate from none or returned, return or delete an active allocation,
   delete a returned one. The state domain is declared on the MACHINE only."
  {:domain/id :a/v1
   :domain/version "1.0.0"
   :types {:a/state {:schema [:map {:closed true}
                              [:a/status [:enum :available :allocated]]
                              [:a/lifecycle [:enum :none :active :returned]]]}
           :a/input {:schema [:enum :go]}}
   :operations {}
   :laws {:a/status-consistent
          {:kind :invariant
           :assert [:or
                    [:and [:= st :allocated] [:= lc :active]]
                    [:and [:= st :available] [:not= lc :active]]]}}
   :machines
   {:a/allocation
    {:state :a/state
     :initial none
     :state-domain [none active returned]
     :invariants [:a/status-consistent]
     :transitions
     {:a/allocate {:id :a/allocate :state :a/state :input :a/input :input-domain [:go]
                   :guard [:and [:= st :available] [:not= lc :active]]
                   :updates {:a/status :allocated :a/lifecycle :active}}
      :a/return {:id :a/return :state :a/state :input :a/input :input-domain [:go]
                 :guard [:= lc :active]
                 :updates {:a/status :available :a/lifecycle :returned}}
      :a/delete-active {:id :a/delete-active :state :a/state :input :a/input
                        :input-domain [:go]
                        :guard [:= lc :active]
                        :updates {:a/status :available :a/lifecycle :none}}
      :a/delete-settled {:id :a/delete-settled :state :a/state :input :a/input
                         :input-domain [:go]
                         :guard [:= lc :returned]
                         :updates {:a/status :available :a/lifecycle :none}}}}}})

(def ^:private view (cert/machine-view allocation-spec :a/allocation))

(def ^:private original-moves
  "The five moves between distinct states, enumerated by hand."
  #{[none active] [active returned] [active none] [returned none] [returned active]})

(defn- explored
  "What `mutate`'s explorer reaches of `machine` through `stateful/machine`:
   the state set, the moves between distinct states, and completeness."
  [machine]
  (let [{:keys [states edges complete?]} (#'mutate/explore (stateful/machine machine))]
    {:states (set (keys states))
     :moves (#'mutate/moves-between-distinct-states edges)
     :complete? complete?}))

(deftest the-spec-is-valid-and-the-view-keeps-the-domain-on-the-machine
  (is (:valid? (domain/check allocation-spec)))
  (is (= [none active returned] (:state-domain view)))
  (is (not-any? #(contains? % :state-domain) (vals (:transitions view)))
      "no transition of the view carries a state domain of its own"))

(deftest the-original-view-explores-every-state-and-move
  (testing "anti-vacuity: 3 states and 5 moves between distinct states"
    (is (= {:states #{none active returned} :moves original-moves :complete? true}
           (explored view))))
  (testing "the view explores exactly as the compiled machine does"
    (let [compiled (get-in (domain/compile-domain allocation-spec) [:machines :a/allocation])]
      (is (= (explored compiled) (explored view)))))
  (testing "the original has no domain exit"
    (is (= {:exits [] :complete? true} (mutate/domain-exits view)))))

(deftest the-certificate-kill-matrix-on-the-view-is-not-vacuous
  (let [c (cert/generate view {:version "test-1"})]
    (is (= 3 (count (:states c))))
    (is (= {:survived 5} (frequencies (map :verdict (:mutants c))))
        "no law of the machine refutes any guard mutant")
    (testing "the stateful mutant check on the view agrees with the certificate"
      (is (= (set (map (juxt :transition :dropped) (mutate/guard-mutants view)))
             (set (map (juxt :transition :dropped) (mutate/unjustified view))))
          "a view lowered without its domain is stuck everywhere, and the
           dead-end invariant would kill every mutant"))))

(deftest a-guard-mutant-that-adds-a-move-between-distinct-states-is-unjustified
  (let [mutants (mutate/guard-mutants view)
        return-mutant (some #(when (= :a/return (:transition %)) %) mutants)
        {:keys [unjustified equivalent]} (mutate/classify view mutants)]
    (is (= 5 (count mutants)))
    (testing "return made unconditional adds the move none -> returned"
      (is (= (conj original-moves [none returned])
             (:moves (explored (:machine return-mutant))))))
    (testing "it is classified unjustified, not stutter-only"
      (is (= [[:a/return [:= lc :active]]]
             (mapv (juxt :transition :dropped) unjustified))))
    (testing "the redundant and self-loop-only drops stay equivalent"
      (is (= [{:transition :a/allocate :dropped [:= st :available] :class :stutter-only}
              {:transition :a/allocate :dropped [:not= lc :active] :class :stutter-only}
              {:transition :a/delete-active :dropped [:= lc :active] :class :stutter-only}
              {:transition :a/delete-settled :dropped [:= lc :returned] :class :stutter-only}]
             equivalent)))))
