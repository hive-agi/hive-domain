(ns hive-domain.nil-successor-test
  "Both readers of `transition/step` outside `check` mishandled its nil
   successor: the stateful check threw a NullPointerException on the nil, and
   `mutate/unjustified` answered an empty report because the original machine
   was never explored. A nil successor from an enabled step is a domain exit,
   reported as data with its state, its input and its next value."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.mutate :as mutate]
            [hive-domain.prove :as prove]
            [hive-domain.refused-machine :as refused]
            [hive-domain.stateful :as lowering]
            [hive-test.stateful :as stateful]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private level [:get [:var :state] :level])
(def ^:private machine [:machines :m/machine])
(def ^:private bump-id :m/bump)

(def ^:private m-machine
  "`check` refuses this machine: its only step is enabled at level 1 and writes
   level 2, outside the declared domain `[{:level 0} {:level 1}]`. Every test
   reaches it through `compile-unchecked`, so the layer below `check` is the
   one under test."
  {:state :m/state :initial {:level 0} :commands {}
   :invariants [:m/low] :liveness []
   :state-domain [{:level 0} {:level 1}]
   :transitions
   {:m/bump {:id :m/bump :state :m/state :input :m/input
             :input-domain [{:go true}] :guard true
             :updates {:level [:+ level 1]}}}})

(def ^:private leaving
  {:domain/id :m/v1 :domain/version "1.0.0" :operations {}
   :types {:m/state {:schema [:map {:closed true} [:level [:int {:min 0 :max 2}]]]}
           :m/input {:schema [:map {:closed true} [:go :boolean]]}}
   :laws {:m/low {:kind :invariant :params {:state :m/state}
                  :assert [:<= level 1] :targets #{:recife}}}
   :machines {:m/machine m-machine}})

(defn- compiled-machine
  "The compiled `:m/machine` of `leaving`, compiled by `compile-unchecked`."
  []
  (get-in (refused/exits-only leaving) machine))

(defn- exiting
  "The exit record `lowered` reaches at its exiting pair."
  [lowered]
  ((get-in lowered [:commands bump-id :next]) {:level 1} {:go true}))

(deftest the-stateful-check-reports-the-exit-as-a-violation-not-an-exception
  (let [lowered (lowering/machine (compiled-machine))
        result (stateful/check lowered)
        violation (first (:invariant-violations result))]
    (testing "the exiting step lowers to an exit record, not to a bare nil"
      (let [exited (exiting lowered)]
        (is (lowering/exit? exited))
        (is (= {:level 1} (:state (lowering/exit-data exited))))
        (is (= {:go true} (:input (lowering/exit-data exited))))
        (is (nil? (:next (lowering/exit-data exited))))))
    (testing "the check answers instead of throwing, and names the violation"
      (is (= [:hive-domain/no-domain-exit] (map :invariant (:invariant-violations result))))
      (is (false? (:ok? result))))
    (testing "the violation carries the state, the input and the nil next, at its shortest path"
      (is (= {:level 1} (:state (lowering/exit-data (:state violation)))))
      (is (= {:go true} (:input (lowering/exit-data (:state violation)))))
      (is (nil? (:next (lowering/exit-data (:state violation)))))
      (is (= [[:m/bump {:go true}] [:m/bump {:go true}]] (:path violation))))))

(deftest the-stateful-check-never-passes-a-machine-with-an-enabled-exit
  ;; A direct caller of the lowering sees the exit as a violation, and the law
  ;; reads the record's own state, so a law written over fields does not throw
  ;; on the nil either.
  (let [lowered (lowering/machine (compiled-machine))]
    (is (contains? (:invariants lowered) :hive-domain/no-domain-exit))
    (is (= [:hive-domain/no-domain-exit]
           (map :invariant (:invariant-violations (stateful/check lowered)))))
    (is (false? (:ok? (stateful/check lowered))))))

(deftest the-mutant-report-reports-the-originals-exit
  ;; The report used to answer `{:mutants 1 :unjustified []}`: the mutant is
  ;; refuted by the exit it enables, and the ORIGINAL machine, whose reachable
  ;; exit no law refutes, was never explored, so the report said nothing about
  ;; it.
  (let [compiled (compiled-machine)
        report (get (prove/mutants {:machines {:m/machine compiled}} mutate/unjustified)
                    :m/machine)]
    (testing "the mutant guard is still refuted by the exit it enables"
      (is (= 1 (:mutants report)))
      (is (= [] (:unjustified report))))
    (testing "the original machine's own reachable exit is reported"
      (is (= [{:state {:level 1} :transition :m/bump :input {:go true} :next nil}]
             (:domain-exits report))))))
