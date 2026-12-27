(ns hive-domain.mutate-test
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.test.check.generators :as gen]
            [hive-domain.mutate :as mutate]
            [hive-domain.stateful :as lowering]
            [hive-test.stateful :as stateful]
            [hive-test.trifecta :refer [deftrifecta]]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def domain-exit-machine
  {:id :counter/domain-exit
   :initial {:counter 0}
   :transitions
   {:counter/increment
    {:id :counter/increment
     :state-domain [{:counter 0} {:counter 1}]
     :input-domain [:increment]
     :guard [:and
             [:< [:get [:var :state] :counter] 1]
             [:= [:var :input] :increment]]
     :updates {:counter [:+ [:get [:var :state] :counter] 1]}}}
   :hive-test.stateful {:initial {:counter 0} :invariants []}
   :recife {:plan {:invariants [] :liveness []}}})

(def two-goal-machine
  {:id :phase/two-goals
   :initial {:phase :a}
   :transitions
   {:phase/toggle
    {:id :phase/toggle
     :state-domain [{:phase :a} {:phase :b}]
     :input-domain [:toggle]
     :guard true
     :updates {:phase [:if
                       [:= [:get [:var :state] :phase] :a]
                       :b
                       :a]}}}
   :hive-test.stateful {:initial {:phase :a}
                        :invariants []
                        :liveness [:phase/goal-a :phase/goal-b]}
   :laws {:phase/goal-a {:runtime {:predicate (fn [{:keys [state]}]
                                                 (= :a (:phase state)))}}
          :phase/goal-b {:runtime {:predicate (fn [{:keys [state]}]
                                                 (= :b (:phase state)))}}}
   :recife {:plan {:invariants [] :liveness []}}})

(def guard-machine
  {:id :counter/machine
   :initial {:a 0 :b 0}
   :terminal [:and [:>= [:get [:var :state] :a] 1] [:>= [:get [:var :state] :b] 1]]
   :transitions
   {:counter/advance
    {:id :counter/advance
     :state-domain (vec (for [a (range 3) b (range 3)] {:a a :b b}))
     :input-domain [:advance-a :advance-b]
     :guard [:and
             [:or
              [:not= [:var :input] :advance-a]
              [:< [:get [:var :state] :a] 1]]
             [:or
              [:not= [:var :input] :advance-b]
              [:< [:get [:var :state] :b] 1]]]
     :updates {:a [:if
                   [:= [:var :input] :advance-a]
                   [:min [:+ [:get [:var :state] :a] 1] 2]
                   [:get [:var :state] :a]]
               :b [:if
                   [:= [:var :input] :advance-b]
                   [:min [:+ [:get [:var :state] :b] 1] 2]
                   [:get [:var :state] :b]]}}}
   :hive-test.stateful {:initial {:a 0 :b 0}
                        :invariants [:counter/a-bounded :counter/b-bounded]}
   :laws {:counter/a-bounded {:runtime {:predicate (fn [{:keys [state]}]
                                                       (<= (:a state) 1))}}
          :counter/b-bounded {:runtime {:predicate (fn [{:keys [state]}]
                                                       (<= (:b state) 1))}}}
   :recife {:plan {:invariants [] :liveness []}}})

(def a-guard
  [:or [:not= [:var :input] :advance-a]
   [:< [:get [:var :state] :a] 1]])
(def b-guard
  [:or [:not= [:var :input] :advance-b]
   [:< [:get [:var :state] :b] 1]])

(deftrifecta guard-mutants-drop-each-top-level-conjunct
  mutate/guard-mutants
  {:gen (gen/return guard-machine)
   :pred #(and (= 2 (count %))
               (= [:counter/advance :counter/advance]
                  (mapv :transition %))
               (= [a-guard b-guard] (mapv :dropped %))
               (= [b-guard a-guard]
                  (mapv (fn [mutant]
                          (get-in mutant [:machine :transitions :counter/advance :guard])) %)))
   :num-tests 1})

(deftest dropping-a-state-bound-guard-refutes-through-domain-exit
  (let [mutant (first (mutate/guard-mutants domain-exit-machine))
        result (#'hive-domain.mutate/default-check (:machine mutant))]
    (is (false? (:ok? result)))
    (is (= [{:state {:counter 1}
             :transition :counter/increment
             :input :increment}]
           (:left-domain result)))
    (is (empty? (mutate/unjustified
                 domain-exit-machine
                 (fn [_]
                   {:refuted? false :left-domain (:left-domain result)}))))))

(deftest separate-goals-are-checked-independently
  (let [lowered (lowering/machine two-goal-machine)
        result (#'hive-domain.mutate/default-check two-goal-machine)
        exploration (#'hive-domain.mutate/explore lowered)]
    (is (true? (:ok? result)))
    (is (empty? (:dead-ends result)))
    (is (empty? (#'hive-domain.mutate/dead-ends lowered exploration)))))

(deftest dead-ends-name-the-goal-they-cannot-reach
  (let [machine (-> two-goal-machine
                    (assoc-in [:hive-test.stateful :liveness] [:phase/never])
                    (assoc-in [:laws :phase/never :runtime :predicate]
                              (constantly false)))
        result (#'hive-domain.mutate/default-check machine)]
    (is (= [{:goal :phase/never :state {:phase :a} :state-id {:phase :a}}
            {:goal :phase/never :state {:phase :b} :state-id {:phase :b}}]
           (:dead-ends result)))))

(deftest each-mutant-is-refuted-by-its-invariant
  (let [mutants (mutate/guard-mutants guard-machine)]
    (is (= 2 (count mutants)))
    (doseq [{:keys [machine]} mutants]
      (let [result (stateful/check (lowering/machine machine))]
        (is (false? (:ok? result)))
        (is (seq (:invariant-violations result)))))
    (is (empty? (mutate/unjustified guard-machine)))))

(deftest unjustified-identifies-the-mutant-whose-invariant-was-removed
  (let [without-a-invariant (-> guard-machine
                                (update-in [:hive-test.stateful :invariants]
                                           #(vec (remove #{:counter/a-bounded} %)))
                                (update :laws dissoc :counter/a-bounded))
        mutants (mutate/guard-mutants guard-machine)
        a-mutant (first (filter #(= a-guard (:dropped %)) mutants))
        a-result (stateful/check (lowering/machine (:machine a-mutant)))
        unjustified (mutate/unjustified without-a-invariant)]
    (is (= #{:counter/a-bounded}
           (set (map :invariant (:invariant-violations a-result)))))
    (is (= [a-guard] (mapv :dropped unjustified)))
    (is (= [:counter/advance] (mapv :transition unjustified)))))

(deftest accepts-an-injected-checker
  (let [seen (atom [])
        result (mutate/unjustified
                guard-machine
                (fn [machine]
                  (swap! seen conj (get-in machine [:transitions :counter/advance :guard]))
                  true))]
    (is (= 2 (count @seen)))
    (is (= 2 (count result)))
    (is (= #{a-guard b-guard} (set (map :dropped result))))))

(def ring-machine
  "0 -> 1 -> 2 -> 0. Dropping reset's guard adds the edges 0 -> 0 (a stutter)
   and 1 -> 0 (a move between two states that already exist): no law refutes
   it, and it is not equivalent."
  {:id :ring/machine
   :initial {:n 0}
   :transitions
   {:ring/inc {:id :ring/inc
               :state-domain [{:n 0} {:n 1} {:n 2}]
               :input-domain [:go]
               :guard [:< [:get [:var :state] :n] 2]
               :updates {:n [:+ [:get [:var :state] :n] 1]}}
    :ring/reset {:id :ring/reset
                 :state-domain [{:n 0} {:n 1} {:n 2}]
                 :input-domain [:go]
                 :guard [:= [:get [:var :state] :n] 2]
                 :updates {:n 0}}}
   :hive-test.stateful {:initial {:n 0} :invariants []}
   :recife {:plan {:invariants [] :liveness []}}})

(def stutter-machine
  "0 -> 1, and a no-op `ping` guarded on 1: dropping the guard only adds the
   self-loop 0 -> 0."
  {:id :stutter/machine
   :initial {:n 0}
   :terminal [:= [:get [:var :state] :n] 1]
   :transitions
   {:stutter/inc {:id :stutter/inc
                  :state-domain [{:n 0} {:n 1}]
                  :input-domain [:go]
                  :guard [:< [:get [:var :state] :n] 1]
                  :updates {:n [:+ [:get [:var :state] :n] 1]}}
    :stutter/ping {:id :stutter/ping
                   :state-domain [{:n 0} {:n 1}]
                   :input-domain [:go]
                   :guard [:= [:get [:var :state] :n] 1]
                   :updates {}}}
   :hive-test.stateful {:initial {:n 0} :invariants []}
   :recife {:plan {:invariants [] :liveness []}}})

(deftest a-survivor-that-adds-a-move-between-distinct-states-stays-unjustified
  (let [survivors (mutate/unjustified ring-machine)
        {:keys [unjustified equivalent]} (mutate/classify ring-machine survivors)]
    (is (= [[:ring/reset [:= [:get [:var :state] :n] 2]]]
           (mapv (juxt :transition :dropped) survivors)))
    (is (= [:ring/reset] (mapv :transition unjustified)))
    (is (= [] equivalent))))

(deftest a-survivor-that-only-adds-self-loops-is-equivalent
  (let [survivors (mutate/unjustified stutter-machine)]
    (is (= [:stutter/ping] (mapv :transition survivors)))
    (is (= {:unjustified []
            :equivalent [{:transition :stutter/ping
                          :dropped [:= [:get [:var :state] :n] 1]
                          :class :stutter-only}]}
           (mutate/classify stutter-machine survivors)))))

(deftest a-truncated-exploration-classifies-nothing-as-equivalent
  (let [survivors (mutate/unjustified stutter-machine)]
    (is (= {:unjustified (vec survivors) :equivalent []}
           (mutate/classify stutter-machine survivors 1)))))

(def stuck-machine
  "{:n 0} enables nothing: the original reaches one state and no move. Dropping
   `ping`'s guard adds only the self-loop 0 -> 0, so without a refusal the
   mutant would read as stutter-equivalent to a machine that never moves."
  {:id :stuck/machine
   :initial {:n 0}
   :transitions
   {:stuck/ping {:id :stuck/ping
                 :state-domain [{:n 0} {:n 1}]
                 :input-domain [:go]
                 :guard [:= [:get [:var :state] :n] 1]
                 :updates {}}}
   :hive-test.stateful {:initial {:n 0} :invariants []}
   :recife {:plan {:invariants [] :liveness []}}})

(deftest classify-refuses-an-original-that-explores-no-move
  (let [survivors (mutate/guard-mutants stuck-machine)]
    (is (= 1 (count survivors)))
    (testing "no survivor is called equivalent to a machine that never moves"
      (is (= {:unjustified (vec survivors)
              :equivalent []
              :refusal {:reason :hive-domain.mutate/vacuous-original
                        :states 1
                        :moves 0}}
             (mutate/classify stuck-machine survivors)))))
  (testing "with no survivor there is nothing to classify and nothing to refuse"
    (is (= {:unjustified [] :equivalent []} (mutate/classify stuck-machine [])))))
