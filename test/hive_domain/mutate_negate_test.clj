(ns hive-domain.mutate-negate-test
  "The conjunct split is
   public and pinned, every guard also gets a NEGATE mutant (the transition
   disabled), and a guard that is the constant true, whose drop is vacuous,
   is classed `:equivalent` `:constant-true-guard` while its negate mutant
   carries the judgement."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.evidence :as evidence]
            [hive-domain.examples.caixa :as caixa]
            [hive-domain.examples.outbound :as outbound]
            [hive-domain.mutate :as mutate]
            [hive-domain.mutate.negate :as negate]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private a [:= [:get [:var :state] :a] 0])
(def ^:private b [:< [:get [:var :state] :b] 2])
(def ^:private c [:or [:= [:var :input] :x] [:= [:var :input] :y]])

(deftest conjuncts-splits-only-the-top-level-and
  (is (= [a b c] (mutate/conjuncts [:and a b c])))
  (is (= [a] (mutate/conjuncts a)))
  (is (= [true] (mutate/conjuncts true)))
  (testing "a nested :and stays one conjunct"
    (is (= [a [:and b c]] (mutate/conjuncts [:and a [:and b c]]))))
  (testing "an :or is one conjunct"
    (is (= [c] (mutate/conjuncts c)))))

(deftest without-conjunct-rebuilds-the-smallest-guard
  (is (= true (mutate/without-conjunct [a] 0)))
  (is (= b (mutate/without-conjunct [a b] 0)))
  (is (= a (mutate/without-conjunct [a b] 1)))
  (is (= [:and a c] (mutate/without-conjunct [a b c] 1)))
  (testing "guard-mutants is exactly the split and the rebuild"
    (let [machine {:id :t/m :initial {:a 0 :b 0}
                   :transitions {:t/go {:id :t/go :state-domain [{:a 0 :b 0}]
                                        :input-domain [:x] :guard [:and a b c] :updates {}}}}]
      (is (= [[:and b c] [:and a c] [:and a b]]
             (mapv #(get-in % [:machine :transitions :t/go :guard])
                   (mutate/guard-mutants machine)))))))

(def ^:private toggle-machine
  "Toggle's guard is the constant true: dropping its only conjunct gives the
   same machine back, so only the negate mutant can say whether a law sees
   the transition. Both goals need toggle, so disabling it is killed."
  {:id :phase/two-goals
   :initial {:phase :a}
   :transitions
   {:phase/toggle
    {:id :phase/toggle
     :state-domain [{:phase :a} {:phase :b}]
     :input-domain [:toggle]
     :guard true
     :updates {:phase [:if [:= [:get [:var :state] :phase] :a] :b :a]}}}
   :hive-test.stateful {:initial {:phase :a}
                        :invariants []
                        :liveness [:phase/goal-a :phase/goal-b]}
   :laws {:phase/goal-a {:runtime {:predicate (fn [{:keys [state]}] (= :a (:phase state)))}}
          :phase/goal-b {:runtime {:predicate (fn [{:keys [state]}] (= :b (:phase state)))}}}
   :recife {:plan {:invariants [] :liveness []}}})

(deftest negate-mutants-disable-each-transition-once
  (let [mutants (negate/negate-mutants toggle-machine)]
    (is (= [{:transition :phase/toggle :kind :negate :negated true}]
           (mapv #(dissoc % :machine) mutants)))
    (is (= [:not true] (get-in (first mutants) [:machine :transitions :phase/toggle :guard])))))

(deftest a-constant-true-guard-drop-is-equivalent-by-name-and-its-negation-is-judged
  (let [survivors (mutate/unjustified toggle-machine)]
    (testing "the vacuous drop survives every law"
      (is (= [[:phase/toggle true]] (mapv (juxt :transition :dropped) survivors))))
    (testing "classify names it :constant-true-guard instead of a stutter verdict"
      (is (= {:unjustified []
              :equivalent [{:transition :phase/toggle :dropped true :class :constant-true-guard}]}
             (negate/classify toggle-machine survivors))))
    (testing "the negate mutant is killed: the goals need toggle"
      (is (= {:mutants 1 :unjustified [] :equivalent []}
             (:negated (negate/report toggle-machine)))))))

(deftest caixa-negate-survivors-are-the-self-loop-guards
  (let [machine (get-in (caixa/compile-spec) [:machines :caixa/machine])
        {:keys [negated]} (negate/report machine)]
    (is (= 6 (:mutants negated)))
    (is (= [] (:unjustified negated)))
    (is (= [[:caixa/reject-closed :stutter-only]
            [:caixa/replay-r1 :stutter-only]
            [:caixa/replay-r2 :stutter-only]]
           (mapv (juxt :transition :class) (:equivalent negated))))))

(deftest outbound-epoch-bump-disabled-is-seen-by-no-law
  (let [machine (get-in (outbound/compile-spec) [:machines :outbound/message])
        {:keys [negated]} (negate/report machine)]
    (is (= [:outbound/epoch-bump] (mapv :transition (:unjustified negated))))))

(deftest the-mutant-report-carries-the-negated-half
  (let [machine (get-in (caixa/compile-spec) [:machines :caixa/machine])
        {:keys [unjustified domain-exits negated]} (negate/report machine)
        {:keys [equivalent]} (negate/classify machine unjustified)
        report (evidence/mutant-report machine [] equivalent domain-exits
                                       {:negated negated})]
    (is (m/validate evidence/MutantReport report)
        (pr-str (m/explain evidence/MutantReport report)))
    (is (= 6 (get-in report [:negated :mutants])))
    (is (= 3 (count (get-in report [:negated :equivalent]))))))
