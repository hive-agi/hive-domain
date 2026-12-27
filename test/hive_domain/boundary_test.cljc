(ns hive-domain.boundary-test
  "Boundary-value cases: derived from a guard, drawn inside the state domain,
   and used to kill the guard mutants of the outbound machine."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.test.check.generators :as gen]
            [hive-domain.boundary :as boundary]
            [hive-domain.examples.outbound :as outbound]
            [hive-domain.mutate :as mutate]
            [hive-domain.stateful :as lowering]
            [hive-domain.transition :as transition]
            [hive-test.trifecta :refer [deftrifecta]]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def n-states (mapv (fn [n] {:n n}) (range 5)))

(defn- unwrapped
  "`reached` as the scanning oracle answers it: an exit record stands for the
   nil successor it carries."
  [reached]
  (if (lowering/exit? reached) (:next (lowering/exit-data reached)) reached))

(defn- ns-of [states] (mapv :n states))

(deftrifecta boundary-cases-are-a-vector-of-domain-states
  (fn [expression]
    (boundary/boundary-cases expression n-states))
  {:gen (gen/elements [[:< [:get [:var :state] :n] 2]
                       [:<= [:get [:var :state] :n] 2]
                       [:= [:get [:var :state] :n] 2]
                       [:not= [:get [:var :state] :n] 2]
                       [:> [:get [:var :state] :n] 2]
                       [:>= [:get [:var :state] :n] 2]
                       [:in [:get [:var :state] :n] #{1 2}]])
   :pred (fn [cases]
           (and (vector? cases)
                (every? (set n-states) cases)))
   :num-tests 1})

(deftest a-strict-comparison-yields-the-boundary-and-both-steps
  (testing "x < 2 inside 0..4 is 1, 2 and 3, the boundary first"
    (is (= [2 1 3] (ns-of (boundary/boundary-cases [:< [:get [:var :state] :n] 2] n-states)))))
  (testing "x > 2 is the same three states"
    (is (= #{1 2 3} (set (ns-of (boundary/boundary-cases [:> [:get [:var :state] :n] 2] n-states)))))))

(deftest an-inclusive-comparison-holds-the-boundary-first
  (testing "x <= 2 still puts 2 first, and its neighbours are the steps"
    (is (= 2 (first (ns-of (boundary/boundary-cases [:<= [:get [:var :state] :n] 2] n-states)))))
    (is (= 2 (first (ns-of (boundary/boundary-cases [:>= [:get [:var :state] :n] 2] n-states)))))))

(deftest an-equality-is-seen-holding-and-failing
  (let [cases (ns-of (boundary/boundary-cases [:= [:get [:var :state] :n] 2] n-states))]
    (is (= 2 (first cases)) "the boundary first")
    (is (some #(not= 2 %) cases) (pr-str cases))
    (is (= 2 (first (ns-of (boundary/boundary-cases [:not= [:get [:var :state] :n] 2] n-states)))))))

(deftest a-membership-is-probed-at-every-member
  (is (= #{1 2} (set (ns-of (boundary/boundary-cases
                             [:in [:get [:var :state] :n] #{1 2}] n-states)))))
  (testing "a member the cell does not hold is not clamped into it"
    (is (= #{4} (set (ns-of (boundary/boundary-cases
                             [:in [:get [:var :state] :n] #{4 9}] n-states)))))))

(deftest out-of-domain-literals-are-clamped-inside-the-domain
  (is (= [4] (ns-of (boundary/boundary-cases [:< [:get [:var :state] :n] 9] n-states))))
  (is (= [0] (ns-of (boundary/boundary-cases [:> [:get [:var :state] :n] -3] n-states)))))

(deftest every-case-lies-inside-the-state-domain
  (doseq [expression [[:< [:get [:var :state] :n] 2]
                      [:and [:= [:get [:var :state] :n] 1] [:< [:get [:var :state] :n] 3]]
                      [:or [:= [:get [:var :state] :n] 1] [:> [:get [:var :state] :n] 3]]]]
    (is (every? (set n-states) (boundary/boundary-cases expression n-states)) (pr-str expression)))
  (is (= [] (boundary/boundary-cases [:< [:get [:var :state] :n] 2] []))))

(deftest a-conjunction-flips-one-atom-while-the-other-holds
  (let [states [{:n 0 :s :q} {:n 1 :s :q} {:n 2 :s :q} {:n 2 :s :x}]
        cases (boundary/boundary-cases
               [:and [:= [:get [:var :state] :s] :q] [:< [:get [:var :state] :n] 2]]
               states)]
    (testing "the second atom is flipped while the first keeps holding"
      (is (some #(= {:n 2 :s :q} %) cases) "n = 2 with s still :q: only the < atom flipped"))
    (testing "the first atom is flipped"
      (is (some #(= :x (:s %)) cases) (pr-str cases)))
    (is (every? (set states) cases))))

(deftest a-disjunction-flips-one-atom-while-the-other-fails
  (let [states [{:n 0 :s :q} {:n 1 :s :q} {:n 2 :s :x} {:n 0 :s :x} {:n 1 :s :x}]
        cases (boundary/boundary-cases
               [:or [:= [:get [:var :state] :s] :q] [:= [:get [:var :state] :n] 1]]
               states)]
    (testing "the first atom is flipped while the second fails"
      (is (some #(and (= :q (:s %)) (not= 1 (:n %))) cases) (pr-str cases)))
    (testing "the second atom is flipped while the first fails"
      (is (some #(and (not= :q (:s %)) (= 1 (:n %))) cases) (pr-str cases)))
    (is (every? (set states) cases))))

(deftest a-bare-input-atom-holds-the-state-still
  (let [states [{:n 0} {:n 1}]
        cases (boundary/boundary-cases
               [:and [:< [:get [:var :state] :n] 1]
                [:= [:get [:var :input] :kind] :a]]
               states)]
    (is (seq cases))
    (is (every? (set states) cases))))

(deftest cases-are-deduplicated-and-deterministic
  (let [expression [:and [:< [:get [:var :state] :n] 3] [:= [:get [:var :state] :n] 1]]
        a (boundary/boundary-cases expression n-states)
        b (boundary/boundary-cases expression n-states)]
    (is (= a b))
    (is (= (count a) (count (distinct a))))))

(deftest machine-boundary-cases-cross-every-guard-with-its-inputs
  (let [machine {:transitions
                 {:m/t {:guard [:= [:get [:var :state] :n] 1]
                        :state-domain n-states
                        :input-domain [{:k :a} {:k :b}]}}
                 :state-domain n-states}
        cases (boundary/machine-boundary-cases machine)]
    (is (every? (comp #{:m/t} :transition) cases))
    (is (= #{{:k :a} {:k :b}} (set (map :input cases))))
    (is (every? (set n-states) (map :state cases)))))

(deftest seed-order-keeps-the-cases-that-move-and-those-that-do-not
  (let [machine {:transitions
                 {:m/t {:guard [:= [:get [:var :state] :n] 1]
                        :state-domain n-states
                        :input-domain [nil]
                        :updates {:n [:+ [:get [:var :state] :n] 1]}}}}
        seeds (boundary/seed-order machine)]
    (is (seq seeds))
    (testing "the enabled pair carries its successor"
      (is (= {:n 2} (:next (first (filter #(= {:n 1} (:state %)) seeds))))))
    (testing "the disabled pair is kept, with no successor"
      (let [disabled (filter #(nil? (:next %)) seeds)]
        (is (seq disabled))
        (is (every? (complement (comp #{1} :n :state)) disabled))))))

(deftest boundary-seeds-groups-pairs-by-transition
  (let [machine {:transitions
                 {:m/t {:guard [:= [:get [:var :state] :n] 1]
                        :state-domain n-states
                        :input-domain [:go]
                        :updates {:n [:+ [:get [:var :state] :n] 1]}}}}
        seeds (boundary/boundary-seeds machine)]
    (is (= #{:m/t} (set (keys seeds))))
    (is (seq (get-in seeds [:m/t])))
    (is (every? (fn [[state input]] (and (some #(= state %) n-states) (= :go input)))
                (get-in seeds [:m/t])))))

(deftest the-stateful-lowering-seeds-commands-and-keeps-its-old-shape
  (let [counter {:id :counter/m
                 :initial {:n 0}
                 :transitions
                 {:counter/inc {:guard [:< [:get [:var :state] :n] 2]
                                :state-domain n-states
                                :input-domain [:advance]
                                :updates {:n [:+ [:get [:var :state] :n] 1]}}}
                 :recife {:plan {:invariants [{:id :counter/b
                                               :predicate (fn [{:keys [state]}] (<= (:n state) 2))}]}}}
        plain (lowering/machine counter)
        plain-off (lowering/machine counter nil {:boundary-seeds? false})
        seeded (lowering/machine counter (boundary/boundary-seeds counter))
        opted-in (lowering/machine counter nil {:boundary-seeds? true})
        command-of (fn [m] (get-in m [:commands :counter/inc]))]
    (testing "plain lowering is unchanged, with or without explicit options"
      (doseq [m [plain plain-off]]
        (is (= [:advance] ((:args (command-of m)) {:n 0})))
        (is (nil? (:boundary-seeds m)))
        (is ((:pre (command-of m)) {:n 0} :advance))
        (is (= {:n 1} ((:next (command-of m)) {:n 0} :advance)))))
    (testing "seeded lowering yields pairs replayed from their own state"
      (is (seq (:boundary-seeds seeded)))
      (doseq [[state input] ((:args (command-of seeded)) nil)]
        (is (= (transition/enabled? (get-in counter [:transitions :counter/inc]) state input)
               ((:pre (command-of seeded)) {:n 0} [state input])))
        ;; a step out of the domain answers nil, lowered to an exit record:
        ;; compared as the nil it carries
        (is (= (transition/step (get-in counter [:transitions :counter/inc]) state input)
               (unwrapped ((:next (command-of seeded)) {:n 0} [state input]))))))
    (testing "an undeclared pair is refused"
      (is (false? ((:pre (command-of seeded)) {:n 0} [{:n 3} :advance]))))
    (testing "opting in derives the same seeds, offered first at the initial state"
      (is (= (:boundary-seeds seeded) (:boundary-seeds opted-in)))
      (is (= (vec (get-in (boundary/boundary-seeds counter) [:counter/inc]))
             (filterv vector? ((:args (command-of opted-in)) {:n 0}))))
      (is (= [:advance] (remove vector? ((:args (command-of opted-in)) {:n 0}))))
      (is (= [:advance] ((:args (command-of opted-in)) {:n 1})))
      (doseq [[state input :as pair] (filter vector? ((:args (command-of opted-in)) {:n 0}))]
        (is (= (transition/enabled? (get-in counter [:transitions :counter/inc]) state input)
               ((:pre (command-of opted-in)) {:n 0} pair)))
        (is (= (transition/step (get-in counter [:transitions :counter/inc]) state input)
               (unwrapped ((:next (command-of opted-in)) {:n 0} pair))))))))

;; The acceptance test. `guard-mutants` removes one top-level conjunct from one
;; guard; the boundary cases alone must expose each removal, either because the
;; transition is now enabled in a state it was not, because it is disabled in one
;; it was, or because the successor differs.

(def ^:private compiled (delay (outbound/compile-spec)))

(defn- observation
  "What the machine says about one `[transition state input]`, as data a
   difference can be taken on."
  [machine transition-id state input]
  (let [declaration (get-in machine [:transitions transition-id])]
    {:enabled? (transition/enabled? declaration state input)
     :next (when (transition/enabled? declaration state input)
             (transition/step declaration state input))}))

(defn- disagreements
  "Every boundary case of `transition-id` where the mutant differs from the
   original: the guard, or the successor."
  [machine mutant transition-id]
  (into []
        (keep (fn [{:keys [state input]}]
                (let [before (observation machine transition-id state input)
                      after (observation mutant transition-id state input)]
                  (when (not= before after)
                    {:transition transition-id :state state :input input
                     :before before :after after}))))
        (boundary/seed-order (assoc machine :transitions
                                    {transition-id (get-in machine [:transitions transition-id])}))))

(def ^:private survivors
  "Mutants the boundary cases alone cannot kill, each because the dropped
   conjunct is already a CONSEQUENCE of the state the remaining conjuncts lay
   down in every state of the finite slice. No boundary value can separate a
   guard from itself there: the equivalence is a property of the domain, not a
   gap in the derivation."
  {:outbound/admit
   {:atoms #{[:= [:get [:var :state] :status] :queued]
             [:= [:get [:var :state] :admitted-at] -1]
             [:= [:get [:var :state] :attempts] 0]}
    :reasons {:status "status is :queued wherever admitted-at is -1 in the slice"
              :admitted-at "no boundary value of live-count also changes admitted-at"
              :attempts "attempts is 0 in every state where admitted-at is -1"}}
   :outbound/cancel
   {:atoms #{[:> [:get [:var :state] :live-count] 0]}
    :reasons {:live-count "every non-terminal state in the slice has live-count >= 1"}}
   :outbound/expire
   {:atoms #{[:> [:get [:var :state] :live-count] 0]}
    :reasons {:live-count "as cancel"}}
   :outbound/provider-accept
   {:atoms #{[:< [:get [:var :state] :non-acceptances] [:get [:var :state] :adapter-calls]]
             [:> [:get [:var :state] :live-count] 0]}
    :reasons {:non-acceptances "the counters only differ where an earlier clause already fails"
              :live-count "live-count is never negative in the slice"}}
   :outbound/retry
   {:atoms #{[:> [:get [:var :state] :attempts] 0]
             [:< [:get [:var :state] :attempts] 3]
             [:= [:get [:var :state] :non-acceptances] [:get [:var :state] :adapter-calls]]}
    :reasons {:attempts "each :attempts clause is implied by the other conjuncts on retryable states"
              :non-acceptances "every retryable state in the slice already has the counters equal"}}})

(deftest every-outbound-guard-mutant-is-killed-or-listed
  (let [model (get-in @compiled [:machines :outbound/message])
        mutants (mutate/guard-mutants model)
        listed? (fn [{:keys [transition dropped]}]
                  (contains? (get-in survivors [transition :atoms] #{}) dropped))
        original (get-in @compiled [:machines :outbound/message])
        killed? (fn [{:keys [transition machine]}] (seq (disagreements original machine transition)))
        {alive false} (group-by killed? mutants)]
    (is (seq mutants))
    (testing "every mutant the finite slice can separate is killed"
      (is (every? killed? (remove listed? mutants)))
      (is (= 14 (count (remove listed? mutants)))
          "fourteen of the twenty-four mutants are killed by the boundary cases alone"))
    (testing "the survivors are only the listed consequences"
      (is (every? listed? alive)
          (pr-str (map (juxt :transition :dropped) (filter (complement listed?) alive)))))
    (testing "every survivor has a stated reason"
      (is (every? (fn [{:keys [transition dropped]}]
                    (some? (get-in survivors [transition :reasons dropped])))
                  alive)))))

(deftest the-boundary-machine-replays-every-declared-pair
  (let [model (get-in @compiled [:machines :outbound/message])
        seeded (boundary/boundary-machine model (lowering/machine model))
        command-id :outbound/cancel
        pairs ((get-in seeded [:commands command-id :args]) nil)
        pre (get-in seeded [:commands command-id :pre])
        next-step (get-in seeded [:commands command-id :next])
        declaration (get-in model [:transitions command-id])]
    (is (seq pairs))
    (testing "every declared pair replays its own guard verdict and successor"
      (doseq [[state input] pairs]
        (is (= (transition/enabled? declaration state input) (pre state [state input])))
        (is (= (transition/step declaration state input)
               (unwrapped (next-step state [state input]))))))
    (testing "the disabled pairs are the ones a mutant must show as enabled"
      (is (seq (remove (fn [[state input]] (transition/enabled? declaration state input)) pairs))))
    (testing "a pair outside the declared ones is refused"
      (is (false? (pre {} [{:live-count 0 :admitted-at 0 :status :queued} {}]))))))

(deftest the-boundary-machine-keeps-invariants-and-domain
  (let [machine (get-in @compiled [:machines :outbound/message])
        plain (lowering/machine machine)
        seeded (boundary/boundary-machine machine plain)]
    (is (= (set (keys (:invariants plain))) (set (keys (:invariants seeded)))))
    (is (= (:state-domain machine) (:state-domain seeded)))
    (is (= ((:init plain)) ((:init seeded))))))
