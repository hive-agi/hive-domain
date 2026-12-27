(ns hive-domain.stateful-test
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.test.check.generators :as gen]
            [hive-domain.boundary :as boundary]
            [hive-domain.stateful :as lowering]
            [hive-domain.transition :as transition]
            [hive-test.stateful :as stateful]
            [hive-test.trifecta :refer [deftrifecta]]))


;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def counter-transition
  {:id :counter/increment
   :state-domain [{:n 0} {:n 1} {:n 2}]
   :input-domain [:advance]
   :guard [:< [:get [:var :state] :n] 1]
   :updates {:n [:+ [:get [:var :state] :n] 1]}})

(def counter-machine
  {:id :counter/machine
   :initial {:n 0}
   :terminal [:= [:get [:var :state] :n] 1]
   :transitions {:counter/increment counter-transition}
   :hive-test.stateful {:initial {:n 0}
                        :invariants [:counter/bounded]}
   :recife
   {:plan
    {:invariants [{:id :counter/bounded
                    :predicate (fn [{:keys [state]}] (<= (:n state) 1))}]
     :liveness [{:id :counter/reaches-one
                 :predicate (fn [{:keys [state]}] (= 1 (:n state)))}]}}})

(deftrifecta moves-have-a-stable-transition-then-input-order
  transition/moves
  {:gen (gen/return counter-machine)
   :pred #(= [{:transition :counter/increment :input :advance}]
             %)
   :num-tests 1})

(deftrifecta stateful-lowering-returns-the-machine-contract
  lowering/machine
  {:gen (gen/return counter-machine)
   :pred (fn [machine]
           (and (ifn? (:init machine))
                (= #{:counter/increment} (set (keys (:commands machine))))
                (every? ifn? (vals (:invariants machine)))
                (every? ifn? (vals (:goals machine)))))
   :num-tests 1})

(deftest lowers-a-compiled-machine-for-exhaustive-checking
  (let [machine (lowering/machine counter-machine)
        result (stateful/check machine)]
    (is (= {:n 0} ((:init machine))))
    (is (= [:advance] ((get-in machine [:commands :counter/increment :args]) {:n 0})))
    (is ((get-in machine [:commands :counter/increment :pre]) {:n 0} :advance))
    (is (= {:n 1} ((get-in machine [:commands :counter/increment :next])
                   {:n 0} :advance)))
    (is (= #{:counter/bounded lowering/no-undeclared-dead-end lowering/no-domain-exit}
           (set (keys (:invariants machine)))))
    (is (= #{:counter/reaches-one} (set (keys (:goals machine)))))
    (is (true? (:ok? result)))
    (is (= 2 (:states result)))
    (is (empty? (:invariant-violations result)))))

(deftest temporal-laws-do-not-become-stateful-goals
  (let [temporal [{:id :counter/responds :kind :leads-to}
                  {:id :counter/recurs :kind :always-eventually
                   :predicate (fn [{:keys [state]}] (zero? (:n state)))}]
        from-plan (update-in counter-machine [:recife :plan :liveness] into temporal)
        from-laws (-> counter-machine
                      (assoc-in [:hive-test.stateful :liveness]
                                [:counter/reaches-one :counter/responds :counter/recurs])
                      (assoc :laws (into {} (map (juxt :id identity)) temporal)))]
    (doseq [machine [from-plan from-laws]]
      (let [{:keys [goals]} (lowering/machine machine)]
        (is (= #{:counter/reaches-one} (set (keys goals))))
        (is ((:counter/reaches-one goals) {:n 1}))))))

(deftest boundary-seeds-replay-each-pair-from-its-own-state
  (let [transition (get-in counter-machine [:transitions :counter/increment])
        seeds (boundary/boundary-seeds counter-machine)
        lowered (lowering/machine counter-machine seeds)]
    (is (seq seeds))
    (is (seq (:boundary-seeds lowered)))
    (doseq [[state input] (get-in seeds [:counter/increment])]
      (is (contains? (set (:boundary-seeds lowered)) [state input]))
      (is (= (transition/enabled? transition state input)
             ((get-in lowered [:commands :counter/increment :pre]) state [state input])))
      ;; a step out of the domain answers nil, which the lowering reports as an
      ;; exit record: compared as the nil it carries
      (is (= (transition/step transition state input)
             (let [reached ((get-in lowered [:commands :counter/increment :next]) state [state input])]
               (if (lowering/exit? reached) (:next (lowering/exit-data reached)) reached)))))
    (testing "a pair outside the seeds is refused"
      (is (false? ((get-in lowered [:commands :counter/increment :pre]) {:n 2} [{:n 2} :advance]))))
    (testing "existing keys survive the seeding"
      (is (= #{:counter/bounded lowering/no-undeclared-dead-end lowering/no-domain-exit}
             (set (keys (:invariants lowered)))))
      (is (= #{:counter/reaches-one} (set (keys (:goals lowered))))))))

(deftest a-broken-transition-guard-has-a-counterexample-path
  (let [broken (assoc-in counter-machine [:transitions :counter/increment :guard]
                         [:<= [:get [:var :state] :n] 1])
        result (stateful/check (lowering/machine broken))
        violation (first (:invariant-violations result))]
    (is (false? (:ok? result)))
    (is (= :counter/bounded (:invariant violation)))
    (is (= [[ :counter/increment :advance]
            [:counter/increment :advance]]
           (:path violation)))
    (is (= {:n 2} (:state violation)))))

(def bounded-machine
  "A counter fenced above at 2, over the domain 0..4: its guard has a boundary."
  {:id :bounded/machine
   :initial {:n 0}
   :transitions
   {:bounded/inc {:guard [:< [:get [:var :state] :n] 2]
                  :state-domain (mapv (fn [n] {:n n}) (range 5))
                  :input-domain [:advance]
                  :updates {:n [:+ [:get [:var :state] :n] 1]}}}
   :recife {:plan {:invariants [{:id :bounded/under-five
                                 :predicate (fn [{:keys [state]}] (< (:n state) 5))}]}}})

(deftest without-boundary-seeds-the-lowering-is-exactly-today-s
  (doseq [machine [(lowering/machine bounded-machine)
                   (lowering/machine bounded-machine nil)
                   (lowering/machine bounded-machine nil nil)
                   (lowering/machine bounded-machine nil {})
                   (lowering/machine bounded-machine nil {:boundary-seeds? false})]]
    (let [command (get-in machine [:commands :bounded/inc])]
      (is (nil? (:boundary-seeds machine)))
      (is (nil? (:state-domain machine)))
      (is (= [:advance] ((:args command) {:n 0})))
      (is ((:pre command) {:n 0} :advance))
      (is (= {:n 1} ((:next command) {:n 0} :advance)))
      (is (false? ((:pre command) {:n 3} :advance)))))
  (testing "the default explore reaches exactly what the 1-arity reaches"
    (is (= (select-keys (stateful/check (lowering/machine bounded-machine)) [:ok? :states])
           (select-keys (stateful/check (lowering/machine bounded-machine nil {:boundary-seeds? false}))
                        [:ok? :states])))))

(deftest opt-in-seeds-are-offered-from-the-initial-state-only
  (let [machine (lowering/machine bounded-machine nil {:boundary-seeds? true})
        command (get-in machine [:commands :bounded/inc])
        domain (set (get-in bounded-machine [:transitions :bounded/inc :state-domain]))
        at-initial ((:args command) ((:init machine)))
        pairs (filterv vector? at-initial)]
    (is (seq (:boundary-seeds machine)))
    (is (= (vec (:boundary-seeds machine)) pairs)
        "the derived pairs come first at the initial state")
    (is (= [:advance] (remove vector? at-initial))
        "the initial state still gets its bare inputs after the pairs")
    (is (every? domain (map first pairs)))
    (testing "every other state gets its bare inputs alone"
      (is (= [:advance] ((:args command) {:n 1})))
      (is (= [:advance] ((:args command) {:n 3}))))
    (testing "a pair is replayed from its own state, a bare input from the model"
      (doseq [[state input :as pair] pairs]
        (is (= (transition/enabled? (get-in bounded-machine [:transitions :bounded/inc]) state input)
               ((:pre command) {:n 0} pair))))
      (is ((:pre command) {:n 1} :advance))
      (is (false? ((:pre command) {:n 2} :advance)))
      (is (= {:n 2} ((:next command) {:n 1} :advance))))))

(def exiting-machine
  "A counter whose guard lets it step past the top of its domain 0..2."
  {:id :exiting/machine
   :initial {:n 0}
   :transitions
   {:exiting/inc {:guard [:<= [:get [:var :state] :n] 2]
                  :state-domain (mapv (fn [n] {:n n}) (range 3))
                  :input-domain [:go]
                  :updates {:n [:+ [:get [:var :state] :n] 1]}}}})

(deftest an-opt-in-seeded-step-out-of-the-domain-is-an-exit-record
  (let [machine (lowering/machine exiting-machine nil {:boundary-seeds? true})
        command (get-in machine [:commands :exiting/inc])
        declaration (get-in exiting-machine [:transitions :exiting/inc])
        pairs (filterv vector? ((:args command) ((:init machine))))
        exiting (filterv (fn [[state input]]
                           (and (transition/enabled? declaration state input)
                                (nil? (transition/step declaration state input))))
                         pairs)]
    (is (seq exiting) (pr-str pairs))
    (doseq [[state input :as pair] exiting]
      (let [reached ((:next command) {:n 0} pair)]
        (is (lowering/exit? reached))
        (is (= {:state state :input input :next nil} (lowering/exit-data reached)))))
    (testing "the bare input path keeps the exit record too"
      (is (lowering/exit? ((:next command) {:n 2} :go))))
    (testing "the check reports the exit under no-domain-exit"
      (is (some #(= lowering/no-domain-exit (:invariant %))
                (:invariant-violations (stateful/check machine)))))))

(def phase-machine
  "A counter fenced by phase: the guard holds only in phase :a, so the phase :b
   states are unreachable by walking."
  {:id :phase/machine
   :initial {:n 0 :phase :a}
   :transitions
   {:phase/step {:guard [:and [:= [:get [:var :state] :phase] :a]
                        [:< [:get [:var :state] :n] 2]]
                 :state-domain (vec (for [phase [:a :b] n (range 5)] {:n n :phase phase}))
                 :input-domain [:go]
                 :updates {:n [:+ [:get [:var :state] :n] 1]}}}
   :recife {:plan {:invariants [{:id :phase/stays-a
                                 :predicate (fn [{:keys [state]}] (= :a (:phase state)))}]}}})

(def phase-mutant
  "`phase-machine` with the phase conjunct dropped from the guard."
  (assoc-in phase-machine [:transitions :phase/step :guard]
            [:< [:get [:var :state] :n] 2]))

(deftest opt-in-seeds-reach-the-boundary-state
  ;; Not a soundness claim: the phase :b states are unreachable from the
  ;; initial state, so the violation below is one the machine cannot exhibit
  ;; by walking. It shows only that an opted-in lowering replays a boundary
  ;; pair from its own state and so reaches that state.
  (let [bound {:max-states 12}
        seeded (stateful/check (lowering/machine phase-mutant nil {:boundary-seeds? true}) bound)
        walked (stateful/check (lowering/machine phase-mutant) bound)
        violations (fn [result] (:invariant-violations result))]
    (testing "the default lowering never leaves phase :a"
      (is (every? #(= :a (:phase (:state %))) (violations walked))
          (pr-str (violations walked))))
    (testing "an opted-in seeded phase :b pair reaches a phase :b state"
      (is (some #(and (= :phase/stays-a (:invariant %)) (= :b (:phase (:state %))))
                (violations seeded))
          (pr-str (map (juxt :invariant :state) (violations seeded)))))))
