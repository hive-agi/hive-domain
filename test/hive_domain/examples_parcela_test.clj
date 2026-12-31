(ns hive-domain.examples-parcela-test
  "The parcela example without the kernel: every obligation lowers, the
   evaluator agrees with the proofs on every reachable state, the defect is
   reachable, and the record `defmachine` emits steps exactly like
   `transition/step`. The kernel verdicts are in `examples-parcela-live-test`."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.examples.parcela :as parcela]
            [hive-domain.expr :as expr]
            [hive-domain.lower.ansatz :as lower]
            [hive-domain.machine :as machine]
            [hive-domain.proof :as proof]
            [hive-domain.refused-machine :as refused]
            [hive-domain.transition :as transition])
  (:import [java.io StringWriter]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private machine-id :parcela/machine)

(defn- id [label] (keyword "parcela" label))

(defn- initial-of [artifact]
  (get-in artifact [:domain :machines machine-id :initial]))

(defn- reachable
  "Every state reachable from the initial state of `artifact`'s machine,
   stepping with `transition/step`, and the steps taken as
   `[state transition-id input next]`."
  [artifact]
  (let [initial (initial-of artifact)
        {:keys [transitions]} (get-in artifact [:machines machine-id])]
    (loop [seen #{initial} frontier [initial] steps []]
      (if (empty? frontier)
        {:states seen :steps steps}
        (let [moves (for [state frontier
                          [transition-id declaration] transitions
                          input (:input-domain declaration)
                          :let [next-state (transition/step declaration state input)]
                          :when next-state]
                      [state transition-id input next-state])
              fresh (distinct (remove seen (map peek moves)))]
          (recur (into seen fresh) (vec fresh) (into steps moves)))))))

(defn- holds? [spec law state]
  (boolean (expr/evaluate (get-in spec [:laws law :assert]) {:state state})))

(defn- received-is-final? [[state _ _ next-state]]
  (or (not= :received (:status state))
      (and (= :received (:status next-state))
           (>= (:amount-paid next-state) (:amount-paid state)))))

(deftest every-obligation-of-the-example-lowers-to-the-kernel-fragment
  (doseq [[spec compile] [[(parcela/spec) domain/compile-domain]
                          [(parcela/defective-spec) refused/exits-only]
                          [(parcela/stale-row-spec) refused/step-breaks-only]]
          :let [artifact (compile spec)]]
    (testing "the inductive obligations: 9 invariants x (init + 13 steps)"
      (let [declared (proof/machine-obligations artifact)]
        (is (= 126 (count declared)))
        (is (every? #{:lowered} (map (comp :status lower/lower) (vals declared))))))
    (testing "the plain laws: 9 invariants and 16 step laws; liveness is not one"
      (let [declared (proof/obligations artifact)]
        (is (= 25 (count declared)))
        (is (not (contains? declared (id "eventually-published"))))
        (is (every? #{:lowered} (map (comp :status lower/lower) (vals declared))))))))

(deftest the-declared-state-domain-is-the-set-the-invariants-allow
  (let [spec (parcela/spec)
        domain (get-in spec [:machines machine-id :state-domain])]
    (is (= 15 (count domain)))
    (is (= (set domain)
           (set (parcela/invariant-states (domain/normalize spec) machine-id))))))

(deftest the-correct-machine-keeps-every-law-on-every-reachable-state
  (let [spec (parcela/spec)
        {:keys [states steps]} (reachable (domain/compile-domain spec))]
    (is (= 15 (count states)) "every state the invariants allow is reachable")
    (doseq [law (map id parcela/invariant-labels)
            state states]
      (is (holds? spec law state) (pr-str [law state])))
    (testing "a received parcela stays received and never loses payment"
      (is (every? received-is-final? steps)))
    (testing "a late provider payment changes nothing"
      (is (every? (fn [[state transition-id _ next-state]]
                    (or (not= (id "late-settlement") transition-id)
                        (= state next-state)))
                  steps)))))

(deftest the-defective-edit-reverts-a-settlement
  (let [spec (parcela/defective-spec)
        artifact (refused/exits-only spec)
        transitions (get-in artifact [:machines machine-id :transitions])
        step (fn [state label input]
               (transition/step (get transitions (id label)) state input))
        received (step (initial-of artifact) "receive" {})
        edited (step received "edit-details" {:amount 2})]
    (testing "the reachable counterexample: receive, then edit-details"
      (is (= {:status :received :amount 2 :amount-paid 2 :received-count 1 :ledger-entries 0}
             received))
      (is (= {:status :pending :amount 2 :amount-paid 0 :received-count 1 :ledger-entries 0}
             edited))
      (is (not (holds? spec (id "counted-is-received") edited))))
    (testing "the evaluator finds the broken step only at edit-details"
      (is (= #{(id "edit-details")}
             (set (map second (remove received-is-final?
                                      (:steps (reachable artifact))))))))
    (testing "the widest stale row keeps every invariant and still breaks the step"
      (let [spec (parcela/stale-row-spec)
            {:keys [states steps]} (reachable (refused/step-breaks-only spec))]
        (is (every? (fn [state] (every? #(holds? spec (id %) state) parcela/invariant-labels))
                    states))
        (is (= #{(id "edit-details")}
               (set (map second (remove received-is-final? steps)))))))))

(deftest the-emitted-record-steps-like-the-model
  (let [declaration {:domain (parcela/spec) :machine machine-id}
        stderr (StringWriter.)]
    (binding [*ns* (the-ns 'hive-domain.examples-parcela-test)
              *err* stderr]
      (eval (list 'hive-domain.machine/defmachine 'ParcelaUnit declaration)))
    (is (re-find #"WARNING:.*missing.*ParcelaUnit" (str stderr)))
    (let [resolve* #(ns-resolve 'hive-domain.examples-parcela-test %)
          construct (resolve* '->ParcelaUnit)
          artifact (domain/compile-domain (machine/declaration-spec declaration))
          initial (initial-of artifact)
          {:keys [transitions state-domain]} (get-in artifact [:machines machine-id])
          stamp (machine/layer-stamp construct)]
      (is (= initial (:state ((resolve* 'initial-ParcelaUnit)))))
      (testing "without evidence nothing is claimed"
        (is (= :missing (:hive.proof/currency stamp)))
        (is (every? #{:unproven} (map :status (vals (:invariants stamp)))))
        (is (= :unproven (get-in stamp [:liveness (id "eventually-published") :status]))))
      (doseq [[transition-id declaration] transitions
              state (conj state-domain
                          {:status :pending :amount 3 :amount-paid 3
                           :received-count 0 :ledger-entries 0})
              input (conj (:input-domain declaration) {:paid 9})
              :let [method (resolve* (symbol (name transition-id)))]]
        (is (= (transition/step declaration state input)
               (method (construct state) input))
            (pr-str [transition-id state input]))))))
