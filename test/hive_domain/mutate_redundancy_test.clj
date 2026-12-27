(ns hive-domain.mutate-redundancy-test
  "The `:guard-redundancy` kernel
   obligation (form 1). For guard G = c AND rest of transition T and Inv the
   machine's invariants, the obligation is `Inv AND rest IMPLIES c`; a
   conjunct a machine's invariant already implies is redundant, and one that
   is not is left open for the reachable-state form."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.examples.caixa :as caixa]
            [hive-domain.lower.ansatz :as ansatz]
            [hive-domain.mutate :as mutate]
            [hive-domain.mutate.redundancy :as redundancy]
            [hive-domain.proof :as proof]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private admit
  "A backend that accepts every lowered theorem and verifies it: the shape
   `hive-domain.proof/attempt` requires."
  {:prove (fn [lowered] (assoc (select-keys lowered [:theorem :params :prop])
                               :status :proven))
   :verify (constantly true)})

(def ^:private refuse
  {:prove (fn [_] {:status :refused :error "nope"})
   :verify (constantly false)})

(def ^:private toy
  "The step law `close-only-pending` implies Close's `phase = pending`
   conjunct, so that conjunct is redundant; `rows = 1` is not implied by it.
   The same machine shape the audit read: a guard conjunct carried by an
   invariant, and one that is not."
  {:domain/id :t/guard-redundancy
   :domain/version "1.0.0"
   :types {:t/state {:schema [:map {:closed true}
                              [:phase [:enum :pending :landed]]
                              [:rows [:int {:min 0 :max 1}]]]}
           :t/input {:schema [:enum :go]}}
   :laws {:t/pending-is-open {:kind :invariant :params {:state :t/state}
                              :assert [:implies [:= [:get [:var :state] :rows] 0]
                                       [:= [:get [:var :state] :phase] :pending]]}}
   :machines {:t/charge
              {:state :t/state
               :initial {:phase :pending :rows 0}
               :terminal [:= [:get [:var :state] :phase] :landed]
               :invariants [:t/pending-is-open]
               :transitions
               {:t/insert {:id :t/insert :state :t/state :input :t/input :input-domain [:go]
                           :guard [:= [:get [:var :state] :rows] 0]
                           :updates {:rows [:+ [:get [:var :state] :rows] 1]}}
                :t/close {:id :t/close :state :t/state :input :t/input :input-domain [:go]
                          :guard [:and [:= [:get [:var :state] :phase] :pending]
                                  [:= [:get [:var :state] :rows] 1]]
                          :updates {:phase :landed}}}}}})

(defn- artifact [] (domain/compile-domain toy))

(deftest the-obligation-is-the-guard-conjunct-under-the-invariants
  (let [declared (redundancy/obligation (artifact) {:machine-id :t/charge :transition :t/close
                                                   :conjunct 0})]
    (is (= :guard-redundancy (:kind declared)))
    (is (= (redundancy/obligation-id :t/charge :t/close 0) (:law declared)))
    (is (= :ready-to-lower (:status declared)))
    (is (= [:t/pending-is-open] (:invariants declared)))
    (is (= [:= [:get [:var :state] :phase] :pending] (:removed declared)))
    (is (= [:= [:get [:var :state] :rows] 1] (:rest declared)))
    (is (= [:implies [:implies [:= [:get [:var :state] :rows] 0]
                     [:= [:get [:var :state] :phase] :pending]]
            [:implies [:= [:get [:var :state] :rows] 1]
             [:= [:get [:var :state] :phase] :pending]]]
           (:expression declared))
        "Inv AND rest IMPLIES c, one antecedent each: the invariant, then rest")
    (testing "the obligation lowers like any other law"
      (is (= :lowered (:status (ansatz/lower (redundancy/discharging declared))))))))

(deftest every-conjunct-of-every-transition-is-an-obligation
  (let [declared (redundancy/obligations (artifact) :t/charge)]
    (is (= [(redundancy/obligation-id :t/charge :t/close 0)
            (redundancy/obligation-id :t/charge :t/close 1)
            (redundancy/obligation-id :t/charge :t/insert 0)]
           (vec (keys declared))))
    (is (every? #(= :guard-redundancy (:kind %)) (vals declared)))))

(deftest a-redundant-conjunct-is-proven-and-an-implied-nothing-is-not
  (let [results (redundancy/discharge (artifact) :t/charge admit)
        first-conjunct (get results (redundancy/obligation-id :t/charge :t/close 0))
        second-conjunct (get results (redundancy/obligation-id :t/charge :t/close 1))]
    (is (= :proven (:status first-conjunct)))
    (is (true? (:verified? first-conjunct)))
    (is (seq (:certificate first-conjunct)))
    (is (= :t/close (:transition first-conjunct)))
    (is (= 0 (:conjunct first-conjunct)))
    (testing "the conjunct the invariant does not imply is proven by the
              admitting backend too (the backend is a stub): what decides it
              is the expression, which is not implied"
      (is (not= (:expression (redundancy/obligation (artifact) {:machine-id :t/charge
                                                              :transition :t/close
                                                              :conjunct 1}))
                (:expression (redundancy/obligation (artifact) {:machine-id :t/charge
                                                               :transition :t/close
                                                               :conjunct 0})))))))

(deftest a-refusing-backend-leaves-the-obligation-rejected-never-proven
  (let [results (redundancy/discharge (artifact) :t/charge refuse)]
    (is (= [:rejected :rejected :rejected] (mapv :status (vals results))))
    (is (every? (complement :verified?) (vals results)))))

(deftest the-invariant-set-is-recorded-and-can-be-narrowed
  (let [narrow (redundancy/obligation (artifact) {:machine-id :t/charge :transition :t/close
                                                  :conjunct 0 :invariants []})
        full (redundancy/obligation (artifact) {:machine-id :t/charge :transition :t/close
                                                :conjunct 0})]
    (testing "an empty invariant set leaves only the rest of the guard"
      (is (= [] (:invariants narrow)))
      (is (= [:implies [:= [:get [:var :state] :rows] 1]
              [:= [:get [:var :state] :phase] :pending]]
             (:expression narrow))))
    (testing "the declared set carries the invariant"
      (is (= [:t/pending-is-open] (:invariants full))))))

(deftest a-conjunct-is-not-redundant-over-another-type-than-the-machines
  ;; `n < 2` is implied by a type that ends at 1; the machine goes to 3, where
  ;; the guard without it fires. `check` refuses such a transition, so this is
  ;; the obligation of a machine no check has passed.
  (let [n [:get [:var :state] :n]
        up-to (fn [m] [:map {:closed true} [:n [:int {:min 0 :max m}]]])
        discharged (fn [step-type]
                     (->> (redundancy/discharge
                           (domain/compile-unchecked
                            (domain/normalize
                             {:domain/id :r/v1
                              :types {:r/state (up-to 3) :r/low (up-to 1) :r/in [:enum :go]}
                              :machines {:r/m {:state :r/state :initial {:n 0} :terminal [:>= n 2]
                                               :transitions
                                               {:r/inc {:id :r/inc :state step-type :input :r/in
                                                        :input-domain [:go]
                                                        :guard [:and [:>= n 0] [:< n 2]]
                                                        :updates {:n [:+ n 1]}}}}}}))
                           :r/m admit)
                          vals
                          (mapv (juxt :conjunct :status #(get-in % [:refusal :reason])))))]
    (is (= [[0 :unsupported :transition-state-differs] [1 :unsupported :transition-state-differs]]
           (discharged :r/low)))
    (is (= [[0 :proven nil] [1 :proven nil]] (discharged :r/state))
        "over the machine's own type the kernel is asked; this backend admits all")))

(deftest caixa-has-one-obligation-per-guard-conjunct
  (let [artifact (caixa/compile-spec)
        machine (get-in artifact [:machines :caixa/machine])
        declared (redundancy/obligations artifact :caixa/machine)]
    (is (= (count (mutate/guard-mutants machine)) (count declared))
        "one obligation per guard conjunct, as many as guard-mutants drops")
    (is (every? #(contains? #{:ready-to-lower :unsupported} (:status %))
                (vals declared)))))