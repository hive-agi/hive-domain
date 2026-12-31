(ns hive-domain.transition-test
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.expr :as expr]
            [hive-domain.transition :as transition]
            [hive-domain.transition-build :as build]
            [hive-domain.schema :as schema]
            [malli.core :as m]
            [malli.registry :as mr]
            [clojure.edn :as edn]
            [hive-domain.core :as core]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def settlement-domain
  {:domain/id :settlement/v1
   :domain/version "1.0.0"
   :types {:settlement/state {:schema [:map {:closed true}
                                     [:status [:enum :pending :settled]]
                                     [:attempts [:int {:min 0 :max 2}]]]
                              :doc "Bounded settlement state."}
           :settlement/retry-command {:schema [:map {:closed true}
                                              [:kind [:= :retry]]
                                              [:attempt [:int {:min 0 :max 1}]]]
                                       :doc "One bounded retry command."}}
   :operations {}
   :laws {}
   :machines {:settlement/retry-machine
              {:state :settlement/state
               :initial {:status :pending :attempts 0}
               :commands {}
               :invariants []
               :liveness []
               ;; settled is the end; a pending state with no retry left stays
               ;; pending at attempts 2, which the declared terminal leaves out
               :terminal [:= [:get [:var :state] :status] :settled]}}})

(transition/deftransition settlement-retry
  {:id :settlement/retry
   :state :settlement/state
   :input :settlement/retry-command
   :input-domain [{:kind :retry :attempt 0}
                  {:kind :retry :attempt 1}]
   :state-domain [{:status :pending :attempts 0}
                  {:status :pending :attempts 1}
                  {:status :settled :attempts 2}]
   :guard [:and
           [:= [:get [:var :state] :status] :pending]
           [:= [:get [:var :input] :attempt]
            [:get [:var :state] :attempts]]
           [:< [:get [:var :state] :attempts] 2]]
   :updates {:status [:if
                      [:= [:get [:var :input] :attempt] 1]
                      :settled
                      :pending]
             :attempts [:+ [:get [:var :state] :attempts] 1]}})

(deftest finite-input-and-guard-control-enabled
  (let [state {:status :pending :attempts 0}
        malformed {:status :pending :attempts 99}]
    (is (transition/enabled? settlement-retry state {:kind :retry :attempt 0}))
    (is (not (transition/enabled? settlement-retry state {:kind :retry :attempt 1})))
    (is (not (transition/enabled? settlement-retry state {:kind :retry :attempt 2})))
    (is (not (transition/enabled? settlement-retry state {:kind :other :attempt 0})))
    (is (not (transition/enabled? settlement-retry malformed {:kind :retry :attempt 0})))
    (is (not (transition/enabled? settlement-retry
                                  {:status :settled :attempts 2}
                                  {:kind :retry :attempt 1})))))

(deftest updates-are-simultaneous-and-retry-is-bounded
  (let [initial {:status :pending :attempts 0}
        retry-1 {:kind :retry :attempt 0}
        retry-2 {:kind :retry :attempt 1}
        after-first (transition/step settlement-retry initial retry-1)
        after-second (transition/step settlement-retry after-first retry-2)]
    (is (= {:status :pending :attempts 1} after-first))
    (is (= {:status :settled :attempts 2} after-second))
    (is (nil? (transition/step settlement-retry after-first retry-1)))
    (is (nil? (transition/step settlement-retry after-second retry-2)))))

(deftest build-validates-resolved-types-and-keeps-existing-transitions
  (let [domain (assoc-in settlement-domain
                          [:machines :settlement/retry-machine :transitions]
                          {:settlement/existing
                           {:id :settlement/existing :state :settlement/state
                            :input :settlement/retry-command
                            :input-domain [{:kind :retry :attempt 0}]
                            :state-domain [{:status :pending :attempts 0}]
                            :guard true :updates {:status :pending :attempts 0}}})
        registry (mr/composite-registry
                  (m/default-schemas)
                  (mr/mutable-registry
                   (atom {:settlement/state (get-in domain [:types :settlement/state :schema])
                          :settlement/retry-command (get-in domain [:types :settlement/retry-command :schema])})))
        built (build/build :settlement/retry-machine settlement-retry domain)]
    (is (= #{:settlement/existing :settlement/retry}
           (set (keys (:transitions built)))))
    (is (:valid? (build/validate-transition settlement-retry domain :settlement/retry-machine)))
    (is (m/validate :settlement/state {:status :pending :attempts 0} {:registry registry}))
    (is (m/validate :settlement/retry-command {:kind :retry :attempt 0} {:registry registry}))
    (is (thrown? Exception
                 (build/build :settlement/unknown-machine settlement-retry domain)))
    (is (thrown? Exception
                 (build/build :settlement/retry-machine
                              (assoc settlement-retry :input :settlement/missing)
                              domain)))))

(deftest schema-derived-machine-state-domain
  (let [state-schema [:map {:closed true}
                      [:status [:enum :pending :settled]]
                      [:enabled :boolean]
                      [:attempts [:int {:min 0 :max 1}]]]
        domain (-> settlement-domain
                   (assoc-in [:types :settlement/state :schema] state-schema)
                   (assoc-in [:machines :settlement/retry-machine :initial]
                             {:status :pending :enabled false :attempts 0}))
        compiled (core/compile-domain domain)
        state-domain (get-in compiled [:machines :settlement/retry-machine :state-domain])
        transition (-> settlement-retry
                       (dissoc :state-domain)
                       (assoc :updates {:status [:get [:var :state] :status]
                                        :enabled [:get [:var :state] :enabled]
                                        :attempts [:get [:var :state] :attempts]}))
        built (build/build :settlement/retry-machine transition (:domain compiled))]
    (is (= 8 (count state-domain)))
    (is (= 8 (count (get-in built [:transitions :settlement/retry :state-domain]))))
    (is (contains? (set state-domain)
                   {:status :pending :enabled true :attempts 1}))
    (is (= {:status :pending :enabled false :attempts 0}
           (transition/step (get-in built [:transitions :settlement/retry])
                            {:status :pending :enabled false :attempts 0}
                            {:kind :retry :attempt 0})))
    (is (:valid? (build/validate-transition transition (:domain compiled)
                                            :settlement/retry-machine)))))

(deftest schema-derived-machine-state-domain-refuses-unbounded-field
  (let [domain (-> settlement-domain
                   (assoc-in [:types :settlement/state :schema]
                             [:map {:closed true}
                              [:status [:enum :pending :settled]]
                              [:attempts [:int {:min 0 :max 2}]]
                              [:note :string]])
                   (assoc-in [:machines :settlement/retry-machine :initial]
                             {:status :pending :attempts 0 :note "start"}))
        compiled (core/compile-domain domain)
        with-transition (assoc-in domain
                                  [:machines :settlement/retry-machine :transitions]
                                  {:settlement/retry (dissoc settlement-retry :state-domain)})
        error (try (core/compile-domain with-transition) nil
                   (catch Exception exception exception))
        transition (dissoc settlement-retry :state-domain)
        validation (build/validate-transition transition domain
                                              :settlement/retry-machine)]
    (is (not (contains? (get-in compiled [:machines :settlement/retry-machine])
                        :state-domain)))
    (is (= :hive-domain/unsupported-state-domain (:error (ex-data error))))
    (is (= :unbounded-string (:reason (ex-data error))))
    (is (= :note (:field (ex-data error))))
    (is (= :unsupported-state-domain (get-in validation [:errors 0 :kind])))
    (is (= :unbounded-string (get-in validation [:errors 0 :reason])))
    (is (= :note (get-in validation [:errors 0 :field])))))

(deftest explicit-transition-state-domain-is-preserved
  (let [explicit [{:status :pending :attempts 0}
                  {:status :pending :attempts 1}
                  {:status :settled :attempts 2}]
        transition (assoc settlement-retry :state-domain explicit)
        result (build/validate-transition transition settlement-domain
                                          :settlement/retry-machine)
        compiled (core/compile-domain settlement-domain)]
    (is (:valid? result))
    (is (= explicit (get-in result [:transition :state-domain])))
    (is (= explicit
           (get-in (build/build :settlement/retry-machine transition settlement-domain)
                   [:transitions :settlement/retry :state-domain])))
    (is (= 6 (count (get-in compiled [:machines :settlement/retry-machine :state-domain]))))))

(deftest compiled-machine-projections-use-resolved-transition-domains
  (let [machine-id :settlement/retry-machine
        path [:machines machine-id]
        declaration (-> settlement-retry (dissoc :state-domain) (assoc :fairness :weak))
        spec (assoc-in settlement-domain (into path [:transitions :settlement/retry]) declaration)
        unbounded (assoc-in spec [:types :settlement/state :schema 3 1] :int)
        explicit (:state-domain settlement-retry)
        resolved (:state-domain (build/validate! declaration spec machine-id))]
    (testing "derived domains reach the interpreter and Recife plan, not the source declaration"
      (let [{:keys [domain machines]} (core/compile-domain spec {:facets [:recife]})
            machine (get machines machine-id)
            step (get-in machine [:transitions :settlement/retry])]
        (is (= resolved (:state-domain machine) (:state-domain step)))
        (is (= (:transitions machine) (get-in machine [:recife :plan :transitions])))
        (is (= :weak (:fairness step)))
        (is (= declaration (get-in domain (into path [:transitions :settlement/retry]))))
        (is (= {:status :pending :attempts 1}
               (transition/step step {:status :pending :attempts 0} {:kind :retry :attempt 0})))))
    (testing "a retained transition is resolved when an artifact is read"
      (let [artifact (build/artifact machine-id (assoc settlement-retry :id :settlement/other) spec)
            machine (:model/machine (build/read-artifact artifact spec))]
        (is (= resolved (get-in machine [:transitions :settlement/retry :state-domain])))))
    (testing "an explicit machine domain supplies the default on an unbounded schema"
      (let [domain (assoc-in unbounded (conj path :state-domain) explicit)
            machine (get-in (core/compile-domain domain {:facets []}) path)]
        (is (= explicit (:state-domain machine)
               (get-in machine [:transitions :settlement/retry :state-domain])
               (:state-domain (build/validate! declaration domain machine-id))))))
    (testing "explicit finite transitions still compile when the full schema cannot be enumerated"
      (let [domain (assoc-in unbounded (into path [:transitions :settlement/retry :state-domain]) explicit)
            machine (get-in (core/compile-domain domain {:facets []}) path)]
        (is (= explicit (:state-domain machine)
               (get-in machine [:transitions :settlement/retry :state-domain])))))))

(deftest artifact-is-versioned-deterministic-edn-with-provenance
  (let [domain (-> settlement-domain
                   (assoc-in [:laws :settlement/safe]
                             {:kind :invariant :params {:state :settlement/state}
                              :assert true :targets #{:recife}})
                   (assoc-in [:machines :settlement/retry-machine :invariants]
                             [:settlement/safe])
                   (assoc-in [:machines :settlement/retry-machine :transitions]
                             {:settlement/existing
                              {:id :settlement/existing :state :settlement/state
                               :input :settlement/retry-command
                               :input-domain [{:kind :retry :attempt 0}]
                               :state-domain [{:status :pending :attempts 0}]
                               :guard true :updates {:status :pending :attempts 0}}}))
        first-output (build/artifact :settlement/retry-machine settlement-retry domain)
        second-output (build/artifact :settlement/retry-machine settlement-retry domain)
        parsed (build/read-artifact first-output domain)
        artifact-data (edn/read-string first-output)]
    (is (= first-output second-output))
    (is (= "hive-domain.transition/v1" (:model/version parsed)))
    (is (= :settlement/retry-machine
           (get-in parsed [:model/provenance :machine/id])))
    (is (= #{:settlement/existing :settlement/retry}
           (set (keys (get-in parsed [:model/machine :transitions])))))
    (is (thrown? Exception
                 (build/read-artifact
                  (pr-str (assoc-in parsed [:model/provenance :domain/id] :foreign/v1))
                  domain)))
    (testing "the selected domain pins machine fields, declared laws and existing transitions"
      (doseq [tampered [(assoc-in artifact-data [:model/machine :initial]
                                 {:status :pending :attempts 1})
                        (assoc-in artifact-data [:model/machine :invariants] [])
                        (assoc-in artifact-data [:model/machine :commands :retry]
                                  {:input :settlement/retry-command
                                   :operation :settlement/unrelated})
                        (update-in artifact-data [:model/machine :transitions]
                                   dissoc :settlement/existing)]]
        (is (thrown? Exception (build/read-artifact (pr-str tampered) domain))
            (str "accepted tampered artifact: " (pr-str tampered)))))
    (testing "law identities must resolve in the selected domain"
      (let [tampered (assoc-in artifact-data [:model/machine :liveness]
                               [:settlement/unknown-law])]
        (is (thrown? Exception (build/read-artifact (pr-str tampered) domain)))))))

(deftest fairness-is-closed-and-survives-transition-building
  (let [machine-id :settlement/retry-machine
        path [:machines machine-id :transitions :settlement/retry]]
    (doseq [fairness [:weak :strong]]
      (let [step (assoc settlement-retry :fairness fairness)
            built (build/build machine-id step settlement-domain)]
        (is (schema/transition-valid? step))
        (is (= fairness (get-in built [:transitions :settlement/retry :fairness])))
        (is (schema/valid? (assoc-in settlement-domain path step)))))
    (doseq [fairness [:sometimes nil false]]
      (let [step (assoc settlement-retry :fairness fairness)]
        (is (not (schema/transition-valid? step)))
        (is (not (schema/valid? (assoc-in settlement-domain path step))))))))

(def ^:private unbound
  "The name no environment declares: the fault of reading it."
  :missing)

(deftest a-guard-reading-an-unbound-path-leaves-the-transition-disabled
  (let [disabled {:guard [:> [:var unbound] 0]
                  :state-domain [{}]
                  :input-domain [nil]}]
    (is (false? (transition/enabled? disabled nil {} nil))
        "a typo'd guard variable keeps the transition disabled, as base read nil")
    (is (nil? (transition/step disabled nil {} nil)))
    (testing "and a decided guard beside the fault refuses with it"
      (is (false? (transition/enabled? (assoc disabled :guard [:and false [:> [:var unbound] 0]])
                                       nil {} nil)))
      (is (false? (transition/enabled? (assoc disabled :guard [:and [:> [:var unbound] 0] true])
                                       nil {} nil))))))

(deftest the-guard-position-is-the-expr-rule-through-its-var
  (is (identical? #'expr/holds? transition/holds?)
      "the guard position is the expr rule itself, not a copy of it"))

(deftest an-update-reading-an-unbound-path-carries-the-fault-map
  (let [transition {:guard true
                    :updates {:x [:> [:var unbound] 0]}
                    :state-domain [{}]
                    :input-domain [nil]}
        next (transition/step transition nil {} nil)]
    (is (= {:hive-domain/fault :unbound-variable :variable unbound} (:x next))
        "the value position keeps the fault, never flattens it")
    (testing "every other value position is untouched beside it"
      (is (= {:x {:hive-domain/fault :unbound-variable :variable unbound} :y 1}
             (transition/step (assoc transition :updates {:x [:> [:var unbound] 0] :y 1})
                              nil {} nil))))
    (testing "a fault in the guard of an otherwise enabling transition disables it"
      (is (nil? (transition/step (assoc transition :guard [:and true [:> [:var unbound] 0]])
                                 nil {} nil))))))

(def fault-domain
  "A closed one-field machine whose only transition's update reads no declared
   path: every enabled step carries a fault."
  {:domain/id :faulty/v1
   :domain/version "1.0.0"
   :types {:faulty/state {:schema [:map {:closed true} [:x [:int {:min 0 :max 2}]]]}
           :faulty/input {:schema [:map {:closed true} [:kind [:= :go]]]}}
   :operations {}
   :laws {}
   :machines {:faulty/machine {:state :faulty/state
                               :initial {:x 0}
                               :commands {}
                               :invariants []
                               :liveness []}}})

(def faulting-transition
  {:id :faulty/step
   :state :faulty/state
   :input :faulty/input
   :input-domain [{:kind :go}]
   :state-domain [{:x 0} {:x 1}]
   :guard true
   :updates {:x [:> [:var unbound] 0]}})

(deftest a-faulting-step-is-a-domain-exit
  (let [fault {:hive-domain/fault :unbound-variable :variable unbound}
        result (build/validate-transition faulting-transition fault-domain :faulty/machine)]
    (is (= {:x fault} (transition/step faulting-transition nil {:x 0} {:kind :go}))
        "the fault stands in the value position, outside the finite domain")
    (is (= [{:state {:x 0} :input {:kind :go} :next {:x fault}}
            {:state {:x 1} :input {:kind :go} :next {:x fault}}]
           (transition/domain-exits faulting-transition))
        "`domain-exits` counts every step carrying a fault as a domain exit")
    (is (= {:valid? false
            :errors [{:kind :enabled-transition-leaves-finite-state-domain}]}
           (select-keys result [:valid? :errors]))
        "the build refuses the faulting update as a finite-domain exit")))

(deftest a-malformed-guard-throws-when-domain-exits-is-called
  (doseq [states [[{:x 0}] []]]
    (is (thrown-with-msg? Exception #"invalid domain expression"
                          (transition/domain-exits
                           (assoc faulting-transition :guard [:nope] :state-domain states)))
        (str "over " (count states) " states"))))

(deftest build-rejects-enabled-transition-with-out-of-domain-result
  (let [unsafe (assoc-in settlement-retry [:updates :attempts] [:literal 9])
        result (build/validate-transition unsafe settlement-domain :settlement/retry-machine)]
    (is (false? (:valid? result)))
    (is (some #(= :enabled-transition-leaves-finite-state-domain (:kind %))
              (:errors result))))
  (let [malformed-input (assoc settlement-retry :input-domain 3)
        malformed-state (assoc settlement-retry :state-domain 3)
        malformed-updates (assoc settlement-retry :updates 3)]
    (is (false? (:valid? (build/validate-transition malformed-input settlement-domain :settlement/retry-machine))))
    (is (false? (:valid? (build/validate-transition malformed-state settlement-domain :settlement/retry-machine))))
    (is (false? (:valid? (build/validate-transition malformed-updates settlement-domain :settlement/retry-machine))))))
