(ns hive-domain.mutate-domain-test
  "Each mutant is judged over its own
   reachable domain, not over the original's declared slice, and a machine
   stamp carries the mutant mark beside its proven laws."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.examples.caixa :as caixa]
            [hive-domain.machine :as machine]
            [hive-domain.mutate :as mutate]
            [hive-domain.mutate.domain :as mdomain]
            [hive-domain.proof :as proof]
            [hive-domain.prove :as prove]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private slice-spec
  "A counter whose declared domain is the slice `0..1` of a type that admits
   `0..2`. Dropping `inc`'s guard lets `1 -> 2`: outside the declared slice,
   inside the type. Read against the slice the mutant is refuted by the domain
   exit; read against the states it reaches itself it is a survivor."
  {:domain/id :t/v1
   :domain/version "1.0.0"
   :types {:t/state {:schema [:map {:closed true} [:n [:int {:min 0 :max 2}]]]}
           :t/input {:schema [:enum :go]}}
   :laws {:t/bounded {:kind :invariant :params {:state :t/state}
                      :assert [:<= [:get [:var :state] :n] 2]}}
   :machines {:t/counter
              {:state :t/state
               :initial {:n 0}
               :state-domain [{:n 0} {:n 1}]
               :terminal [:>= [:get [:var :state] :n] 1]
               :invariants [:t/bounded]
               :transitions
               {:t/inc {:id :t/inc :state :t/state :input :t/input
                        :input-domain [:go]
                        :guard [:< [:get [:var :state] :n] 1]
                        :updates {:n [:min [:+ [:get [:var :state] :n] 1] 2]}}}}}})

(defn- compiled [spec] (get-in (domain/compile-domain spec) [:machines :t/counter]))

(deftest a-mutant-is-judged-over-its-own-reachable-domain
  (let [artifact (domain/compile-domain slice-spec)
        machine (get-in artifact [:machines :t/counter])
        survivor (first (mutate/guard-mutants machine))]
    (testing "against the declared slice the drop is refuted by a domain exit"
      (is (true? (:refuted? (mutate/check-mutant machine (:machine survivor)))))
      (is (seq (:left-domain (mutate/check-mutant machine (:machine survivor))))))
    (testing "over its own reachable domain the mutant reaches {:n 2} and survives"
      (let [own (mdomain/own-domain (:domain artifact) (:machine survivor))]
        (is (= :own (:status own)))
        (is (= 3 (:states own)))
        (is (= #{{:n 0} {:n 1} {:n 2}} (set (:state-domain (:machine own)))))
        (let [result (mutate/check-mutant machine (:machine own))]
          (is (false? (:refuted? result)))
          (is (empty? (:left-domain result)))))
      (is (= [{:transition :t/inc :dropped [:< [:get [:var :state] :n] 1]}]
             (mapv #(select-keys % [:transition :dropped])
                   (:unjustified (mdomain/judge (:domain artifact) machine)))))
      (is (= 1 (:widened (mdomain/judge (:domain artifact) machine)))))))

(deftest a-truncated-own-exploration-is-unproven-never-a-pass
  (let [artifact (domain/compile-domain slice-spec)
        machine (get-in artifact [:machines :t/counter])
        survivor (first (mutate/guard-mutants machine))
        own (mdomain/own-domain (:domain artifact) (:machine survivor) 1)]
    (is (= :refused (:status own)))
    (is (= :hive-domain.mutate.domain/exploration-incomplete (:reason own)))))

(deftest a-machine-with-no-finite-type-domain-keeps-its-declared-domain
  (let [artifact (domain/compile-domain slice-spec)
        machine (get-in artifact [:machines :t/counter])
        survivor (first (mutate/guard-mutants machine))
        own (mdomain/own-domain {} (:machine survivor))]
    (is (= :declared (:status own)))
    (is (= (:machine survivor) (:machine own)))))

(deftest caixa-survivors-stay-survivors-over-their-own-domains
  (let [artifact (caixa/compile-spec)
        machine (get-in artifact [:machines :caixa/machine])
        judged (mdomain/judge (:domain artifact) machine)]
    (is (= 8 (:widened judged)))
    (is (empty? (:unproven judged)))
    (is (= [[:caixa/close [:= [:get [:var :state] :status] :open] {:status :own :states 18}]
            [:caixa/reject-closed [:= [:get [:var :state] :status] :closed] {:status :own :states 18}]
            [:caixa/replay-r1 [:>= [:get [:var :state] :applied-1] 1] {:status :own :states 18}]
            [:caixa/replay-r2 [:>= [:get [:var :state] :applied-2] 1] {:status :own :states 18}]]
           (mapv (juxt :transition :dropped :own-domain) (:unjustified judged))))))

(deftest the-stamp-carries-the-mutant-mark-beside-the-proven-laws
  (let [declaration {:domain (caixa/spec) :machine :caixa/machine}
        artifact (domain/compile-domain (machine/declaration-spec declaration))
        admit {:prove (fn [lowered] (assoc (select-keys lowered [:theorem :params :prop])
                                           :status :proven))
               :verify (constantly true)}
        proven (proof/prove! artifact admit)
        bundle (evidence/bundle proven {:module "caixa"})
        with-mutants (evidence/bundle
                      proven
                      {:module "caixa"
                       :mutants (get (prove/gather artifact {:mutants mutate/unjustified} {})
                                     :mutants)})
        stamped (machine/proof-stamp declaration with-mutants)]
    (testing "a bundle without mutants has no mark"
      (is (nil? (:mutants (machine/proof-stamp declaration bundle)))))
    (testing "the mark counts killed and lists every survivor with its class"
      (is (= {:killed 4
              :survived [{:transition :caixa/close
                          :dropped [:= [:get [:var :state] :status] :open]
                          :class :stutter-only}
                         {:transition :caixa/reject-closed
                          :dropped [:= [:get [:var :state] :status] :closed]
                          :class :stutter-only}
                         {:transition :caixa/replay-r1
                          :dropped [:>= [:get [:var :state] :applied-1] 1]
                          :class :stutter-only}
                         {:transition :caixa/replay-r2
                          :dropped [:>= [:get [:var :state] :applied-2] 1]
                          :class :stutter-only}]
              :negated {:killed 3
                        :survived [{:transition :caixa/reject-closed
                                    :negated [:= [:get [:var :state] :status] :closed]
                                    :class :stutter-only}
                                   {:transition :caixa/replay-r1
                                    :negated [:>= [:get [:var :state] :applied-1] 1]
                                    :class :stutter-only}
                                   {:transition :caixa/replay-r2
                                    :negated [:>= [:get [:var :state] :applied-2] 1]
                                    :class :stutter-only}]}}
             (:mutants stamped))))))
