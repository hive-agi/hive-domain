(ns hive-domain.deadlock-view-test
  "deadlock/reachable and deadlock/dead-ends on a certificate view, whose
   finite state domain is declared on the MACHINE only. A transition decides
   state membership from its own `:state-domain`, so read as it stands the view
   explores one state, finds it stuck and reports a dead end that the compiled
   machine does not have. The explorer gives the machine-level domain to every
   transition that declares none, as `hive-domain.core` compiles a machine."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.certificate :as cert]
            [hive-domain.core :as domain]
            [hive-domain.deadlock :as deadlock]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private n [:get [:var :state] :n])

(def ^:private ring-spec
  "0 -> 1 -> 2, and 2 is a declared terminal state. The state domain is on the
   machine only."
  {:domain/id :ring/v1 :domain/version "1.0.0" :operations {}
   :types {:ring/state {:schema [:map {:closed true} [:n [:int {:min 0 :max 2}]]]}
           :ring/input {:schema [:enum :go]}}
   :laws {}
   :machines {:ring/machine
              {:state :ring/state :initial {:n 0} :commands {}
               :invariants [] :liveness []
               :terminal [:= n 2]
               :state-domain [{:n 0} {:n 1} {:n 2}]
               :transitions {:ring/step {:id :ring/step :state :ring/state
                                         :input :ring/input :input-domain [:go]
                                         :guard [:< n 2] :updates {:n [:+ n 1]}}}}}})

(def ^:private view (cert/machine-view ring-spec :ring/machine))

(defn- compiled
  "The declaration with its state domain merged into every transition by hand,
   as `hive-domain.core/check` passes a machine to `deadlock` (a compiled
   machine keeps its initial state under `:hive-test.stateful`, not
   `:initial`, so it is not what this namespace reads)."
  []
  (let [machine (get-in ring-spec [:machines :ring/machine])]
    (update machine :transitions update-vals
            #(assoc % :state-domain (:state-domain machine)))))

(deftest the-view-keeps-the-domain-on-the-machine
  (is (:valid? (domain/check ring-spec)))
  (is (not-any? #(contains? % :state-domain) (vals (:transitions view)))))

(deftest reachable-on-a-view-explores-what-the-compiled-machine-explores
  (testing "anti-vacuity: three states, complete"
    (is (= {:states [{:n 0} {:n 1} {:n 2}] :complete? true} (deadlock/reachable view))))
  (is (= (deadlock/reachable (compiled)) (deadlock/reachable view))))

(deftest dead-ends-on-a-view-are-the-compiled-machines
  (is (= {:status :explored :states [{:n 2}] :explored 3
          :limit deadlock/exploration-limit :complete? true}
         (deadlock/dead-ends view)))
  (is (= (deadlock/dead-ends (compiled)) (deadlock/dead-ends view)))
  (testing "the only dead end is the declared terminal, so none is undeclared"
    (is (= [] (:states (deadlock/undeclared-dead-ends view))))))

(deftest a-transitions-own-domain-is-kept
  (let [narrowed (assoc-in view [:transitions :ring/step :state-domain] [{:n 0} {:n 1}])]
    (testing "the step from 1 to 2 leaves the transition's own domain: no move"
      (is (= [{:n 0} {:n 1}] (:states (deadlock/reachable narrowed)))))))
