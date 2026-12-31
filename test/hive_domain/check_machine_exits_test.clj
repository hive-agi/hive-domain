(ns hive-domain.check-machine-exits-test
  "An enabled step that leaves the finite state domain is refused when the
   state it starts from is reachable, and stays data when it is not."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.transition :as transition]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private level [:get [:var :state] :level])
(def ^:private machine [:machines :m/machine])
(def ^:private bump (conj machine :transitions :m/bump))

(def ^:private exit
  [[:m/machine :transition :m/bump] :enabled-transition-leaves-finite-state-domain])

(def ^:private leaving
  "A machine whose only step leaves its declared state domain: the type
   admits level 2, the domain stops at level 1, and bump is enabled there.
   Its invariant `level <= 1` is false of that step."
  {:domain/id :m/v1 :domain/version "1.0.0" :operations {}
   :types {:m/state {:schema [:map {:closed true} [:level [:int {:min 0 :max 2}]]]}
           :m/input {:schema [:map {:closed true} [:go :boolean]]}}
   :laws {:m/low {:kind :invariant :params {:state :m/state}
                  :assert [:<= level 1] :targets #{:recife}}}
   :machines {:m/machine
              {:state :m/state :initial {:level 0} :commands {}
               :invariants [:m/low] :liveness []
               :state-domain [{:level 0} {:level 1}]
               :terminal [:= level 1]
               :transitions {:m/bump {:id :m/bump :state :m/state :input :m/input
                                      :input-domain [{:go true}] :guard true
                                      :updates {:level [:+ level 1]}}}}}})

(defn- refusals
  "`[subject reason]` of every error `spec` is refused with, nil when valid."
  [spec]
  (let [{:keys [valid? errors]} (domain/check spec)]
    (when-not valid?
      (mapv (juxt :subject :reason) errors))))

(deftest an-enabled-step-that-leaves-the-finite-state-domain-is-refused
  ;; `transition/step` answers nil for a step whose next state is outside the
  ;; domain, and the dead-end exploration reads nil as no successor: the
  ;; machine was valid with no dead end, and only `prove` found the exit.
  (testing "check names the machine, the transition, the state, the input and the next state"
    (is (= {:valid? false
            :errors [{:kind :machine
                      :subject [:m/machine :transition :m/bump]
                      :reason :enabled-transition-leaves-finite-state-domain
                      :state {:level 1} :input {:go true} :next {:level 2}}]}
           (select-keys (domain/check leaving) [:valid? :errors]))))
  (testing "validate! and compile-domain throw that refusal"
    (doseq [refuse [domain/validate! domain/compile-domain]]
      (is (= [exit]
             (try (refuse leaving) nil
                  (catch clojure.lang.ExceptionInfo e
                    (mapv (juxt :subject :reason) (:errors (ex-data e)))))))))
  (testing "a domain enumerated from the state type is held to the same rule"
    (is (= [exit [[:m/machine :invariants :m/low] :reachable-violates-invariant]]
           (refusals (update-in leaving machine dissoc :state-domain)))
        "the type admits level 2, so there the invariant is broken as well"))
  (testing "a guard that stops at the edge of the domain keeps the machine valid"
    (is (nil? (refusals (assoc-in leaving (conj bump :guard) [:< level 1]))))))

(deftest compile-unchecked-lowers-the-machine-compile-domain-refuses
  (testing "compile-domain still refuses the reachable exit"
    (is (thrown-with-msg? clojure.lang.ExceptionInfo
                          #":enabled-transition-leaves-finite-state-domain"
                          (domain/compile-domain leaving))))
  (testing "the lowering alone compiles it, and its exiting step answers nil"
    (let [step (get-in (domain/compile-unchecked (domain/normalize leaving)) bump)]
      (is (= [{:level 0} {:level 1}] (:state-domain step)))
      (is (= {:level 1} (transition/step step {:level 0} {:go true})))
      (is (nil? (transition/step step {:level 1} {:go true})))))
  (testing "on a valid machine compile-domain is validation, then that lowering"
    (let [valid (assoc-in leaving (conj bump :guard) [:< level 1])]
      (is (= (:report (domain/compile-domain valid))
             (:report (domain/compile-unchecked (domain/validate! valid))))))))

(def ^:private by-two
  "`leaving` over the four levels of a wider type, stepping by two and never
   from level 2: from level 0 only levels 0 and 2 are reachable, and its one
   step out of the domain starts from level 3."
  (-> leaving
      (assoc-in [:types :m/state :schema] [:map {:closed true} [:level [:int {:min 0 :max 3}]]])
      (update-in machine dissoc :state-domain)
      (assoc-in [:laws :m/low :assert] [:<= level 3])
      ;; the stuck states (level 2 from level 0, level 3 from level 1) are
      ;; the declared end; level 0 and level 1 still move
      (assoc-in (conj machine :terminal) [:> level 1])
      (update-in bump assoc :guard [:not= level 2] :updates {:level [:+ level 2]})))

(deftest an-exit-from-an-unreachable-state-is-data-not-a-refusal
  (let [{:keys [valid? errors machines]} (domain/check by-two)]
    (testing "no reachable state has an enabled step out of the domain: the machine is valid"
      (is (= [true []] [valid? errors]))
      (is (some #{:domain-exits} (get-in machines [:m/machine :bounded-checks :ran])))
      (is (map? (domain/validate! by-two))))
    (testing "the pair is still reported as silently disabled"
      (is (= {:m/bump {:count 1
                       :first {:state {:level 3} :input {:go true} :next {:level 5}}}}
             (get-in machines [:m/machine :implicitly-disabled])))))
  (testing "the same step is refused once the state it starts from is reachable"
    (is (= {:valid? false
            :errors [{:kind :machine
                      :subject [:m/machine :transition :m/bump]
                      :reason :enabled-transition-leaves-finite-state-domain
                      :state {:level 3} :input {:go true} :next {:level 5}}]}
           (select-keys (domain/check (assoc-in by-two (conj machine :initial) {:level 1}))
                        [:valid? :errors])))))
