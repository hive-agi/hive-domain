(ns hive-domain.check-machine-strict-test
  "Strict mode of check-machine: every enabled step from a reachable state, or
   from a state that keeps every invariant, lands in the machine's state type
   (the `:next-in-state-type` row). And a `check` whose dead-end exploration
   was cut short or never ran says so at the top, so it never reads as a full
   pass."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.check-machine :as check-machine]
            [hive-domain.check-machine-test :refer [counter]]
            [hive-domain.core :as domain]
            [hive-domain.examples.bazaar :as bazaar]
            [hive-domain.examples.caixa :as caixa]
            [hive-domain.examples.outbound :as outbound]
            [hive-domain.examples.parcela :as parcela]
            [hive-domain.examples.todo :as todo]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private level [:get [:var :state] :level])
(def ^:private machine [:machines :m/machine])
(def ^:private bump (conj machine :transitions :m/bump))

(def ^:private by-two
  "Levels 0..3, bump adds two and is disabled at level 2. From level 0 only 0
   and 2 are reachable; from level 3, which keeps the invariant, bump writes
   level 5, outside the state type. The default check only reports that pair
   as implicitly disabled."
  {:domain/id :m/v1 :domain/version "1.0.0" :operations {}
   :types {:m/state {:schema [:map {:closed true} [:level [:int {:min 0 :max 3}]]]}
           :m/input {:schema [:map {:closed true} [:go :boolean]]}}
   :laws {:m/low {:kind :invariant :params {:state :m/state}
                  :assert [:<= level 3] :targets #{:recife}}}
   :machines {:m/machine
              {:state :m/state :initial {:level 0} :commands {}
               :invariants [:m/low] :liveness []
               ;; the states the move lands in and cannot leave again: level
               ;; 2 and 3, the declared end
               :terminal [:> level 1]
               :transitions {:m/bump {:id :m/bump :state :m/state :input :m/input
                                      :input-domain [{:go true}]
                                      :guard [:not= level 2]
                                      :updates {:level [:+ level 2]}}}}}})

(defn- refusals
  [spec options]
  (let [{:keys [valid? errors]} (domain/check spec options)]
    (when-not valid?
      (mapv (juxt :subject :reason) errors))))

(def ^:private strict {:strict? true})

(deftest the-row-is-in-the-strict-table-only
  (is (some #{:next-in-state-type} (map :id check-machine/strict-checks)))
  (is (not-any? #{:next-in-state-type} (map :id check-machine/checks)))
  (is (contains? check-machine/reasons :next-state-outside-type))
  (testing "strict adds the row once, to any table"
    (is (= check-machine/strict-checks (check-machine/strict check-machine/checks)))
    (is (= check-machine/strict-checks (check-machine/strict check-machine/strict-checks)))
    (is (= [:next-in-state-type] (map :id (check-machine/strict []))))))

(deftest strict-mode-refuses-a-step-out-of-the-type-from-an-invariant-state
  (testing "by default the pair is data: valid, reported as implicitly disabled"
    (is (nil? (refusals by-two nil)))
    (is (= 1 (get-in (domain/check by-two)
                     [:machines :m/machine :implicitly-disabled :m/bump :count]))))
  (testing "strict: refused, the witness naming state, transition, input and next"
    (let [{:keys [valid? errors]} (domain/check by-two strict)]
      (is (false? valid?))
      (is (= [{:kind :machine :subject [:m/machine :transition :m/bump]
               :reason :next-state-outside-type
               :transition :m/bump :state {:level 3} :input {:go true} :next {:level 5}
               :reachable? false}]
             (mapv #(dissoc % :errors) errors)))
      (is (some? (:errors (first errors))) "the type's explanation of :next")))
  (testing "a state that breaks an invariant and is unreachable is not asked"
    (is (nil? (refusals (assoc-in by-two [:laws :m/low :assert] [:<= level 2]) strict))))
  (testing "a guard that keeps every step in the type passes strict mode"
    (is (nil? (refusals (assoc-in by-two (conj bump :guard) [:< level 2]) strict)))))

(deftest strict-mode-names-a-reachable-step-out-of-the-type
  ;; From level 1, 3 is reachable and bump leaves both the domain and the type
  ;; there: the default refusal stands, and strict mode adds its own.
  (let [spec (assoc-in by-two (conj machine :initial) {:level 1})]
    (is (= [[[:m/machine :transition :m/bump] :enabled-transition-leaves-finite-state-domain]]
           (refusals spec nil)))
    (let [errors (:errors (domain/check spec strict))]
      (is (= [:enabled-transition-leaves-finite-state-domain :next-state-outside-type]
             (mapv :reason errors)))
      (is (= {:state {:level 3} :next {:level 5} :reachable? true}
             (select-keys (peek errors) [:state :next :reachable?]))))))

(deftest strict-is-a-closed-boolean-option
  (doseq [v [nil "true" 1]]
    (is (= {:error :hive-domain/invalid-check-options :key :strict?}
           (try (domain/check counter {:strict? v}) nil
                (catch clojure.lang.ExceptionInfo e (select-keys (ex-data e) [:error :key]))))
        (pr-str v)))
  (testing "strict false is the default table"
    (is (= (domain/check counter) (domain/check counter {:strict? false})))))

(def ^:private examples
  {:caixa (caixa/spec) :parcela (parcela/spec) :outbound outbound/spec
   :todo (todo/spec) :bazaar bazaar/spec})

(deftest every-example-passes-strict-mode
  (is (= {:caixa [] :parcela [] :outbound [] :todo [] :bazaar []}
         (update-vals examples #(:errors (domain/check % strict))))))

(deftest the-report-names-the-strict-row-when-it-ran
  (is (some #{:next-in-state-type}
            (get-in (domain/check counter strict)
                    [:machines :counter/machine :bounded-checks :ran])))
  (is (not-any? #{:next-in-state-type}
                (get-in (domain/check counter)
                        [:machines :counter/machine :bounded-checks :ran]))))

(deftest a-cut-short-exploration-is-reported-as-partial
  (testing "every machine explored to the end: complete"
    (is (= {:status :complete} (:exploration (domain/check counter)))))
  (testing "the limit cut the exploration short: partial, naming the machine"
    (let [{:keys [errors exploration undeclared-dead-ends]}
          (domain/check counter {:exploration-limit 2})]
      (is (= #{:law-not-decided} (set (map :reason errors)))
          "a law the walk did not finish is not called kept")
      (is (= :incomplete (get-in undeclared-dead-ends [:counter/machine :status])))
      (is (= {:status :partial :incomplete [:counter/machine]} exploration))))
  (testing "a machine with transitions that could not be explored: partial"
    (let [unbounded (assoc-in counter [:types :counter/state]
                              [:map {:closed true} [:status :counter/status] [:n :int]])]
      (is (= {:status :partial :not-explored [:counter/machine]}
             (:exploration (domain/check unbounded))))))
  (testing "a machine without transitions has nothing to explore: complete"
    (is (= {:status :complete} (:exploration (domain/check bazaar/spec)))))
  (testing "an invalid domain carries no exploration verdict"
    (is (not (contains? (domain/check by-two (assoc strict :exploration-limit 2))
                        :exploration)))))
