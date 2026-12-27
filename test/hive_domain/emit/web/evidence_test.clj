(ns hive-domain.emit.web.evidence-test
  "What the model answers beside the exported cases."
  (:require [clojure.set :as set]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.case-export :as case-export]
            [hive-domain.emit.web.evidence :as evidence]
            [hive-domain.emit.web.fixtures :as fixtures]
            [hive-domain.emit.web.plan :as plan]
            [hive-domain.emit.web.types :as types]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- evidence-of [compiled machine-id refusals]
  (evidence/evidence compiled
                     (plan/machine-plan compiled machine-id fixtures/reading-target refusals)
                     (case-export/export-cases compiled machine-id {:refusals refusals})))

(defn- wide-spec
  "Six fields of eleven values: more records than are tried, a step that doubles
   one of them, and an input the step does not read."
  []
  (let [fields [:a :b :c :d :e :f]]
    {:domain/id :wide/v1
     :domain/version "0.1.0"
     :types {:wide/state (into [:map {:closed true}] (map #(vector % [:int {:min -5 :max 5}])) fields)
             :wide/none [:map {:closed true}]}
     :laws {}
     :machines
     {:wide/m
      {:state :wide/state
       :state-domain [(zipmap fields (repeat 0))]
       :initial (zipmap fields (repeat 0))
       :transitions
       {:wide/double {:id :wide/double :state :wide/state :input :wide/none :input-domain [{}]
                      :guard true
                      :updates {:c [:* 2 [:get [:var :state] :c]]}}}}}}))

(deftest each-invariant-answers-for-itself
  (let [compiled (fixtures/lowered (fixtures/publish-spec))
        {:keys [invariants exits]} (evidence-of compiled :site/publication fixtures/publish-refusals)]
    (is (= 144 (count invariants)))
    (is (= #{[true true] [true false] [false true] [false false]} (set (map :holds invariants))))
    (testing "in the order of the plan"
      (doseq [{:keys [state holds]} invariants]
        (is (= [(not= :invalid (:live-is state))
                (or (not= 0 (:live state)) (= :none (:live-is state)))]
               holds))))
    (is (= [] exits))))

(deftest both-sides-of-a-comparison-are-asked-outside-the-check-scope
  (let [compiled (fixtures/lowered (fixtures/walk-spec))
        {:keys [cases invariants]} (evidence-of compiled :walk/m fixtures/walk-refusals)
        exported (:cases (case-export/export-cases compiled :walk/m {:refusals fixtures/walk-refusals}))
        past (fn [{:keys [state input]}] (- (:at input) (:last state)))
        answers (fn [distance]
                  (into #{} (comp (filter #(= distance (past %))) (map (juxt :outcome :refusal))) cases))]
    (is (= #{[:refused :walk/went-back]} (answers -1)))
    (is (= #{[:ok nil]} (answers 0) (answers 2000)))
    (is (= #{[:refused :walk/too-far]} (answers 2001)))
    (testing "and answered as the model does"
      (doseq [{:keys [state input outcome next] :as asked} cases]
        (is (= outcome (if (<= 0 (past asked) 2000) :ok :refused)))
        (is (= next (when (= :ok outcome)
                      {:last (:at input) :farthest (max (:farthest state) (:at input))})))))
    (testing "none of them is exported"
      (is (= #{} (set/intersection (set (map (juxt :state :input) cases))
                                   (set (map (juxt :state :input) exported))))))
    (testing "the invariant too"
      (is (= {2000 #{[true]} 2001 #{[false]}}
             (select-keys (update-vals (group-by (fn [{{:keys [last farthest]} :state}] (- farthest last))
                                                 invariants)
                                       #(set (map :holds %)))
                          [2000 2001]))))
    (testing "and the same ones on every run"
      (is (= cases (:cases (evidence-of compiled :walk/m fixtures/walk-refusals)))))))

(deftest a-step-out-of-the-state-type-is-found-past-the-state-domain
  (let [compiled (fixtures/lowered (wide-spec))
        {:keys [exits]} (evidence-of compiled :wide/m nil)]
    (is (<= 1 (count exits) evidence/exit-limit))
    (is (every? #(= [:wide/double {} :c] [(:transition %) (:input %) (get-in % [:field :key])]) exits))
    (is (every? #(not (<= -5 (* 2 (get-in % [:state :c])) 5)) exits))
    (is (every? (fn [{:keys [state]}] (every? #(<= -5 % 5) (vals state))) exits))
    (testing "and the same ones on every run"
      (is (= exits (:exits (evidence-of compiled :wide/m nil)))))))

(deftest an-exit-starts-inside-the-types
  (let [compiled (fixtures/lowered (wide-spec))
        core-plan (plan/machine-plan compiled :wide/m fixtures/reading-target nil)]
    (is (every? #(types/record-value? (:state-record core-plan) (:state %))
                (:exits (evidence-of compiled :wide/m nil))))))
