(ns hive-domain.check-machine.reached-law
  "Does every state a machine reaches keep its invariants, and every step it
   takes keep the laws checked on that transition?

   The walk is bounded. A law no visited state breaks holds only when the walk
   visited every reachable state; otherwise it is not decided, and says so."
  (:require [hive-domain.declared :as declared]
            [hive-domain.law-parameter :as law-parameter]
            [hive-domain.step-law :as step-law]
            [hive-domain.transition :as transition]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- invariant-breaks
  "`(fn [states])` answering the first of `states` where `expression` does not
   hold, as a partial violation, or nil."
  [expression]
  (let [read-at (step-law/reader expression)]
    (fn [states]
      (some (fn [state]
              (let [found (read-at {:state state})]
                (cond
                  (= :fails found) {:reason :reachable-violates-invariant :state state}
                  (map? found) (assoc found :reason :law-not-evaluable :state state))))
            states))))

(defn- inputs-of
  [{:keys [input-domain]} {:keys [checked-on]}]
  (if (contains? checked-on :input) [(:input checked-on)] input-domain))

(defn- step-breaks
  "`(fn [states])` answering the first enabled step from one of `states` at
   which `expression` is false, as a partial violation, or nil. A step where it
   has no value is the `:law-premises` row's to name."
  [declaration law expression]
  (let [read-at (step-law/reader expression)
        index (delay (transition/domain-index declaration))]
    (fn [states]
      (first (for [state states
                   input (inputs-of declaration law)
                   :when (and (transition/enabled? declaration @index state input)
                              (= :fails (read-at {:state state :input input})))]
               {:reason :step-violates-law :transition (:id declaration)
                :state state :input input})))))

(defn- invariant-units
  "One unit per invariant of the machine that it does not `:expect` to break."
  [{:keys [machine-id machine domain]}]
  (for [id (distinct (:invariants machine))
        :let [{:keys [expression] :as claim} (declared/claim (get-in domain [:laws id]))]
        :when (and claim (not (contains? (:expect machine) id)))]
    {:subject [machine-id :invariants id] :law id :breaks (invariant-breaks expression)}))

(defn- step-units
  "One unit per `:relation` law checked on one of `transitions`."
  [{:keys [machine-id machine checked-laws]} transitions]
  (for [[id law] checked-laws
        :let [declaration (get transitions (get-in law [:checked-on :transition]))
              {bound :law} (law-parameter/at-step law machine declaration)
              {:keys [expression] :as claim} (when bound (declared/claim bound))]
        :when (and claim (= :relation (:kind law)))]
    {:subject [machine-id :law id :checked-on] :law id
     :breaks (step-breaks declaration law expression)}))

(defn units
  "The units of a machine context over its `transitions`, each with the states
   it is checked over as its `:state-domain`. `walk` is a delay of
   `hive-domain.deadlock/reachable`, or nil when the reachable states are not
   known: then no unit has `:states`, and all are skipped by name."
  [{:keys [machine] :as ctx} transitions walk]
  (when (seq transitions)
    (map #(assoc % :walk walk :states (when walk [(:initial machine)]))
         (concat (invariant-units ctx) (step-units ctx transitions)))))

(defn violation
  "The violation of one unit, or nil: the first state or step that breaks the
   law, else `:law-not-decided` when the walk stopped before the end."
  [_ctx {:keys [subject law breaks walk]}]
  (let [{:keys [states complete?]} @walk
        broken (breaks states)]
    (cond
      broken (assoc broken :subject subject :law law)
      (not complete?) {:subject subject :reason :law-not-decided :law law
                       :explored (count states)})))
