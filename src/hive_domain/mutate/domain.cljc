(ns hive-domain.mutate.domain
  "Judge each guard mutant over its OWN reachable domain.

   `hive-domain.mutate/guard-mutants` keeps the original machine's fixed
   `:state-domain` on every transition, and leaving it counts as a refutation.
   A guard-drop mutant that reaches a state outside the original's domain then
   reads as killed for the wrong reason, never judged for what it does there.
   Each mutant is instead explored over the finite domain of the machine's
   state type (`hive-domain.state-domain/finite-domain`); the states IT
   reaches are collected by the pure explorer (`hive-domain.deadlock/reachable`)
   and merged back into every transition that carried the machine's own
   domain, before the mutant is checked (`hive-domain.mutate/check-mutant`).

   A state type with no finite domain (unbounded field, or a hand-built
   machine carrying none) leaves the declared domain as it was: nothing wider
   exists to explore. A mutant whose own exploration is truncated is
   `:unproven` with the reason: never killed, never a pass."
  (:require [hive-domain.deadlock :as deadlock]
            [hive-domain.mutate :as mutate]
            [hive-domain.state-domain :as state-domain]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- finite-states
  "The finite value vector of `machine`'s state type in `domain`, or nil when
   the type derives none."
  [domain machine]
  (when (and (map? domain) (:state machine))
    (let [{:keys [status values]} (state-domain/finite-domain domain (:state machine))]
      (when (= :derived status) values))))

(defn- initial-state
  "The initial state of `machine` as `hive-domain.stateful/machine` reads it:
   its own `:initial`, else its `:hive-test.stateful` selection, else its
   recife model."
  [machine]
  (or (:initial machine)
      (get-in machine [:hive-test.stateful :initial])
      (get-in machine [:recife :model-spec-draft :init-state])))

(defn rehome
  "`machine` with the machine's `:state-domain` set to `states`, and every
   transition that carried the machine's own domain given `states`. A
   transition declaring a domain of its own keeps it."
  [machine states]
  (let [declared (:state-domain machine)
        rehome-one (fn [declaration]
                     (if (= (:state-domain declaration) declared)
                       (assoc declaration :state-domain states)
                       declaration))]
    (cond-> (-> machine
                (assoc :state-domain states)
                (update :transitions update-vals rehome-one))
      (and (nil? (:initial machine)) (some? (initial-state machine)))
      (assoc :initial (initial-state machine)))))

(defn own-domain
  "`{:status :own :states n :machine rehomed}` when `mutant-machine` was
   explored over the finite domain of its state type and `:machine` is the
   mutant re-homed to the states IT reaches. `{:status :refused :reason
   ::exploration-incomplete :states n}` when that exploration was truncated at
   `limit` (default `deadlock/exploration-limit`). `{:status :declared :states
   n :machine mutant-machine}` when the state type derives no finite domain:
   the declared domain is all there is."
  ([domain mutant-machine] (own-domain domain mutant-machine deadlock/exploration-limit))
  ([domain mutant-machine limit]
   (if-let [states (finite-states domain mutant-machine)]
     (let [{reached :states complete? :complete?} (deadlock/reachable
                                                    (rehome mutant-machine states)
                                                    limit)]
       (if complete?
         {:status :own :states (count reached) :machine (rehome mutant-machine reached)}
         {:status :refused
          :reason ::exploration-incomplete
          :states (count reached)}))
     {:status :declared :states (count (:state-domain mutant-machine))
      :machine mutant-machine})))

(defn judge
  "Each guard mutant of `compiled-machine` judged over its own reachable domain
   in `domain`, as `{:unjustified [...] :unproven [...] :widened n}`.
   `:unjustified` holds the mutants no law refutes (`mutate/check-mutant` of
   the original on the re-homed mutant), each with its `:machine` and
   `:own-domain {:status :own|:declared :states n}`; `:unproven` holds the ones
   whose own exploration was truncated, as `{:transition :dropped :reason
   :states}`; `:widened` counts the mutants whose own domain is not the
   declared one."
  [domain compiled-machine]
  (reduce
   (fn [acc mutant]
     (let [{:keys [status reason states machine]} (own-domain domain (:machine mutant))]
       (if (= :refused status)
         (update acc :unproven conj
                 {:transition (:transition mutant)
                  :dropped (:dropped mutant)
                  :reason reason
                  :states states})
         (let [refuted? (boolean (:refuted? (mutate/check-mutant compiled-machine machine)))
               widened? (not= (:state-domain machine) (:state-domain (:machine mutant)))]
           (cond-> acc
             widened? (update :widened inc)
             (not refuted?)
             (update :unjustified conj
                     (assoc mutant :machine machine
                            :own-domain {:status status :states states})))))))
   {:unjustified [] :unproven [] :widened 0}
   (mutate/guard-mutants compiled-machine)))
