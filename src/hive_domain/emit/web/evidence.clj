(ns hive-domain.emit.web.evidence
  "What the model answers where the exported cases of `hive-domain.case-export`
   are silent: each invariant on its own, steps from states and inputs outside the
   check scope, and the enabled steps whose next state is outside the state type.
   An exported case never leaves the check scope, and its validity table answers
   for all invariants together.

   Pure, and the same on every run. `hive-domain.emit.web.probe` picks what is
   asked."
  (:require [hive-domain.case-export :as case-export]
            [hive-domain.declared :as declared]
            [hive-domain.emit.web.plan :as plan]
            [hive-domain.emit.web.probe :as probe]
            [hive-domain.emit.web.types :as types]
            [hive-domain.expr :as expr]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private enabled-bases
  "Most exported steps of one transition whose neighbourhood is asked."
  8)

(def ^:private refused-bases
  "Most exported refusals of one transition whose neighbourhood is asked."
  4)

(def ^:private anywhere-limit
  "Most cases of one transition from anywhere in the types."
  200)

(def ^:private state-limit
  "Most states of cases the invariants are asked for."
  2000)

(def exit-limit
  "Most steps out of the state type answered for one transition."
  100)

;; --- steps ---------------------------------------------------------------------

(defn- refusal
  "The refusal of the step from `state` with `input`, or nil when it is enabled."
  [declaration refusals {:keys [state input] :as point}]
  (if (= [plan/unnamed-refusal] refusals)
    (when-not (expr/holds? (declared/guard declaration false) point) plan/unnamed-refusal)
    (case-export/refusal-of declaration refusals state input)))

(defn- next-state [{:keys [updates]} {:keys [state] :as point}]
  (into state (map (fn [[key expression]] [key (expr/evaluate expression point)])) updates))

(defn- answer
  "What the model answers for `point`: an exported case without its `:id`, or the
   step out of the state type as `{:transition :state :input :field}`, the first
   field whose next value is outside its type."
  [state-record {:keys [id] :as declaration} refusals point]
  (let [asked (assoc point :transition id)]
    (if-let [refused (refusal declaration refusals point)]
      (assoc asked :outcome :refused :refusal refused)
      (let [after (next-state declaration point)]
        (if-let [field (first (remove #(types/value? % (get after (:key %)))
                                      (:fields state-record)))]
          (assoc asked :field field)
          (assoc asked :outcome :ok :next after))))))

(defn- starting-points
  "Points of the exported `cases` of one transition: steps, then refusals."
  [cases]
  (let [{steps true refused false} (group-by #(= :ok (:outcome %)) cases)]
    (map #(select-keys % [:state :input])
         (concat (probe/spread enabled-bases steps) (probe/spread refused-bases refused)))))

(defn- transition-evidence
  "`{:cases [..] :exits [..] :capped? bool}` of one transition of the plan.
   `exported` are its exported cases."
  [{:keys [state-domain transitions]} state-record {:keys [id input-record checks]} exported]
  (let [declaration (assoc (get transitions id) :id id)
        records {:state state-record :input input-record}
        ask #(answer state-record declaration (mapv :refusal checks) %)
        rules (cons (declared/guard declaration false) (vals (:updates declaration)))
        known (into #{} (map #(select-keys % [:state :input])) exported)
        {:keys [points capped?]} (probe/around records rules (starting-points exported))
        near (into [] (remove known) points)
        far (remove (into known near)
                    (probe/anywhere records {:state state-domain
                                             :input (:input-domain declaration)}))]
    {:cases (into (into [] (comp (map ask) (filter :outcome)) near)
                  (comp (map ask) (filter :outcome) (take anywhere-limit)) far)
     :exits (into [] (comp (map ask) (filter :field) (take exit-limit)) (concat near far))
     :capped? capped?}))

;; --- invariants ----------------------------------------------------------------

(defn- invariant-table
  "Each invariant for every state of the validity table, then for states near it
   and states the `cases` pass through, as `{:rows [..] :capped? bool}`. No row
   and no cap when there is no invariant."
  [laws {:keys [state-record invariants]} states cases]
  (let [rules (mapv #(:expression (declared/claim (get laws (:id %)))) invariants)
        seeds (map #(hash-map :state %) (probe/spread (+ enabled-bases refused-bases) states))
        {:keys [points capped?]} (probe/around {:state state-record} rules seeds)
        passed (probe/spread state-limit (distinct (keep identity (mapcat (juxt :state :next) cases))))]
    (if (seq rules)
      {:rows (into [] (comp (distinct)
                            (map #(hash-map :state % :holds (mapv (fn [rule] (expr/holds? rule {:state %}))
                                                                  rules))))
                   (concat states (map :state points) passed))
       :capped? capped?}
      {:rows [] :capped? false})))

(defn evidence
  "What the model answers beside the cases of `export`, for the `plan` of a
   machine of `compiled`:

     {:cases      [{:transition id :state value :input value
                    :outcome :ok :next value} or {.. :outcome :refused :refusal id} ..]
                  steps outside the check scope, as exported cases are but for `:id`
      :invariants [{:state value :holds [bool ..]} ..]  a row for every row of the
                  validity table and for states outside it, one bool for each
                  invariant of the plan, in its order
      :exits      [{:transition id :state value :input value :field FIELD} ..]
      :capped?    true when the near cases of some transition or invariant
                  reached `hive-domain.emit.web.probe/near-cases-limit` and the
                  search stopped before nothing new appeared}

   An exit is a step from a state and an input of their types whose next state is
   not one. No exit among those tried does not show that there is none."
  [compiled {:keys [machine state-record transitions] :as plan} {:keys [cases state-validity]}]
  (let [declared-machine (get-in compiled [:machines machine])
        by-transition (group-by :transition cases)
        found (mapv #(transition-evidence declared-machine state-record % (by-transition (:id %)))
                    transitions)
        drawn (into [] (mapcat :cases) found)
        invariants (invariant-table (:laws compiled) plan (map :state state-validity) drawn)]
    {:cases drawn
     :invariants (:rows invariants)
     :exits (into [] (mapcat :exits) found)
     :capped? (boolean (or (:capped? invariants) (some :capped? found)))}))
