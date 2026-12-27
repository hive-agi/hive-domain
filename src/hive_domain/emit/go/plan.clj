(ns hive-domain.emit.go.plan
  "Build the plan of the Go core of one compiled machine: every name, type
   and lowered expression the text sections need, checked before any text is
   written. A machine outside the slice is refused here, by name."
  (:require [hive-domain.adapter.malli :as malli-adapter]
            [hive-domain.case-export :as case-export]
            [hive-domain.emit.go.expr :as gexpr]
            [hive-domain.emit.go.names :as names]
            [hive-domain.emit.go.source :as source]
            [hive-domain.emit.go.types :as types :refer [refuse!]]
            [hive-domain.declared :as declared]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- env-of
  "The lowering environment of one part of a transition."
  [state-record input-record enums context]
  {:state state-record :input input-record :enums enums :context context})

(defn- expected-type [{:keys [kind enum-id]}]
  (case kind :int :int :bool :bool :enum [:enum enum-id]))

(defn- unnamed-checks
  "The checks of a guard with no refusal table: none for a guard that is the
   literal `true`, else the whole guard refused as RefusalUnnamed."
  [guard env]
  (if (true? guard)
    []
    [{:refusal "RefusalUnnamed" :text (:text (gexpr/lower guard :bool env))}]))

(defn- guard-checks
  "One check per guard conjunct, each with the refusal constant it names."
  [declaration refusals env]
  (if (seq refusals)
    (mapv (fn [refusal conjunct]
            {:refusal (source/refusal-constant refusal)
             :text (:text (gexpr/lower conjunct :bool (assoc-in env [:context :refusal] refusal)))})
          refusals (case-export/guard-conjuncts declaration))
    (unnamed-checks (declared/guard declaration false) env)))

(defn- update-plan
  "One update function: its name, field, Go type, text, and for an int the
   interval its value lies in over the type bounds."
  [go-name state-record env [field-key expression]]
  (let [field (types/field state-record field-key)
        field-env (assoc-in env [:context :field] field-key)]
    (when-not field
      (refuse! :go/unknown-update-field (:context field-env)))
    (let [{:keys [text lo hi]} (gexpr/lower expression (expected-type field) field-env)]
      {:fn-name (str go-name (:go-name field))
       :field-key field-key
       :go-field (:go-name field)
       :go-type (source/go-type field)
       :text text :lo lo :hi hi})))

(defn- check-refusal-table!
  "Refuse a refusal table that does not line up with the guard conjuncts."
  [id declaration refusals]
  (when (and (seq refusals)
             (not= (count refusals) (count (case-export/guard-conjuncts declaration))))
    (refuse! :go/refusal-arity-mismatch {:transition id :refusals (vec refusals)})))

(defn- transition-plan
  "The plan of one transition: names, signature types, guard checks and one
   update function per updated field, in field declaration order."
  [{:keys [state-record records enums refusals]} [id declaration]]
  (let [input-record (get records (:input declaration))
        go-name (names/exported id)
        env (env-of state-record input-record enums {:transition id})
        table (get refusals id)
        order (into {} (map-indexed (fn [i f] [(:key f) i]) (:fields state-record)))]
    (check-refusal-table! id declaration table)
    {:id id :go-name go-name
     :state (:go-name state-record) :input (:go-name input-record)
     :state-record state-record :input-record input-record
     :checks (guard-checks declaration table (assoc-in env [:context :part] :guard))
     :updates (mapv #(update-plan go-name state-record (assoc-in env [:context :part] :update) %)
                    (sort-by #(order (key %) -1) (:updates declaration)))}))

(defn- invariant-plan [state-record enums laws id]
  (let [{:keys [expression]} (declared/claim (get laws id))
        env (env-of state-record nil enums {:part :invariant :law id})]
    {:id id :fn-name (str "Invariant" (names/exported id)) :state (:go-name state-record)
     :text (:text (gexpr/lower expression :bool env))}))

(defn- machine-of [compiled machine-id]
  (or (get-in compiled [:machines machine-id])
      (refuse! :go/unknown-machine {:machine machine-id
                                    :known (vec (sort (keys (:machines compiled))))})))

(defn- record-models
  "`{type-id record-model}` of the machine's state and every input type."
  [types machine]
  (let [ids (distinct (cons (:state machine) (map :input (vals (:transitions machine)))))]
    (into {} (map (fn [id] [id (types/record-model types id)])) ids)))

(defn- check-transition-states! [machine]
  (doseq [[id declaration] (:transitions machine)
          :when (not= (:state machine) (:state declaration))]
    (refuse! :go/transition-state-differs {:transition id :state (:state declaration)})))

(defn- invariant-ids
  "The invariants the machine keeps, as `hive-domain.case-export` reads them."
  [machine]
  (or (not-empty (:invariants machine))
      (get-in machine [:hive-test.stateful :invariants])))

(defn- all-names
  "Every top-level Go identifier the plan declares."
  [{:keys [enums records refusal-ids transitions invariants]}]
  (concat (map names/exported (keys enums))
          (for [[enum-id members] enums m members] (gexpr/enum-constant enum-id m))
          (mapcat (fn [r] [(:go-name r) (str "New" (:go-name r))]) records)
          (map source/refusal-constant refusal-ids)
          (mapcat (fn [t] (concat [(:go-name t) (str (:go-name t) "Refusal")
                                   (str (:go-name t) "Enabled")]
                                  (map :fn-name (:updates t))))
                  transitions)
          (map :fn-name invariants)
          ["Refusal" "RefusalNone" "RefusalUnnamed"]))

(defn- check-names! [plan]
  (when-let [twins (seq (names/collisions (all-names plan)))]
    (refuse! :go/identifier-collision {:machine (:machine plan) :names (vec twins)})))

(defn machine-plan
  "The checked plan of the Go core of `machine-id` in the compiled spec.
   `opts`: `:package` (required, a plain Go package name) and `:refusals`
   `{transition-id [refusal-id ...]}` as `export-cases` takes it."
  [compiled machine-id {:keys [package refusals]}]
  (when-not (names/package-name? package)
    (refuse! :go/invalid-package-name {:package package}))
  (when (names/command-package? package)
    (refuse! :go/package-main {:package package}))
  (let [machine (machine-of compiled machine-id)
        _ (check-transition-states! machine)
        records (record-models (malli-adapter/types-of (:domain compiled)) machine)
        state-record (get records (:state machine))
        enums (types/enums (vals records))
        ctx {:state-record state-record :records records :enums enums :refusals refusals}
        plan {:machine machine-id :package package :enums enums
              :records (vec (sort-by :go-name (vals records)))
              :state-record state-record
              :state (:go-name state-record)
              :refusal-ids (vec (distinct (mapcat val (sort-by key refusals))))
              :transitions (mapv #(transition-plan ctx %) (sort-by key (:transitions machine)))
              :invariants (mapv #(invariant-plan state-record enums (:laws compiled) %)
                                (sort (invariant-ids machine)))}]
    (check-names! plan)
    plan))
