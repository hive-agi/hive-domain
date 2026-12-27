(ns hive-domain.emit.web.plan
  "The plan of the web core of one compiled machine for one target: every
   type, name and lowered expression the text needs, checked before any text is
   written. A machine outside the slice is refused here, by a `:web/` reason.

   An emitter reads `(machine-plan compiled machine-id target refusals)` and
   nothing else of the machine. TARGET is data:

     {:dialect    the map `hive-domain.emit.web.expr` describes
      :value-name `names/camel` or `names/kebab`: how the target spells a
                  top-level value, called with the parts of the name
      :reserved   {:values #{..} :types #{..} :fields #{..}}: the names the
                  target cannot declare, `names/typescript-reserved`,
                  `names/cljc-reserved` or a map of the emitter's own. An
                  emitter whose text reads one more name adds it here.}

   PLAN, the shape every emitter consumes:

     {:machine      machine id
      :state-record RECORD
      :records      [RECORD ..] the state and every input, sorted by type id
      :enums        [{:enum-id kw :enum-name \"Verdict\"
                      :members [{:member :none :constructor \"VerdictNone\"} ..]} ..]
      :initial      {field-key value}, a value of the state type
      :refusals     [{:refusal kw :constructor \"RefusalAtLimit\"} ..] every
                    refusal a step can answer, each once
      :transitions  [TRANSITION ..] sorted by id
      :invariants   [{:id kw :name \"invariantNeverOver\" :text bool-text} ..]}

     RECORD      {:type-id kw :type-name \"State\" :validate-name \"validateState\"
                  :fields [FIELD ..]} in declaration order, possibly none
     FIELD       {:key :draft-is :name \"draftIs\" :kind :int :min n :max n}
                 or :kind :bool
                 or :kind :enum :enum-id kw :enum-name \"Verdict\" :members [kw ..]
     TRANSITION  {:id kw :name \"bump\" :refusal-name \"bumpRefusal\"
                  :enabled-name \"bumpEnabled\" :input-record RECORD
                  :checks  [{:refusal kw :text bool-text} ..]
                  :updates [{:field FIELD :text text :lo n :hi n} ..]}

   `:checks` are the guard conjuncts in declaration order: the first false one
   names the refusal, and none means always enabled. A guard with no refusal
   table is one check refused as `unnamed-refusal`, where a case of
   `hive-domain.case-export` carries `:refusal nil`. `:updates` are in field
   declaration order, all read against the same state; a field not listed keeps
   its value. `:lo` and `:hi`, on an int only, bound the update over the type;
   they may pass the field's own `:min` and `:max`, so a step validates the
   state and the input before the guard, and the next state before it answers.

   `:name` of a transition or an invariant, `:validate-name`, `:refusal-name`
   and `:enabled-name` are spelled by `:value-name`; `:type-name`, `:enum-name`
   and `:constructor` are upper camel case and the `:name` of a field is lower
   camel case for every target. Only the `:value-name` names and each `:text`
   differ between targets.

   Every name comes from the NAME part of a keyword, and a file also declares
   the value `initial` and the types `Refusal` and `Step`. Two values, two
   fields of a record, or two of the types and constructors together with one
   camel case spelling are refused for EVERY target, so what one target accepts
   another refuses only for its reserved names."
  (:require [hive-domain.adapter.malli :as malli-adapter]
            [hive-domain.case-export :as case-export]
            [hive-domain.declared :as declared]
            [hive-domain.emit.web.expr :as expr]
            [hive-domain.emit.web.names :as names]
            [hive-domain.emit.web.types :as types :refer [refuse!]]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def unnamed-refusal
  "The refusal of a guard that has no refusal table."
  :hive-domain.emit.web/unnamed)

;; --- names -------------------------------------------------------------------

(defn- validate-name [value-name type-id]
  (value-name "validate" type-id))

(defn- transition-names [value-name id]
  {:name (value-name id)
   :refusal-name (value-name id "refusal")
   :enabled-name (value-name id "enabled")})

(defn- invariant-name [value-name id]
  (value-name "invariant" id))

(defn- value-names
  "Every top-level value the plan declares, spelled by `value-name`."
  [value-name {:keys [records transitions invariants]}]
  (concat ["initial"]
          (map #(validate-name value-name (:type-id %)) records)
          (mapcat #(vals (transition-names value-name (:id %))) transitions)
          (map #(invariant-name value-name (:id %)) invariants)))

(defn- type-names
  "Every type and constructor the plan declares."
  [{:keys [records enums refusals]}]
  (concat ["Refusal" "Step"]
          (map :type-name records)
          (map :enum-name enums)
          (map :constructor (mapcat :members enums))
          (map :constructor refusals)))

(defn- field-names [{:keys [records]}]
  (map :name (mapcat :fields records)))

(defn- check-collisions! [plan]
  (doseq [[space declared] [[:types (type-names plan)]
                            [:values (value-names names/camel plan)]]]
    (when-let [twins (seq (names/collisions declared))]
      (refuse! :web/identifier-collision
               {:machine (:machine plan) :space space :names (vec twins)}))))

(defn- check-reserved! [plan {:keys [reserved value-name]}]
  (doseq [[space declared] [[:types (type-names plan)]
                            [:values (value-names value-name plan)]
                            [:fields (field-names plan)]]]
    (when-let [taken (seq (filter (get reserved space #{}) declared))]
      (refuse! :web/reserved-name
               {:machine (:machine plan) :space space :names (vec (sort (distinct taken)))}))))

;; --- expressions -------------------------------------------------------------

(defn- expected-type [{:keys [kind enum-id]}]
  (case kind :int :int :bool :bool :enum [:enum enum-id]))

(defn- unnamed-checks [guard env]
  (if (true? guard)
    []
    [{:refusal unnamed-refusal :text (:text (expr/lower guard :bool env))}]))

(defn- guard-checks
  "One check per guard conjunct, each with the refusal `table` names for it."
  [guard table env]
  (if table
    (mapv (fn [refusal conjunct]
            {:refusal refusal
             :text (:text (expr/lower conjunct :bool (assoc-in env [:context :refusal] refusal)))})
          table (case-export/conjuncts guard))
    (unnamed-checks guard env)))

(defn- update-plan [state-record env [field-key expression]]
  (let [field (types/field state-record field-key)
        field-env (assoc-in env [:context :field] field-key)]
    (when-not field
      (refuse! :web/unknown-update-field (:context field-env)))
    (merge {:field field}
           (select-keys (expr/lower expression (expected-type field) field-env)
                        [:text :lo :hi]))))

(defn- updates-plan [state-record env updates]
  (let [order (zipmap (map :key (:fields state-record)) (range))]
    (mapv #(update-plan state-record env %)
          (sort-by #(order (key %) -1) updates))))

(defn- transition-plan
  [{:keys [target state-record records members refusals]}
   [id {:keys [input updates] :as declaration}]]
  (let [input-record (get records input)
        env {:dialect (:dialect target) :state state-record :input input-record
             :enums members :context {:transition id}}]
    (merge {:id id :input-record input-record
            :checks (guard-checks (declared/guard declaration false) (get refusals id)
                                  (assoc-in env [:context :part] :guard))
            :updates (updates-plan state-record (assoc-in env [:context :part] :update) updates)}
           (transition-names (:value-name target) id))))

(defn- invariant-plan [{:keys [target state-record members]} laws id]
  (let [{:keys [expression]} (declared/claim (get laws id))
        env {:dialect (:dialect target) :state state-record :enums members
             :context {:part :invariant :law id}}]
    {:id id :name (invariant-name (:value-name target) id)
     :text (:text (expr/lower expression :bool env))}))

;; --- the machine -------------------------------------------------------------

(defn- machine-of [compiled machine-id]
  (or (get-in compiled [:machines machine-id])
      (refuse! :web/unknown-machine {:machine machine-id
                                     :known (vec (sort (keys (:machines compiled))))})))

(defn- table-problem
  "Why the refusal table `table` of the transition `declaration` is refused, or
   nil: what `hive-domain.case-export/export-cases` refuses it for."
  [declaration table]
  (cond
    (nil? declaration) :web/refusals-of-unknown-transition
    (nil? table) nil
    (not (and (sequential? table) (every? qualified-keyword? table))) :web/malformed-refusals
    (not= (count table) (count (case-export/guard-conjuncts declaration)))
    :web/refusal-arity-mismatch
    (not= (count table) (count (distinct table))) :web/duplicate-refusal
    :else nil))

(defn- check-machine! [{:keys [state transitions]} refusals]
  (doseq [[id declaration] transitions
          :when (not= state (:state declaration))]
    (refuse! :web/transition-state-differs {:transition id :state (:state declaration)}))
  (doseq [[id table] refusals]
    (when-let [reason (table-problem (get transitions id) table)]
      (refuse! reason {:transition id :refusals table}))))

(defn- record-models [types machine value-name]
  (into {}
        (map (fn [id]
               [id (assoc (types/record-model types id)
                          :validate-name (validate-name value-name id))]))
        (distinct (cons (:state machine) (map :input (vals (:transitions machine)))))))

(defn- initial-of
  "The initial state, read where `hive-domain.case-export` reads it."
  [machine state-record]
  (let [initial (or (:initial machine)
                    (get-in machine [:hive-test.stateful :initial])
                    (get-in machine [:recife :model-spec-draft :init-state]))
        context {:machine (:id machine) :initial initial}]
    (when (nil? initial)
      (refuse! :web/missing-initial context))
    (when-not (types/record-value? state-record initial)
      (refuse! :web/initial-outside-the-state-type context))
    initial))

(defn- invariant-ids [machine]
  (or (not-empty (:invariants machine))
      (get-in machine [:hive-test.stateful :invariants])))

(defn- enum-plan [[enum-id members]]
  {:enum-id enum-id :enum-name (names/pascal enum-id)
   :members (mapv (fn [member]
                    {:member member :constructor (names/member-constructor enum-id member)})
                  members)})

(defn- refusals-plan
  "Every refusal a step can answer, in transition order: the named ones, and
   the unnamed one only when a guard has no table."
  [transitions]
  (mapv (fn [refusal] {:refusal refusal :constructor (names/refusal-constructor refusal)})
        (distinct (map :refusal (mapcat :checks transitions)))))

(defn machine-plan
  "The checked plan of `machine-id` of `compiled` for `target`, in the shape the
   namespace states. `refusals` is `{transition-id [refusal-id ...]}` as
   `export-cases` takes it, or nil. A refusal is thrown with `{:status
   :unsupported :reason :web/... :emitter :web/core ...}` as `ex-data`."
  [compiled machine-id target refusals]
  (let [machine (machine-of compiled machine-id)
        _ (check-machine! machine refusals)
        records (record-models (malli-adapter/types-of (:domain compiled)) machine
                               (:value-name target))
        state-record (get records (:state machine))
        members (types/enums (vals records))
        ctx {:target target :state-record state-record :records records
             :members members :refusals refusals}
        transitions (mapv #(transition-plan ctx %) (sort-by key (:transitions machine)))
        plan {:machine machine-id
              :state-record state-record
              :records (vec (sort-by :type-id (vals records)))
              :enums (mapv enum-plan members)
              :initial (initial-of machine state-record)
              :refusals (refusals-plan transitions)
              :transitions transitions
              :invariants (mapv #(invariant-plan ctx (:laws compiled) %)
                                (sort (invariant-ids machine)))}]
    (check-collisions! plan)
    (check-reserved! plan target)
    plan))
