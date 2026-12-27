(ns hive-domain.transition-build
  "Explicit validation and deterministic EDN emission of transitions. Source macros
   are owned by hive-domain.transition and only emit inert declaration data."
  (:require [clojure.edn :as edn]
            [hive-domain.expr :as expr]
            [hive-domain.schema :as schema]
            [hive-domain.transition :as transition]
            [hive-dsl.result :as r]
            [malli.core :as m]
            [malli.registry :as mr]
            [hive-domain.state-domain :as state-domain]
            [hive-domain.declared :as declared]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- type-registry
  "Malli registry of the domain's named types over the default schemas."
  [domain]
  (mr/composite-registry
   (m/default-schemas)
   (mr/mutable-registry
    (atom (into {} (map (fn [[type-id definition]] [type-id (:schema definition)]))
                (or (:types domain) {}))))))

(defn- valid-ref?
  "True when `value` conforms to the type named `type-id` in `registry`; a type
   the registry cannot resolve is false, never an exception."
  [registry type-id value]
  (try (m/validate type-id value {:registry registry})
       (catch Exception _ false)))

(defn- state-domain-derivation
  "How an omitted state domain is filled: the machine's explicit domain, else
   the state schema's finite domain. Nil when the transition declares its own."
  [transition-spec domain machine]
  (when-not (contains? transition-spec :state-domain)
    (if (contains? machine :state-domain)
      {:values (:state-domain machine)}
      (state-domain/finite-domain domain (:state transition-spec)))))

(defn- refused
  "The Result refusing `transition-spec` with `refusal` as its single error."
  [transition-spec refusal]
  (r/err ::refused {:transition transition-spec :refusal refusal}))

(defn- resolved-transition
  "Result: the transition with its state domain filled in, or the refusal
   naming why that domain could not be derived."
  [transition-spec domain machine-id]
  (let [derivation (state-domain-derivation transition-spec domain
                                            (get-in domain [:machines machine-id]))]
    (cond
      (= :unsupported (:status derivation))
      (refused transition-spec {:kind :unsupported-state-domain
                                :machine machine-id
                                :state (:state transition-spec)
                                :reason (:reason derivation)
                                :field (:field derivation)
                                :limit (:limit derivation)})
      derivation (r/ok (assoc transition-spec :state-domain (:values derivation)))
      :else (r/ok transition-spec))))

(defn- well-shaped
  "Result: the transition when it has the TransitionDef shape, else the
   refusal carrying the shape explanation."
  [transition-spec]
  (if (schema/transition-valid? transition-spec)
    (r/ok transition-spec)
    (refused transition-spec {:kind :transition-shape
                              :explanation (schema/transition-explain transition-spec)})))

(defn- closed-under-steps?
  "True when no enabled step from the finite state x input product leaves
   the finite state domain (`transition/domain-exits`)."
  [transition-spec]
  (empty? (transition/domain-exits transition-spec)))

(def ^:private TransitionFacts
  "What the finite-domain checks read about one well-shaped transition."
  [:map
   [:transition :map]
   [:types :map]
   [:machine [:maybe :map]]
   [:machine-id :qualified-keyword]
   [:state-fields set?]
   [:input-valid? :boolean]
   [:state-values-valid? :boolean]
   [:states-valid? :boolean]
   [:expressions-valid? :boolean]
   [:enabled-total? :boolean]])

(defn- transition-facts
  "Every fact the finite-domain checks read, derived once from a well-shaped
   transition and its domain."
  [{:keys [state input input-domain state-domain updates] :as transition-spec}
   domain machine-id]
  (let [registry (type-registry domain)
        state-fields (set (keys (first state-domain)))
        facts {:transition transition-spec
               :types (or (:types domain) {})
               :machine (get-in domain [:machines machine-id])
               :machine-id machine-id
               :state-fields state-fields
               :input-valid? (every? #(valid-ref? registry input %) input-domain)
               :state-values-valid? (every? #(valid-ref? registry state %) state-domain)
               :states-valid? (every? #(and (map? %) (= state-fields (set (keys %))))
                                      state-domain)
               :expressions-valid? (and (expr/expression? (declared/guard transition-spec false))
                                        (every? expr/expression? (vals updates)))}]
    (assoc facts :enabled-total?
           (and (every? facts [:input-valid? :state-values-valid? :states-valid?
                               :expressions-valid?])
                (closed-under-steps? transition-spec)))))

(m/=> transition-facts [:=> [:cat :map :map :qualified-keyword] TransitionFacts])

(defn- declared-type?
  "Check: the transition's `role` (:input or :state) names a declared type."
  [role]
  (fn [{:keys [types transition]}] (contains? types (get transition role))))

(defn- role-error
  "Error builder: `kind` reported with the transition's `role` type."
  [kind role]
  (fn [{:keys [transition]}] {:kind kind role (get transition role)}))

(def ^:private transition-checks
  "The finite-domain checks, in report order. Each pairs the fact that must
   hold with the error reported when it does not."
  [{:holds? (declared-type? :input) :error (role-error :missing-input-type :input)}
   {:holds? (declared-type? :state) :error (role-error :missing-state-type :state)}
   {:holds? (fn [{:keys [machine transition]}]
              (boolean (and machine (= (:state transition) (:state machine)))))
    :error (fn [{:keys [machine-id]}] {:kind :machine-state-mismatch :machine machine-id})}
   {:holds? :input-valid? :error (role-error :input-domain-outside-type :input)}
   {:holds? :state-values-valid? :error (role-error :state-domain-outside-type :state)}
   {:holds? (fn [{:keys [transition]}]
              (every? #(= (count %) (count (set %)))
                      ((juxt :input-domain :state-domain) transition)))
    :error (constantly {:kind :invalid-finite-domain})}
   {:holds? :expressions-valid? :error (constantly {:kind :invalid-transition-expression})}
   {:holds? (fn [{:keys [state-fields transition]}]
              (= state-fields (set (keys (:updates transition)))))
    :error (constantly {:kind :updates-must-cover-state-fields})}
   {:holds? :states-valid? :error (constantly {:kind :state-domain-must-be-closed-maps})}
   {:holds? (fn [{:keys [machine transition]}]
              (boolean (and machine (some #(= (:initial machine) %)
                                          (:state-domain transition)))))
    :error (constantly {:kind :initial-state-outside-domain})}
   {:holds? :enabled-total?
    :error (constantly {:kind :enabled-transition-leaves-finite-state-domain})}])

(defn- transition-errors
  "The errors of every check in `transition-checks` that `facts` fail, in order."
  [facts]
  (into []
        (keep (fn [{:keys [holds? error]}] (when-not (holds? facts) (error facts))))
        transition-checks))

(m/=> transition-errors [:=> [:cat TransitionFacts] [:vector :map]])

(defn validate-transition
  "Validate a transition with its explicit state domain or a derived one.

   When state-domain derivation is refused, return the reason in the transition
   errors."
  [transition-spec domain machine-id]
  (let [shaped (r/bind (resolved-transition transition-spec domain machine-id)
                       well-shaped)]
    (if (r/ok? shaped)
      (let [errors (transition-errors (transition-facts (:ok shaped) domain machine-id))]
        {:valid? (empty? errors) :errors errors :transition (:ok shaped)})
      {:valid? false :transition (:transition shaped) :errors [(:refusal shaped)]})))

(m/=> validate-transition [:=> [:cat :map :map :qualified-keyword] :map])


(defn validate!
  [transition-spec domain machine-id]
  (let [{:keys [valid? errors transition]} (validate-transition transition-spec domain machine-id)]
    (if valid?
      transition
      (throw (ex-info "Invalid transition declaration"
                      {:error :hive-domain/invalid-transition
                       :errors errors})))))

(defn build
  "Validate and attach a transition to its explicit machine, preserving sibling
   transitions. An omitted state domain comes from the machine's explicit
   domain or the state's Malli schema. Returns portable compiled-machine data."
  [machine-id transition-spec domain]
  (let [transition-spec (validate! transition-spec domain machine-id)
        machine (get-in domain [:machines machine-id])]
    (when-not machine
      (throw (ex-info "Unknown transition machine"
                      {:error :hive-domain/transition-machine-missing :machine machine-id})))
    (when (contains? (:transitions machine) (:id transition-spec))
      (throw (ex-info "Transition id is already declared on this machine"
                      {:error :hive-domain/duplicate-transition
                       :machine machine-id :transition (:id transition-spec)})))
    (assoc machine :transitions (assoc (:transitions machine)
                                       (:id transition-spec) transition-spec))))

(m/=> validate! [:=> [:cat :map :map :qualified-keyword] :map])

(defn- canonical-edn
  "Print portable EDN with deterministic map and set ordering."
  [value]
  (cond
    (map? value) (into (sorted-map-by #(compare (pr-str %1) (pr-str %2)))
                       (map (fn [[k v]] [k (canonical-edn v)])) value)
    (set? value) (into (sorted-set-by #(compare (pr-str %1) (pr-str %2)))
                       (map canonical-edn) value)
    (vector? value) (mapv canonical-edn value)
    (sequential? value) (map canonical-edn value)
    :else value))

(defn artifact
  "Emit deterministic versioned EDN from the inert compiled-machine projection."
  [machine-id transition-spec domain]
  (let [machine (build machine-id transition-spec domain)
        data {:model/version "hive-domain.transition/v1"
              :model/provenance {:compiler "hive-domain.transition-build"
                                 :domain/id (:domain/id domain)
                                 :domain/version (:domain/version domain)
                                 :machine/id machine-id
                                 :effects []}
              :model/machine machine}]
    (str (pr-str (canonical-edn data)) "\n")))

(def ^:private ArtifactContext
  "What reading one artifact checks: its version, provenance and machine, the
   machine id the provenance names, and the domain it is read against."
  [:map
   [:version any?]
   [:provenance any?]
   [:machine any?]
   [:machine-id any?]
   [:domain :map]])

(defn- artifact-context
  "The ArtifactContext of a parsed artifact `data` read against `domain`."
  [{:keys [model/version model/provenance model/machine]} domain]
  {:version version
   :provenance provenance
   :machine machine
   :machine-id (:machine/id provenance)
   :domain domain})

(defn- provenance-matches?
  "True when the artifact names this domain and version and a declared machine
   whose non-transition data it reproduces, keeping every declared transition."
  [{:keys [provenance machine machine-id domain]}]
  (let [selected (get-in domain [:machines machine-id])]
    (boolean
     (and (= (:domain/id domain) (:domain/id provenance))
          (= (:domain/version domain) (:domain/version provenance))
          (qualified-keyword? machine-id)
          selected
          (= (dissoc selected :transitions) (dissoc machine :transitions))
          (every? (fn [[transition-id transition]]
                    (= transition (get (:transitions machine) transition-id)))
                  (:transitions selected))))))

(defn- undeclared-law
  "The first invariant or liveness law the artifact machine names that the
   domain does not declare, or nil."
  [{:keys [machine domain]}]
  (first (remove #(contains? (:laws domain) %)
                 (concat (:invariants machine) (:liveness machine)))))

(def ^:private artifact-checks
  "The artifact checks, in order. Each answers nil when the artifact passes,
   else the message and ex-data of the refusal."
  [(fn [{:keys [version]}]
     (when-not (= "hive-domain.transition/v1" version)
       ["Unsupported transition artifact version"
        {:error :hive-domain/unsupported-model-version :version version}]))
   (fn [{:keys [provenance machine-id] :as ctx}]
     (when-not (provenance-matches? ctx)
       ["Transition artifact provenance does not match domain machine"
        {:error :hive-domain/artifact-provenance-mismatch
         :provenance provenance :machine-id machine-id}]))
   (fn [{:keys [machine]}]
     (when-not (m/validate schema/MachineDef machine)
       ["Invalid machine in transition artifact"
        {:error :hive-domain/invalid-transition-artifact
         :explanation (m/explain schema/MachineDef machine)}]))
   (fn [{:keys [machine machine-id domain]}]
     (when-not (valid-ref? (type-registry domain) (:state machine) (:initial machine))
       ["Transition artifact initial state is outside its declared type"
        {:error :hive-domain/invalid-artifact-initial-state
         :machine machine-id :initial (:initial machine)}]))
   (fn [{:keys [machine-id] :as ctx}]
     (when-let [law-id (undeclared-law ctx)]
       ["Transition artifact refers to an undeclared law"
        {:error :hive-domain/artifact-law-missing
         :machine machine-id :law law-id}]))])

(defn- artifact-refusal
  "The first failing artifact check's [message data], or nil when all pass."
  [ctx]
  (some #(% ctx) artifact-checks))

(m/=> artifact-refusal [:=> [:cat ArtifactContext] [:maybe [:tuple :string :map]]])

(defn- checked-transition!
  "The validated transition stored under `transition-id`; throws when the key
   is not its declaration id or the transition is invalid."
  [{:keys [domain machine-id]} transition-id transition-spec]
  (when-not (= transition-id (:id transition-spec))
    (throw (ex-info "Transition key does not match declaration id"
                    {:error :hive-domain/artifact-transition-id-mismatch
                     :key transition-id :id (:id transition-spec)})))
  (validate! transition-spec domain machine-id))

(defn- checked-transitions!
  "Every artifact transition validated, keyed as in the artifact."
  [{:keys [machine] :as ctx}]
  (let [transitions (:transitions machine)]
    (reduce-kv (fn [steps transition-id transition-spec]
                 (assoc steps transition-id
                        (checked-transition! ctx transition-id transition-spec)))
               (empty transitions)
               transitions)))

(defn read-artifact
  "Read a versioned artifact and validate provenance, machine identity, and each
   transition using the same finite-domain builder validation."
  [text domain]
  (let [{:keys [version provenance machine] :as ctx}
        (artifact-context (edn/read-string text) domain)]
    (when-let [[message data] (artifact-refusal ctx)]
      (throw (ex-info message data)))
    (let [checked (checked-transitions! ctx)]
      {:model/version version
       :model/provenance provenance
       :model/machine (cond-> machine
                        (contains? machine :transitions) (assoc :transitions checked))})))

(m/=> read-artifact [:=> [:cat :string :map] :map])
