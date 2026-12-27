(ns hive-domain.emit.records
  "Emit one Clojure namespace of records from the message types of a DomainSpec.

   A proto message is a PRODUCT: a closed Malli map in the DomainSpec. This
   emitter gives every such product the Clojure form a hand-written domain
   would use -- a `defrecord` -- without changing what the value is. A record
   is a map, so the type's own closed schema still validates it, and nothing
   downstream has to choose between the two views.

   Three idioms are emitted, each for the job it is the construct for:

     defprotocol  DomainMessage   every record answers its DomainSpec type id
     defrecord    one per message its REQUIRED fields are the record basis
     defmulti     ->record        the OPEN constructor table, keyed by type id

   Only required fields are basis fields. A record always holds every basis
   field, so an absent OPTIONAL basis field would be present as nil and the
   closed schema would refuse it; an optional field therefore rides in the
   record's extension map, exactly where a missing key is simply missing.

   Strata (CPPB): collect-messages, promote-plan, render, and the boundary
   emit!. The RecordPlan is CLOSED and Malli-validated."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [hive-domain.fs :as fs]
            [hive-domain.module :as module]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; -----------------------------------------------------------------------------
;; The closed RecordPlan
;; -----------------------------------------------------------------------------

(def Nesting
  "How a field holds another message: one, a vector of them, or a map of them."
  [:map {:closed true}
   [:type :qualified-keyword]
   [:cardinality [:enum :one :many :map]]])

(def RecordPlanEntry
  "One message, as the emitter plans its record.

   :required is the record basis, in declaration order; :optional are the
   fields that ride in the extension map; :nested names the fields whose value
   is itself a planned message, so a deep conversion knows where to descend."
  [:map {:closed true}
   [:id :qualified-keyword]
   [:record-sym :symbol]
   [:proto-name [:maybe :string]]
   [:required [:vector :keyword]]
   [:optional [:vector :keyword]]
   [:nested [:map-of :keyword Nesting]]
   [:doc :string]])

(def RecordPlan
  "Everything needed to render one records namespace. :records is sorted by
   type id, so two runs of one spec render byte-identical source."
  [:map {:closed true}
   [:namespace :symbol]
   [:source-namespace {:optional true} [:maybe :symbol]]
   [:records [:vector RecordPlanEntry]]])

(defn plan-valid?
  "True when `plan` conforms to the closed RecordPlan schema."
  [plan]
  (m/validate RecordPlan plan))

(defn plan-explain
  "Malli explanation for a malformed plan, else nil."
  [plan]
  (m/explain RecordPlan plan))

;; -----------------------------------------------------------------------------
;; Collect
;; -----------------------------------------------------------------------------

(defn- map-schema?
  "True when `schema` is a Malli `[:map ...]` form: the shape of a product."
  [schema]
  (and (vector? schema) (= :map (first schema))))

(defn- map-entries
  "The `[key props schema]` entries of a `[:map ...]` form, in order."
  [schema]
  (let [children (if (map? (second schema)) (nnext schema) (next schema))]
    (mapv (fn [entry]
            (if (= 3 (count entry))
              entry
              [(first entry) {} (second entry)]))
          children)))

(defn collect-messages
  "Collect: the product types of `spec`, as `[type-id type-def]` pairs.

   A product is any type whose schema is a `[:map ...]` form. An enum and a
   scalar alias are not products and yield no record."
  [spec]
  (->> (:types spec)
       (filter (fn [[_ type-def]] (map-schema? (:schema type-def))))
       (sort-by key)
       vec))

;; -----------------------------------------------------------------------------
;; Promote
;; -----------------------------------------------------------------------------

(def reserved-symbols
  "Symbols the emitted namespace defines itself; a record may not take one."
  '#{DomainMessage type-id message-records ->record ->map deep->record})

(def ^:private record-reserved-fields
  "Field names `defrecord` keeps for itself."
  #{:__meta :__extmap :__hash :__hasheq})

(defn- refuse!
  [message data]
  (throw (ex-info message data)))

(defn- pascal-case
  "PascalCase a dotted, snaked or kebabbed name: `a.b.foo_bar` -> `ABFooBar`."
  [value]
  (->> (str/split (str value) #"[._\-\s]+")
       (remove str/blank?)
       (map (fn [segment]
              (str (str/upper-case (subs segment 0 1)) (subs segment 1))))
       (apply str)))

(defn- local-name
  "The name of a message inside its package: `pkg.Outer.Inner` -> `Outer.Inner`.
   A type with no wire facts is named by its type id."
  [type-id type-def]
  (let [{:keys [name package]} (get-in type-def [:wire :proto])]
    (cond
      (and name package (str/starts-with? name (str package ".")))
      (subs name (inc (count package)))

      name name
      :else (clojure.core/name type-id))))

(defn- short-symbol
  [type-id type-def]
  (symbol (pascal-case (local-name type-id type-def))))

(defn- qualified-symbol
  "The package-qualified spelling a colliding record falls back to."
  [type-id type-def]
  (symbol (str (pascal-case (namespace type-id))
               (pascal-case (local-name type-id type-def)))))

(defn- record-symbols
  "type id -> record symbol for `messages`.

   A record takes its short message name when that name is unique in the spec
   and not reserved; every record of a colliding name takes the
   package-qualified spelling instead, so no record silently wins a name."
  [messages]
  (let [short (into {} (map (fn [[id type-def]] [id (short-symbol id type-def)]))
                    messages)
        crowded (->> (vals short) frequencies
                     (keep (fn [[sym n]] (when (> n 1) sym)))
                     set)]
    (into {}
          (map (fn [[id type-def]]
                 (let [sym (short id)]
                   [id (if (or (crowded sym) (reserved-symbols sym))
                         (qualified-symbol id type-def)
                         sym)])))
          messages)))

(defn- nesting
  "The Nesting of a field schema over `message-ids`, or nil for a scalar."
  [message-ids schema]
  (cond
    (and (qualified-keyword? schema) (message-ids schema))
    {:type schema :cardinality :one}

    (and (vector? schema) (#{:vector :sequential :set} (first schema))
         (message-ids (last schema)))
    {:type (last schema) :cardinality :many}

    (and (vector? schema) (= :map-of (first schema))
         (message-ids (last schema)))
    {:type (last schema) :cardinality :map}

    (and (vector? schema) (= :maybe (first schema)))
    (nesting message-ids (last schema))

    :else nil))

(defn- record-entry
  [message-ids symbols [type-id type-def]]
  (let [entries (map-entries (:schema type-def))
        required (filterv (fn [[_ props _]] (not (:optional props))) entries)
        optional (filterv (fn [[_ props _]] (:optional props)) entries)
        proto-name (get-in type-def [:wire :proto :name])]
    (doseq [[field] entries]
      (when-not (simple-keyword? field)
        (refuse! (str "Message " type-id " field " (pr-str field)
                      " is not a simple keyword and cannot be a record field")
                 {:error :hive-domain.emit.records/unsupported-field
                  :type type-id :field field}))
      (when (record-reserved-fields field)
        (refuse! (str "Message " type-id " field " field
                      " is reserved by defrecord")
                 {:error :hive-domain.emit.records/reserved-field
                  :type type-id :field field})))
    {:id type-id
     :record-sym (symbols type-id)
     :proto-name proto-name
     :required (mapv first required)
     :optional (mapv first optional)
     :nested (into (sorted-map)
                   (keep (fn [[field _ schema]]
                           (when-let [nest (nesting message-ids schema)]
                             [field nest])))
                   entries)
     :doc (str "The " (or proto-name type-id) " product, as a record.")}))

(defn promote-plan
  "Promote: validate and normalize `spec` into a closed RecordPlan.

   `opts` carries `:namespace` (REQUIRED) and `:source-namespace`. Refuses,
   with a typed ex-info, a spec with no message, a record symbol two messages
   would both define, and a field `defrecord` cannot hold."
  [spec opts]
  (let [namespace (:namespace opts)]
    (when-not (symbol? namespace)
      (refuse! (str "promote-plan requires a :namespace symbol, got "
                    (pr-str namespace))
               {:error :hive-domain.emit.records/no-namespace
                :namespace namespace}))
    (let [messages (collect-messages spec)
          _ (when (empty? messages)
              (refuse! "The DomainSpec declares no message to emit a record for"
                       {:error :hive-domain.emit.records/no-messages
                        :domain-id (:domain/id spec)}))
          symbols (record-symbols messages)
          message-ids (set (map first messages))
          records (mapv #(record-entry message-ids symbols %) messages)]
      (doseq [[sym entries] (group-by :record-sym records)]
        (when (or (> (count entries) 1) (reserved-symbols sym))
          (refuse! (str "Record symbol collides: " sym)
                   {:error :hive-domain.emit.records/collision
                    :symbol sym
                    :sites (vec (sort (map :id entries)))})))
      (let [plan (cond-> {:namespace namespace :records records}
                   (:source-namespace opts)
                   (assoc :source-namespace (:source-namespace opts)))]
        (when-not (plan-valid? plan)
          (refuse! (str "Internal error: promoted plan does not validate: "
                        (pr-str (plan-explain plan)))
                   {:error :hive-domain.emit.records/invalid-plan
                    :explain (plan-explain plan)}))
        plan))))

;; -----------------------------------------------------------------------------
;; Pipeline
;; -----------------------------------------------------------------------------

(def ^:private protocol-form
  '(defprotocol DomainMessage
     "A value that knows the DomainSpec type it is a product of."
     (type-id [message] "The DomainSpec type id of this message.")))

(defn- record-form
  [{:keys [record-sym required id]}]
  (list 'defrecord record-sym (mapv (comp symbol name) required)
        'DomainMessage
        (list 'type-id '[_] id)))

(defn- table-form
  [plan]
  (list 'def 'message-records
        "Type id -> the facts of its record: basis, optional and nested fields."
        (into (sorted-map)
              (map (fn [{:keys [id record-sym proto-name required optional nested]}]
                     [id {:record (list 'quote record-sym)
                          :proto proto-name
                          :required required
                          :optional optional
                          :nested nested}]))
              (:records plan))))

(def ^:private constructor-forms
  ['(defmulti ->record
      "The record of DomainSpec type `type` holding the entries of map `m`.

   OPEN: a type this namespace does not know is one `defmethod` away. The
   conversion is shallow; `deep->record` descends into nested messages."
      (fn [type _m] type))
   '(defmethod ->record :default
      [type _m]
      (throw (ex-info (str "No record is registered for type " type)
                      {:error :hive-domain.records/unknown-type
                       :type type})))])

(defn- constructor-method
  [{:keys [id record-sym]}]
  (list 'defmethod '->record id '[_ m]
        (list (symbol (str "map->" record-sym)) 'm)))

(def ^:private conversion-forms
  ['(defn ->map
      "The plain map of `message`, nested records included."
      [message]
      (cond
        (record? message) (into {} (map (fn [[k v]] [k (->map v)])) message)
        (map? message) (into {} (map (fn [[k v]] [k (->map v)])) message)
        (vector? message) (mapv ->map message)
        (set? message) (into #{} (map ->map) message)
        (sequential? message) (map ->map message)
        :else message))
   '(defn deep->record
      "The record of `type` for map `m`, with every nested message a record too."
      [type m]
      (let [nested (get-in message-records [type :nested])
            descend (fn [{:keys [type cardinality]} value]
                      (case cardinality
                        :one (deep->record type value)
                        :many (into (empty value)
                                    (map #(deep->record type %))
                                    value)
                        :map (into {}
                                   (map (fn [[k v]] [k (deep->record type v)]))
                                   value)))]
        (if (map? m)
          (->record type
                    (reduce-kv (fn [acc field nest]
                                 (if (some? (get acc field))
                                   (update acc field #(descend nest %))
                                   acc))
                               (into {} m)
                               nested))
          m)))])

(defn- header
  [plan]
  (str ";; Generated by hive-domain.emit.records. Do not edit.\n"
       ";; Re-run `clojure -M:domain records`.\n"
       "\n"
       "(ns " (:namespace plan) "\n"
       "  \"One record per message, and the table that names them.\n"
       "\n"
       (when-let [source (:source-namespace plan)]
         (str "   Messages of " source ".\n"))
       "   Dependency-free. A record is a map, so the closed schema of its\n"
       "   type validates it unchanged. Required fields are the record basis;\n"
       "   an optional field rides in the extension map, absent when absent.\")\n"))

(defn render-source
  "Source text for the records namespace of `plan`."
  [plan]
  (str (header plan)
       "\n"
       (str/join "\n\n"
                 (map fs/code-str
                      (concat [protocol-form]
                              (map record-form (:records plan))
                              [(table-form plan)]
                              constructor-forms
                              (map constructor-method (:records plan))
                              conversion-forms)))
       "\n"))

(defn render
  "Pipeline: promote `spec` and render its records namespace. Pure; returns
   `{:namespace :records :source}`."
  [spec opts]
  (let [plan (promote-plan spec opts)]
    {:namespace (:namespace plan)
     :records (count (:records plan))
     :source (render-source plan)}))

;; -----------------------------------------------------------------------------
;; Boundary
;; -----------------------------------------------------------------------------

(defn target-namespace
  "Namespace the records are emitted to: `<:namespace>.records` unless the
   module names one under `:records :namespace`."
  [{:keys [config]}]
  (or (get-in config [:records :namespace])
      (symbol (str (:namespace config) ".records"))))

(defn emit!
  "Boundary: read `module`, render its records namespace, write it. Returns
   `{:module :namespace :records :output-file}`."
  ([module] (emit! module {}))
  ([module opts]
   (let [spec (module/read-spec module)
         target-ns (or (:namespace opts) (target-namespace module))
         rendered (render spec {:namespace target-ns
                                :source-namespace (:namespace (:config module))})
         file (io/file (module/output-dir module)
                       (str (fs/namespace-path target-ns) ".cljc"))]
     {:module (:name module)
      :namespace target-ns
      :records (:records rendered)
      :output-file (fs/write-text! file (:source rendered))})))

(m/=> plan-valid? [:=> [:cat :any] :boolean])
(m/=> plan-explain [:=> [:cat :any] [:maybe :map]])
(m/=> collect-messages [:=> [:cat :map] [:sequential :any]])
(m/=> promote-plan [:=> [:cat :map :map] :map])
(m/=> render-source [:=> [:cat :map] :string])
(m/=> render [:=> [:cat :map :map] :map])
(m/=> target-namespace [:=> [:cat :map] :symbol])
(m/=> emit! [:function
             [:=> [:cat :map] :map]
             [:=> [:cat :map :map] :map]])
