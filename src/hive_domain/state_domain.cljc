(ns hive-domain.state-domain
  "Derive finite machine state domains from named Malli type schemas."
  (:require [hive-domain.values :as finite]
            [malli.core :as m]
            [hive-domain.adapter.malli :as adapter]
            [hive-domain.core.type :as t]
            [hive-domain.core.state-domain :as neutral-state]
            [hive-domain.core.values :as neutral-values]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- type-schema
  "The schema of a type written as `{:schema form}` or as the bare form."
  [definition]
  (if (and (map? definition) (contains? definition :schema))
    (:schema definition)
    definition))

(defn- composite? [form kind]
  (and (vector? form) (= kind (first form))))

(defn- split-children
  "[head children] of a :map or :multi form; head keeps the options map."
  [form]
  (let [n (if (map? (second form)) 2 1)]
    [(subvec form 0 n) (drop n form)]))

(defn- map-entry
  "One :map child as {:field :options :schema}; :options is nil when absent. A
   bare keyword child `k` is Malli's field `k` whose schema is the type `k`."
  [entry]
  (if (keyword? entry)
    {:field entry :schema entry}
    (let [[field maybe-options maybe-schema] entry]
      (if (and (= 3 (count entry)) (map? maybe-options))
        {:field field :options maybe-options :schema maybe-schema}
        {:field field :schema maybe-options}))))

(defn- entry-form [{:keys [field options schema]}]
  (if options [field options schema] [field schema]))

(defn- map-entries [form]
  (when (composite? form :map)
    (map map-entry (second (split-children form)))))

(declare resolve-form)

(defn- resolve-children [form f]
  (let [[head children] (split-children form)]
    (into head (map f) children)))

(defn- resolve-map [domain form seen]
  (resolve-children form #(entry-form (update (map-entry %) :schema resolve-form domain seen))))

(defn- resolve-branch [domain seen entry]
  (if (and (vector? entry) (= 2 (count entry)))
    [(first entry) (resolve-form (second entry) domain seen)]
    entry))

(defn- named-type? [domain form]
  (and (keyword? form) (contains? (:types domain) form)))

(defn- resolve-form
  "`form` with named types resolved at the root and in map and multi children."
  [form domain seen]
  (cond
    (and (named-type? domain form) (not (contains? seen form)))
    (resolve-form (type-schema (get-in domain [:types form])) domain (conj seen form))
    (composite? form :map) (resolve-map domain form seen)
    (composite? form :multi) (resolve-children form (partial resolve-branch domain seen))
    :else form))

(defn resolve-state-schema
  "The schema of state type `state` in `domain`, its named types resolved at
   the root and in map and multi children: the form `finite-domain` derives
   from, and the form a lowering that cannot read a domain reference reads."
  [domain state]
  (resolve-form (type-schema (get-in domain [:types state])) domain #{}))

(defn- unsupported-field
  "First top-level state field whose own schema `finite/values` refuses."
  [schema]
  (some (fn [{:keys [field schema]}]
          (let [result (finite/values schema)]
            (cond
              (map? result) field
              (composite? schema :map) (unsupported-field schema)
              :else nil)))
        (map-entries schema)))

(defn- refusal [schema {:keys [reason] :as refused}]
  (let [field (unsupported-field schema)]
    (cond-> (merge {:status :unsupported :reason reason :schema (:schema refused)}
                   (select-keys refused [:limit :size]))
      field (assoc :field field))))

(defn- legacy-path
  "The old, form-reading derivation, kept unchanged for a raised state type
   the neutral reader does not read whole."
  [schema]
  (let [values (finite/values schema)]
    (if (map? values)
      (refusal schema values)
      {:status :derived :values values})))

(defn- index-of
  "`{type-id neutral-type}` of a domain's types."
  [domain]
  (into {} (map (fn [[type-id definition]] [type-id (adapter/raise (type-schema definition))]))
        (:types domain)))

(defn- keep-whole?
  [type]
  (or (seq (t/opaque-parts type))
      (seq (neutral-values/sums-in type))
      (seq (neutral-values/bare-open-records type))))

(defn- lowered
  "`answer` with its refused neutral type under `:schema` lowered back to the
   Malli form a report shows."
  [answer]
  (if-let [type (:schema answer)]
    (assoc answer :schema (adapter/lower type))
    answer))

(defn finite-domain
  "Derive a finite value vector for state type `state` in `domain`.

   Returns `{:status :derived :values [...]}` on success. Unsupported or
   unbounded schemas and domains over `finite/enumeration-limit` return an
   explicit `{:status :unsupported :reason ...}` refusal; `:field` identifies a
   state field when that field is the cause.

   The state type is raised to the neutral type and read by
   `hive-domain.core.state-domain`; a type it does not read whole keeps the
   form-reading path. A type may be `{:schema form}` or the bare form; one that
   `domain` does not have is refused as `:unknown-type`."
  [domain state]
  (if-not (contains? (:types domain) state)
    {:status :unsupported :reason :unknown-type :type state}
    (let [schema (resolve-state-schema domain state)
          raised (adapter/raise schema)]
      (if (keep-whole? raised)
        (legacy-path schema)
        (lowered (neutral-state/finite-domain (index-of domain) raised))))))

(m/=> resolve-state-schema [:=> [:cat :map :qualified-keyword] :any])
(m/=> finite-domain [:=> [:cat :map :qualified-keyword] :map])
