(ns hive-domain.core.state-domain
  "Derive a finite machine state domain from a neutral type.

   The reader behind `hive-domain.state-domain`. A state type names other
   types (`:ref`), so the reader takes a type index, `{type-id neutral-type}`,
   and follows the references itself, with a cycle guard. A field whose own
   enumeration refuses names the field.

   Nothing here knows Malli."
  (:require [hive-domain.core.values :as values]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(declare resolve-type)

(defn- resolve-field
  [{:keys [key] :as field} index seen]
  (assoc field :type (resolve-type (:type field) index seen)))

(defn- resolve-type
  "`type` with its references followed, in the type itself and in the fields
   of a record. A reference already being followed is left as it stands."
  [type index seen]
  (case (:kind type)
    :ref (let [id (:id type)]
           (if (or (contains? seen id) (not (contains? index id)))
             type
             (resolve-type (get index id) index (conj seen id))))
    :record (update type :fields #(mapv (fn [field] (resolve-field field index seen)) %))
    type))

(defn- unsupported-field
  "First top-level state field whose own enumeration refuses, depth first
   into nested records."
  [type]
  (some (fn [{:keys [key type]}]
          (let [result (values/values-of type)]
            (cond
              (:status result) key
              (= :record (:kind type)) (unsupported-field type)
              :else nil)))
        (:fields type)))

(defn- refusal
  "The refusal of `values-of`, naming with `:field` the state field at fault."
  [type refused]
  (let [field (unsupported-field type)]
    (cond-> (merge {:status :unsupported :reason (:reason refused) :schema (:schema refused)}
                   (select-keys refused [:limit :size]))
      (some? field) (assoc :field field))))

(defn finite-domain
  "`{:status :derived :values [...]}` of the values the neutral state `type`
   admits, else `{:status :unsupported :reason ...}`, with `:field` naming the
   state field at fault when one is.

   `index` is the domain's `{type-id neutral-type}`."
  [index type]
  (let [resolved (resolve-type type index #{})
        answer (values/values-of resolved)]
    (if (:status answer)
      (refusal resolved answer)
      {:status :derived :values (:values answer)})))
