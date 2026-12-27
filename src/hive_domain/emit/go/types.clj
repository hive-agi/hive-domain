(ns hive-domain.emit.go.types
  "The record model the Go core emitter reads: a closed record of scalar
   fields, each an int with both bounds, a boolean, or a reference to an enum
   type declared on its own.

   Reads the neutral types of `hive-domain.adapter.malli/types-of`, so it
   depends on the declaration's meaning, not on Malli forms. Anything else is
   refused by name with `refuse!`: a refusal is data, never a partial file."
  (:require [hive-domain.emit.go.names :as names]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def int64-min Long/MIN_VALUE)
(def int64-max Long/MAX_VALUE)

(defn refuse!
  "Throw the refusal `reason` with `context`: `{:status :unsupported :reason
   reason ...}` as `ex-data`, the shape every hive-domain emitter answers."
  [reason context]
  (throw (ex-info (str "Cannot emit Go: " reason)
                  (assoc context :status :unsupported :reason reason
                         :emitter :go/core))))

(defn int64?
  "True when the integer `n` fits a Go int64."
  [n]
  (and (integer? n) (<= int64-min n int64-max)))

(defmulti field-kind
  "The Go model of one neutral field type, dispatched on its `:kind`:
   `{:kind :int :min :max}`, `{:kind :bool}` or `{:kind :enum :enum-id
   :members}`. `types` is the `{type-id neutral-type}` map a reference is
   resolved in; `context` names the record and field for a refusal."
  (fn [type _types _context] (:kind type)))

(defmethod field-kind :int [{:keys [min max]} _ context]
  (when-not (and (int64? min) (int64? max))
    (refuse! :go/unbounded-int (assoc context :min min :max max)))
  (when (< max min)
    (refuse! :go/empty-int-range (assoc context :min min :max max)))
  {:kind :int :min min :max max})

(defmethod field-kind :bool [_ _ _]
  {:kind :bool})

(defmethod field-kind :ref [{:keys [id]} types context]
  (let [target (get types id)]
    (when-not (= :enum (:kind target))
      (refuse! :go/reference-to-non-enum (assoc context :type id :kind (:kind target))))
    (when-not (every? simple-keyword? (:members target))
      (refuse! :go/enum-members-not-keywords (assoc context :type id)))
    {:kind :enum :enum-id id :members (vec (:members target))}))

(defmethod field-kind :enum [_ _ context]
  (refuse! :go/inline-enum context))

(defmethod field-kind :default [type _ context]
  (refuse! :go/unsupported-field-type (assoc context :kind (:kind type))))

(defn- field-model
  "One field of a record: its key, Go name and kind."
  [types type-id {:keys [key type presence]}]
  (let [context {:type type-id :field key}]
    (when-not (= :required presence)
      (refuse! :go/optional-field (assoc context :presence presence)))
    (when-not (simple-keyword? key)
      (refuse! :go/field-key-not-a-keyword context))
    (merge {:key key :go-name (names/exported key)}
           (field-kind type types context))))

(defn record-model
  "The Go model of the record type `type-id`: `{:type-id :go-name :fields
   [{:key :go-name :kind ...}]}`, fields in declaration order. Refuses a type
   that is not a closed record of scalar fields."
  [types type-id]
  (let [{:keys [kind closed fields]} (get types type-id)
        context {:type type-id}]
    (when-not (= :record kind)
      (refuse! :go/state-or-input-not-a-record (assoc context :kind kind)))
    (when-not closed
      (refuse! :go/open-record context))
    (when (empty? fields)
      (refuse! :go/empty-record context))
    (let [model {:type-id type-id :go-name (names/exported type-id)
                 :fields (mapv #(field-model types type-id %) fields)}]
      (when-let [twins (seq (names/collisions (concat (map :go-name (:fields model))
                                                      names/record-methods)))]
        (refuse! :go/field-name-collision (assoc context :names (vec twins))))
      (when-let [twins (seq (names/collisions
                             (map (comp names/parameter-name :go-name) (:fields model))))]
        (refuse! :go/parameter-name-collision (assoc context :names (vec twins))))
      model)))

(defn field
  "The field model of `key` in `record`, or nil."
  [record key]
  (some #(when (= key (:key %)) %) (:fields record)))

(defn enums
  "Every enum the records reference, `{enum-id members}`, sorted by id."
  [records]
  (into (sorted-map)
        (for [record records
              {:keys [kind enum-id members]} (:fields record)
              :when (= :enum kind)]
          [enum-id members])))
