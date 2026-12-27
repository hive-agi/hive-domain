(ns hive-domain.emit.web.types
  "The record model the web core emitters read: a closed record of scalar
   fields, each an int with both bounds, a boolean, or a reference to an enum
   type declared on its own. A record with no field is legal: it is the input
   of a transition that reads none.

   Integers are bounded by the SAFE range of an IEEE 754 double, not by int64:
   TypeScript numbers, Elm Ints and ClojureScript numbers are doubles, and only
   inside that range is `+ - *` exact and every value distinct."
  (:require [hive-domain.emit.web.names :as names]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def safe-max
  "Number.MAX_SAFE_INTEGER."
  9007199254740991)

(def safe-min
  "Number.MIN_SAFE_INTEGER."
  -9007199254740991)

(defn refuse!
  "Throw the refusal `reason` with `context`: `{:status :unsupported :reason
   reason ...}` as `ex-data`, the shape every hive-domain emitter answers."
  [reason context]
  (throw (ex-info (str "Cannot emit a web core: " reason)
                  (assoc context :status :unsupported :reason reason :emitter :web/core))))

(defn safe-int?
  "True when the integer `n` is exactly representable, with its neighbours, in
   a double."
  [n]
  (and (integer? n) (<= safe-min n safe-max)))

(defmulti field-kind
  "The model of one neutral field type, dispatched on its `:kind`: `{:kind :int
   :min :max}`, `{:kind :bool}` or `{:kind :enum :enum-id :enum-name :members}`."
  (fn [type _types _context] (:kind type)))

(defmethod field-kind :int [{:keys [min max]} _ context]
  (let [bounds (assoc context :min min :max max)]
    (when-not (and min max)
      (refuse! :web/unbounded-int bounds))
    (when-not (and (safe-int? min) (safe-int? max))
      (refuse! :web/unsafe-int-range bounds))
    (when (< max min)
      (refuse! :web/empty-int-range bounds))
    {:kind :int :min min :max max}))

(defmethod field-kind :bool [_ _ _]
  {:kind :bool})

(defmethod field-kind :ref [{:keys [id]} types context]
  (let [target (get types id)]
    (when-not (= :enum (:kind target))
      (refuse! :web/reference-to-non-enum (assoc context :type id :kind (:kind target))))
    (when-not (every? simple-keyword? (:members target))
      (refuse! :web/enum-members-not-keywords (assoc context :type id)))
    {:kind :enum :enum-id id :enum-name (names/pascal id) :members (vec (:members target))}))

(defmethod field-kind :enum [_ _ context]
  (refuse! :web/inline-enum context))

(defmethod field-kind :default [type _ context]
  (refuse! :web/unsupported-field-type (assoc context :kind (:kind type))))

(defn- field-model [types type-id {:keys [key type presence]}]
  (let [context {:type type-id :field key}]
    (when-not (= :required presence)
      (refuse! :web/optional-field (assoc context :presence presence)))
    (when-not (simple-keyword? key)
      (refuse! :web/field-key-not-a-keyword context))
    (merge {:key key :name (names/camel key)} (field-kind type types context))))

(defn record-model
  "The model of the record type `type-id`: `{:type-id :type-name :fields [{:key
   :name :kind ...}]}`, fields in declaration order. Refuses a type that is not
   a closed record of scalar fields, a record held to a sum, and two fields
   with one camel case name: that is refused for every target, since a record
   crosses from one to another."
  [types type-id]
  (let [{:keys [kind closed fields sums]} (get types type-id)
        context {:type type-id}]
    (when-not (= :record kind)
      (refuse! :web/state-or-input-not-a-record (assoc context :kind kind)))
    (when-not closed
      (refuse! :web/open-record context))
    (when (seq sums)
      (refuse! :web/record-with-a-sum (assoc context :sums sums)))
    (let [model {:type-id type-id :type-name (names/pascal type-id)
                 :fields (mapv #(field-model types type-id %) fields)}]
      (when-let [twins (seq (names/collisions (map :name (:fields model))))]
        (refuse! :web/field-name-collision (assoc context :names (vec twins))))
      model)))

(defn field
  "The field model of `key` in `record`, or nil."
  [record key]
  (some #(when (= key (:key %)) %) (:fields record)))

(defn value?
  "True when `x` is a value of the field model `field`."
  [{:keys [kind min max members]} x]
  (case kind
    :int (and (integer? x) (<= min x max))
    :bool (boolean? x)
    :enum (boolean (some #{x} members))))

(defn record-value?
  "True when `x` is a map holding exactly the fields of `record`, each a value
   of its type."
  [{:keys [fields]} x]
  (and (map? x)
       (= (set (map :key fields)) (set (keys x)))
       (every? #(value? % (get x (:key %))) fields)))

(defn enums
  "Every enum the records reference, `{enum-id members}`, sorted by id."
  [records]
  (into (sorted-map)
        (for [record records
              {:keys [kind enum-id members]} (:fields record)
              :when (= :enum kind)]
          [enum-id members])))
