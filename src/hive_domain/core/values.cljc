(ns hive-domain.core.values
  "Enumerate the values a finite neutral type admits.

   The reader behind `hive-domain.values`: it takes a `hive-domain.core.type`
   value apart by its `:kind`, so nothing here knows Malli. A refusal names the
   reason by keyword and keeps the neutral `type` it refused under `:schema`,
   and the schema type the reader over Malli forms named under `:schema-type`.

   Enums, booleans, bounded integers, bounded vectors and closed finite records
   enumerate. An unsupported or unbounded kind is refused rather than
   approximated, and nothing past `enumeration-limit` is built.

   Three things are outside what this reads, and `outside` names them: an
   `:opaque` part, a record's `:sums`, and a bare open record (`:map` in a type
   position), which the old reader took apart as if it had an entry list and
   threw on."
  (:require [hive-domain.core.type :as t]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def enumeration-limit
  "Most values any finite enumeration may produce; past it the enumeration refuses."
  10000)

(defn- refuse [reason detail]
  (merge {:status :unsupported :reason reason} detail))

(def ^:private product
  "Multiplication of sizes that cannot overflow before a size is compared
   with the limit: arbitrary precision on the JVM; ClojureScript numbers are
   doubles, which grow past the limit without wrapping."
  #?(:clj *' :cljs *))

(defn- span
  "How many integers `lo`..`hi` holds, without overflow (see `product`)."
  [lo hi]
  #?(:clj (inc' (-' hi lo)) :cljs (inc (- hi lo))))

(defn- cartesian [choices]
  (reduce (fn [rows values]
            (for [row rows value values] (conj row value)))
          [[]] choices))

(declare values-of)

(defn- within-limit
  "{:values (build)} when `size` is at most the enumeration limit, else a
   refusal naming `type`; `build` runs only under the limit."
  [size type build]
  (if (> size enumeration-limit)
    (refuse :enumeration-limit {:limit enumeration-limit :size size :schema type})
    {:values (build)}))

(defn- field-values
  "`{:key :optional? :values}` for one field, or its refusal."
  [{:keys [key presence type]}]
  (let [result (values-of type)]
    (if (:status result)
      result
      {:key key :optional? (= :optional presence) :values (:values result)})))

(defn- record-rows [fields]
  (mapv (fn [row] (zipmap (map :key fields) row))
        (cartesian (mapv :values fields))))

(defn- parts-in
  "Everything directly inside `type`: its part types, the sums it holds, and
   what its fields keep."
  [type]
  (case (:kind type)
    :record (concat (mapcat (fn [field] (cond-> [(:type field)]
                                         (contains? field :opaque) (conj (:opaque field))))
                            (:fields type))
                    (:sums type))
    :list [(:element type)]
    :map [(:key type) (:value type)]
    []))

(defn- refs-in
  "Every `:ref` inside `type`, itself included."
  [type]
  (filter #(= :ref (:kind %)) (tree-seq map? parts-in type)))

(defn- record-values
  "The rows of a closed record of finite fields. An open record, or one with
   an optional field, enumerates no row.

   A record holding a reference is refused whole as `:invalid-schema`: the
   reader over Malli forms parsed the form with `m/schema` before reading it,
   and a bare keyword naming no registered schema makes that parse throw for
   the whole form."
  [{:keys [fields closed] :as type}]
  (let [entries (mapv field-values fields)
        refusal (first (filter :status entries))]
    (cond
      (seq (refs-in type)) (refuse :invalid-schema {:schema type})
      (not closed) (refuse :open-map {:schema type})
      refusal refusal
      (some :optional? entries) (refuse :optional-map-field {:schema type})
      :else (within-limit (transduce (map (comp count :values)) product 1 entries)
                          type #(record-rows entries)))))

(defn- int-values
  "The integers of an inclusive range. Either side absent, or the range
   inverted, enumerates nothing."
  [{:keys [min max] :as type}]
  (if (and (integer? min) (integer? max) (<= min max))
    (within-limit (span min max) type #(vec (range min (inc max))))
    (refuse :unbounded-integer {:schema type :requires [:min :max]})))

(defn- enum-values
  "The members of an enum, in declaration order."
  [{:keys [members] :as type}]
  (within-limit (count members) type #(vec members)))

(defn- string-values
  "A string is never finite: refused for being unbounded when it states no
   pattern, and for the pattern when it states one."
  [{:keys [pattern] :as type}]
  (if (nil? pattern)
    (refuse :unbounded-string {:schema type})
    (refuse :unsupported-schema {:schema type :schema-type :re})))

(defn- ref-values
  "A reference names a type the enumeration cannot follow on its own; the
   reader over Malli forms saw a keyword it had no registered schema for."
  [{:keys [id] :as type}]
  (refuse :invalid-schema {:schema id}))

(def ^:private unsupported-heads
  "Kind -> the schema type the reader over Malli forms named in its refusal."
  {:map :map-of
   :float :or
   :bytes 'bytes?
   :list :vector
   :sum :and})

(defn- refused-type
  "The schema type of the refused `type`: the head of the form for an
   `:opaque` kept form, else the kind's own."
  [{:keys [kind] :as type}]
  (if (= :opaque kind)
    (let [form (:form type)] (if (vector? form) (first form) form))
    (get unsupported-heads kind kind)))

(defn- unsupported
  [{:keys [kind] :as type}]
  (refuse :unsupported-schema {:schema type :schema-type (refused-type type)}))

(defn- list-size
  "Sum n^k for lo <= k <= hi. Stop at a lower bound once over budget."
  [n lo hi]
  (loop [k 0 width 1 total 0]
    (cond
      (> k hi) total
      (> width enumeration-limit) width
      (> total enumeration-limit) total
      :else (recur (inc k) (* width n) (if (< k lo) total (+ total width))))))

(defn- vectors-of-lengths [elements lo hi]
  (let [extend (fn [rows] (vec (for [row rows x elements] (conj row x))))]
    (into [] cat (drop lo (take (inc hi) (iterate extend [[]]))))))

(defn- list-values
  "Enumerate bounded vectors of finite scalars. Bound the width of a
   single row too, even for a singleton alphabet. Share vector prefixes."
  [{:keys [element] lo :min hi :max :or {lo 0} :as type}]
  (if (and (integer? lo) (integer? hi) (<= 0 lo hi)
           (#{:bool :enum :int} (:kind element)))
    (let [{:keys [values] :as found} (values-of element)]
      (cond
        (= :enumeration-limit (:reason found)) found
        (or (:status found) (some coll? values)) (unsupported type)
        :else (within-limit (if (> hi enumeration-limit) hi (list-size (count values) lo hi))
                            type #(vectors-of-lengths values lo hi))))
    (unsupported type)))

(def ^:private value-readers
  "Kind -> (fn [type]) answering {:values ...} or a refusal."
  {:enum enum-values
   :bool (constantly {:values [false true]})
   :int int-values
   :string string-values
   :any (fn [type] (refuse :unbounded-any {:schema type}))
   :ref ref-values
   :record record-values
   :list list-values})

(defn values-of
  "`{:values [...]}` of the values the neutral `type` admits, or
   `{:status :unsupported :reason ...}` carrying `type` under `:schema`.

   A type `outside` names is still read here, but only of the parts the
   enumeration knows."
  [type]
  ((get value-readers (:kind type) unsupported) type))

;; --- what the enumeration does not read -----------------------------------------------

(defn- straight
  "`type` and the types straight below it, depth first."
  [type]
  (tree-seq map? parts-in type))

(defn opaque-parts-in
  "Every `:opaque` inside `type`, itself included."
  [type]
  (filterv #(= :opaque (:kind %)) (straight type)))

(defn sums-in
  "Every sum held by `type`, itself included. A sum states which fields may
   stand together; the enumeration does not read it, so a record holding one
   enumerates rows that ignore it."
  [type]
  (filterv #(= :sum (:kind %)) (straight type)))

(defn bare-open-records
  "Every open record of no field inside `type`, itself included. `hive-domain.values`
   read `:map` in a type position as an open record and then took it apart as
   one, which needs an entry list and throws on the bare keyword."
  [type]
  (filterv (fn [{:keys [kind fields closed]}]
             (and (= :record kind) (not closed) (empty? fields)))
           (straight type)))

(defn outside
  "The `[kind parts]` pairs of what the enumeration does not read in `type`:
   `:opaque`, `:sum`, `:bare-open-record`. Empty when it reads all of it."
  [type]
  (into []
        (keep (fn [[kind parts]] (when (seq parts) [kind parts])))
        [[:opaque (opaque-parts-in type)]
         [:sum (sums-in type)]
         [:bare-open-record (bare-open-records type)]]))

(defn readable?
  "True when the enumeration interprets all of `type`."
  [type]
  (empty? (outside type)))

(defn keep-whole?
  "True when `type` must keep the old, form-reading path: `t/opaque-parts`
   alone is not enough, since the two other shapes are read but not read the
   way the old path read them either."
  [type]
  (not (readable? type)))
