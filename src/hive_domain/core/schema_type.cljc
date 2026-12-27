(ns hive-domain.core.schema-type
  "The small expression-type lattice `hive-domain.check-machine` types the
   expressions of a machine against, read off a neutral type.

   A kind of the algebra maps to one of `:int`, `:boolean`, `:enum`, `:record`
   or `:any`. A record's `:fields` map each field to the *Malli form* of the
   field's type, because the caller hands those back to `m/schema` and to this
   same reader; `lower` is the caller's `hive-domain.adapter.malli/lower`, so
   nothing here requires Malli.

   An `:opaque` part is read off the form it keeps, the way the reader over
   Malli forms read it: an enum of integers or booleans is that kind, an enum
   of keywords is an enum, a map is a record, anything else is `:any`. A record
   holding a sum is `:any`: the form of such a record is an `[:and ...]`, and
   the reader over forms only ever looked at a leading `:map`.

   A reference is followed through the type index, with a cycle guard; a cycle
   reads as `:any`, as the form reader read an unresolvable reference."
  (:refer-clojure :exclude [resolve])
  (:require [hive-domain.core.type :as t]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def any-type {:kind :any})

(defn- resolve
  "`type` with its reference followed through `index`, itself when `seen`
   closes a cycle or the index does not hold the id."
  [index seen type]
  (if (and (= :ref (:kind type))
           (not (contains? seen (:id type)))
           (contains? index (:id type)))
    (resolve index (conj seen (:id type)) (get index (:id type)))
    type))

(def ^:private integer-forms
  #{:int 'int? int? :nat-int 'nat-int? nat-int? :pos-int 'pos-int? pos-int?})

(defn- children
  "The members of a Malli vector form, after its head and properties."
  [form]
  (subvec (vec form) (if (map? (second form)) 2 1)))

(defn- field-forms
  "`{field form}` of a Malli `:map` form, each entry's value as written. A bare
   keyword child `k` is Malli's field `k` whose schema is the type `k`, so its
   form is `k` itself."
  [form]
  (into {}
        (map (fn [entry] (if (keyword? entry) [entry entry] [(first entry) (peek entry)])))
        (children form)))

(defn- member-kind
  [members]
  (cond
    (every? keyword? members) {:kind :enum :members (set members)}
    (every? integer? members) {:kind :int}
    (every? boolean? members) {:kind :boolean}
    :else any-type))

(defn- opaque-kind
  "The expression type of an `:opaque` part, read off the form it keeps."
  [kept]
  (let [form (:form kept)
        head (when (vector? form) (first form))]
    (cond
      (or (contains? integer-forms form) (= :int head)) {:kind :int}
      (contains? #{:boolean 'boolean? boolean?} form) {:kind :boolean}
      (= :enum head) (member-kind (children form))
      (= :map head) {:kind :record :fields (field-forms form)}
      :else any-type)))

(defn- field-types
  "`{field form}` of a record: each field's own lowered form, a reference kept
   as the keyword it names, as the reader over Malli forms kept it."
  [lower {:keys [fields]}]
  (into {} (map (fn [{:keys [key type]}] [key (lower type)])) fields))

(defn expression-type
  "The expression type the neutral `type` denotes: `{:kind k ...}`.

   `lower` is the adapter's `lower`, applied to each field type of a record.
   `seen` holds the reference ids already followed."
  [index seen lower type]
  (let [type (resolve index seen type)]
    (case (:kind type)
      :int {:kind :int}
      :bool {:kind :boolean}
      :enum (member-kind (:members type))
      :record (if (seq (:sums type))
                any-type
                {:kind :record :fields (field-types lower type)})
      :opaque (opaque-kind type)
      any-type)))
