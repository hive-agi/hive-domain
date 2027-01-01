(ns hive-domain.core.bounds
  "The integer bounds, and the closed finite encoding, a neutral domain type
   places on the paths a law reads.

   The reader behind `hive-domain.lower.bounds`. `index` is the domain's
   `{type-id neutral-type}`; a `:ref` is followed through it, with a cycle
   guard, and a cycle bounds nothing.

   An `:opaque` part is read off the form it keeps, with the rules the reader
   over Malli forms applied to it: `nat-int?` and `pos-int?` and their keyword
   spellings bound one side, `[:int {...}]` carries its own bounds, and an
   `[:and ...]` is the tighter of its members. That is the whole of the old
   function's vocabulary, so nothing an opaque form can say is lost.

   A name is read here as the domain or Malli defines it. That is wrong under a
   local `:registry`: `hive-domain.own-registry` refuses such a type in `check`
   and every obligation over one that comes without it."
  (:refer-clojure :exclude [resolve])
  (:require [hive-domain.adapter.malli :as adapter]
            [hive-domain.core.type :as t]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private raise
  "The adapter's `raise`, for a member of a kept form."
  adapter/raise)

(def ^:private named
  "Forms that bound an integer by their name alone."
  {:nat-int {:min 0} 'nat-int? {:min 0} nat-int? {:min 0}
   :pos-int {:min 1} 'pos-int? {:min 1} pos-int? {:min 1}})

(defn- properties [form]
  (when (and (vector? form) (map? (second form))) (second form)))

(defn- members-of
  "The members of a form after its head and properties."
  [form]
  (if (properties form) (drop 2 form) (rest form)))

(defn- resolve
  "`type` with its reference followed, itself when `seen` closes a cycle or the
   index does not hold the id."
  [index seen type]
  (if (and (= :ref (:kind type))
           (not (contains? seen (:id type)))
           (contains? index (:id type)))
    (recur index (conj seen (:id type)) (get index (:id type)))
    type))

;; --- reading an opaque form, as the old reader read it ------------------------------

(declare interval-at)

(defn- form-interval
  "The bounds `form` places on an integer, `{}` when it places none. A member
   of an `[:and ...]` is a form again, and may name a type id, so it is raised
   and resolved like any other."
  [index seen form]
  (cond
    (contains? named form) (get named form)
    (and (vector? form) (= :int (first form))) (select-keys (properties form) [:min :max])
    (and (vector? form) (= :and (first form)))
    (reduce (fn [bounds part]
              (let [found (interval-at index seen (raise part))]
                (cond-> bounds
                  (or (:min bounds) (:min found))
                  (assoc :min (reduce max (keep :min [bounds found])))
                  (or (:max bounds) (:max found))
                  (assoc :max (reduce min (keep :max [bounds found]))))))
            {}
            (members-of form))
    :else {}))

(defn- entry-of
  "The `[key value]` entry of a kept map form naming `key`. An entry that is a
   type id alone is the field of that name and of that type. Nil when several
   entries name `key`: the form does not say which one holds."
  [form key]
  (let [entries (map #(if (qualified-keyword? %) [% %] %) (members-of form))
        [found & more] (filter #(and (vector? %) (= key (first %))) entries)]
    (when-not more found)))

;; --- walking the neutral type ------------------------------------------------------

(defn- field
  "The field of `record` named `key`."
  [record key]
  (some (fn [candidate] (when (= key (:key candidate)) candidate)) (:fields record)))

(defn- type-at
  "The neutral type at `keys` below `type`, or nil. An `:opaque` part is
   descended through the form it keeps, as the old reader descended a form."
  [index seen type keys]
  (let [type (resolve index seen type)]
    (cond
      (empty? keys) type
      (= :record (:kind type))
      (when-let [found (field type (first keys))] (recur index seen (:type found) (rest keys)))
      (= :opaque (:kind type))
      (let [form (:form type)]
        (cond
          (and (vector? form) (= :map (first form)))
          (when-let [entry (entry-of form (first keys))]
            (when (= 2 (count entry))
              (recur index seen (raise (peek entry)) (rest keys))))
          (and (vector? form) (= :and (first form)))
          (recur index seen (raise (first (members-of form))) keys)
          :else nil))
      :else nil)))

(defn- interval-at
  "The bounds `type` places, `{}` when none."
  [index seen type]
  (let [type (resolve index seen type)]
    (cond
      (= :int (:kind type)) (select-keys type [:min :max])
      (= :opaque (:kind type)) (form-interval index seen (:form type))
      :else {})))

(defn interval
  "The bounds the neutral `type` places on an integer, `{}` when it places none."
  [index type]
  (interval-at index #{} type))

(defn- root
  "The neutral type a parameter's `type-id` names. A value that is no id of the
   index is a form a caller wrote inline, so it is raised."
  [index type-id]
  (or (get index type-id) (raise type-id)))

(defn of-paths
  "Path -> bounds for every one of `paths` the types bound.

   `paths` are `[parameter & keys]`; `params` names each parameter's type id.
   The id may also be a form written inline."
  [index params paths]
  (into {}
        (keep (fn [[parameter & keys :as path]]
                (when-let [type-id (get params parameter)]
                  (let [found (interval-at index #{} (type-at index #{} (root index type-id) keys))]
                    (when (seq found) [path found])))))
        paths))

;; --- the closed finite encodings ---------------------------------------------------

(defn- form-members
  "The members a kept form encodes in order, nil when it is no closed finite
   form."
  [form]
  (cond
    (contains? #{:boolean 'boolean? boolean?} form) [false true]
    (and (vector? form) (= :enum (first form)))
    (let [found (vec (members-of form))]
      (when (and (seq found) (apply distinct? found)) found))
    :else nil))

(defn- members-at
  [index seen type]
  (let [type (resolve index seen type)]
    (cond
      (= :bool (:kind type)) [false true]
      (= :enum (:kind type)) (let [found (vec (:members type))]
                               (when (and (seq found) (apply distinct? found)) found))
      (= :opaque (:kind type)) (form-members (:form type))
      :else nil)))

(defn members
  "The members of the closed finite `type` in encoding order: an enum's in
   declaration order, `[false true]` for a boolean. Nil for any other type."
  [index type]
  (members-at index #{} type))

(defn encodings
  "Path -> members (see `members`) for every one of `paths` whose type is a
   closed enum or a boolean."
  [index params paths]
  (into {}
        (keep (fn [[parameter & keys :as path]]
                (when-let [type-id (get params parameter)]
                  (when-let [found (members-at index #{} (type-at index #{} (root index type-id) keys))]
                    [path found]))))
        paths))

(defn- integral?
  "True when every value of `type` is an integer. A kept form is one when it is
   a named integer form, `[:int ...]`, an enum of integers, or an `[:and ...]`
   with such a member."
  [index type]
  (let [{:keys [kind form]} (resolve index #{} type)]
    (case kind
      :int true
      :opaque (if (vector? form)
                (case (first form)
                  :int true
                  :enum (every? integer? (members-of form))
                  :and (boolean (some #(integral? index (raise %)) (members-of form)))
                  false)
                (or (contains? #{'int? int?} form) (contains? named form)))
      false)))

(defn- required-below
  "The type of the field `key` every value of `type` has, or nil: `type` has no
   such field, or the field is optional. The default entry of a Malli map is no
   field: it types the keys that no other entry names."
  [index type key]
  (let [{:keys [kind form] :as type} (resolve index #{} type)]
    (case (when (not= :malli.core/default key) kind)
      :record (let [found (field type key)]
                (when-not (= :optional (:presence found)) (:type found)))
      :opaque (when (vector? form)
                (case (first form)
                  :map (let [entry (entry-of form key)]
                         (when (= 2 (count entry)) (raise (peek entry))))
                  :and (recur index (raise (first (members-of form))) key)
                  nil))
      nil)))

(defn type-below
  "The type every value of the parameter's type has at the path `[parameter &
   keys]`, or nil when the parameter has no type or a value may have nothing
   there."
  [index params [parameter & keys]]
  (when-let [type-id (get params parameter)]
    (reduce (fn [type key] (or (required-below index type key) (reduced nil)))
            (root index type-id) keys)))

(defn element-below
  "The type of the elements of the vector every value has at `path`, or nil.
   `params` and `path` are read as by `type-below`."
  [index params path]
  (let [{:keys [kind element]} (resolve index #{} (type-below index params path))]
    (when (= :list kind) element)))

(defn unfaithful-paths
  "The `paths` an integer does not stand for. A path is faithful when `params`
   types its parameter, every value of that type has something there, and it is
   an integer or the path is one of `encodings` (path -> members), the table
   the law is lowered with. A float, an `:any`, an optional or undeclared
   field, a parameter without a type and an enum outside `encodings` are not:
   a theorem about the integers says less than the law about them."
  [index params encodings paths]
  (into []
        (remove (fn [path]
                  (when-let [found (type-below index params path)]
                    (or (contains? encodings path) (integral? index found)))))
        paths))
