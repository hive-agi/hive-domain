(ns hive-domain.core.type
  "The declared, language-neutral type algebra of a DomainSpec.

   A neutral type is plain data: a map with a `:kind` and exactly the parts
   that kind declares. Nothing here knows Malli, Typed Clojure, Go or any other
   target. Each of those is an adapter over this algebra: it lowers a neutral
   type into its own form and, where it can, raises its own form back.

     :record  `:fields`, a vector in declaration order of
              `{:key keyword :type type :presence :required|:optional}`, and
              `:closed`, true when no other key is admitted. `:sums`, when
              present, holds the record's sums.
     :sum     `:variants`, a vector of field keys in declaration order, and
              `:presence`: `:required` when exactly one variant is present,
              `:optional` when at most one is. This is how a oneof is carried.
              A sum stands only in the `:sums` of a record, and its variants
              name `:optional` fields of that record, each in one sum only.
     :enum    `:members`, a vector of keywords in declaration order.
     :int     an integer, with an optional inclusive `:min` and `:max`.
     :float   a floating point number.
     :bool    true or false.
     :string  text, with an optional `:min` and `:max` length and a `:pattern`
              (the source text of a regular expression).
     :bytes   a byte sequence.
     :list    a sequence whose items have the type `:element`, with an
              optional inclusive `:min` and `:max` count of items.
     :map     a dictionary from the type `:key` to the type `:value`, with an
              optional inclusive `:min` and `:max` count of entries.
     :ref     the type the qualified keyword `:id` names.
     :any     every value.
     :opaque  a `:form` of the adapter named by the keyword `:adapter` that
              could not be raised, kept verbatim so nothing is lost. A field
              may carry one under `:opaque` for what an adapter attached to the
              entry itself.

   The algebra is closed and canonical: a kind admits no other key, an absent
   part is left out rather than set to nil, an empty `:sums` is left out, and
   an `:optional` sum has at least two variants (one optional variant alone is
   just an optional field). `type?` holds exactly for these values, so an
   adapter that round-trips them loses nothing.

   An adapter may refuse a kind it cannot lower, and must refuse rather than
   approximate: an `:opaque` type of another adapter is the first such case.

   Pure data and calculations only."
  (:refer-clojure :exclude [bytes float int list map ref]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def kinds
  "Every kind of the algebra."
  #{:record :sum :enum :int :float :bool :string :bytes :list :map :ref :any
    :opaque})

(def presences
  "How a field, or a sum, may be absent: never, or freely."
  #{:required :optional})

;; --- constructors ------------------------------------------------------------

(defn any
  "The type of every value."
  []
  {:kind :any})

(defn bool
  "The type of true and false."
  []
  {:kind :bool})

(defn float
  "The type of a floating point number."
  []
  {:kind :float})

(defn bytes
  "The type of a byte sequence."
  []
  {:kind :bytes})

(defn int
  "The type of an integer; `bounds` may hold an inclusive `:min` and `:max`."
  ([] (int nil))
  ([bounds] (merge {:kind :int} bounds)))

(defn string
  "The type of text; `constraints` may hold a `:min` and `:max` length and a
   `:pattern`."
  ([] (string nil))
  ([constraints] (merge {:kind :string} constraints)))

(defn enum
  "The type of one of `members`, keywords in declaration order."
  [members]
  {:kind :enum :members (vec members)})

(defn list
  "The type of a sequence of `element`."
  [element]
  {:kind :list :element element})

(defn map
  "The type of a dictionary from `key` to `value`."
  [key value]
  {:kind :map :key key :value value})

(defn ref
  "The type the qualified keyword `id` names."
  [id]
  {:kind :ref :id id})

(defn opaque
  "`form`, kept verbatim for the adapter named `adapter`."
  [adapter form]
  {:kind :opaque :adapter adapter :form form})

(defn field
  "One field of a record: `:required` unless `presence` says otherwise. `kept`
   is an `opaque` holding what an adapter attached to the entry itself."
  ([key type] (field key type :required))
  ([key type presence] {:key key :type type :presence presence})
  ([key type presence kept] (assoc (field key type presence) :opaque kept)))

(defn sum
  "A choice among `variants`, field keys of the record that holds it, in
   declaration order: exactly one when `presence` is `:required`, at most one
   when `:optional`."
  [variants presence]
  {:kind :sum :variants (vec variants) :presence presence})

(defn record
  "The type of a record of `fields`, closed unless `:closed` is false, held to
   `:sums` when any is given."
  ([fields] (record fields nil))
  ([fields {:keys [closed sums] :or {closed true}}]
   (cond-> {:kind :record :fields (vec fields) :closed closed}
     (seq sums) (assoc :sums (vec sums)))))

;; --- shape -------------------------------------------------------------------

(def ^:private shapes
  "Kind -> the keys it requires, in the order they are checked, and the keys
   it may also carry."
  {:record {:required [:fields :closed] :optional #{:sums}}
   :enum {:required [:members]}
   :int {:optional #{:min :max}}
   :float {}
   :bool {}
   :string {:optional #{:min :max :pattern}}
   :bytes {}
   :list {:required [:element] :optional #{:min :max}}
   :map {:required [:key :value] :optional #{:min :max}}
   :ref {:required [:id]}
   :any {}
   :opaque {:required [:adapter :form]}})

(defn- problem
  [path reason value]
  {:path path :reason reason :value value})

(defn- check
  "A problem at `path` unless `value` satisfies `ok?`."
  [path value ok? reason]
  (when-not (ok? value) (problem path reason value)))

(defn- keys-problem
  "The first key `m` lacks of `required`, else the first it carries beyond
   `required` and `optional`."
  [path m required optional]
  (or (some #(when-not (contains? m %) (problem (conj path %) :missing-key nil))
            required)
      (some #(when-not (or (contains? optional %) (some #{%} required))
               (problem (conj path %) :unknown-key (get m %)))
            (sort-by str (keys m)))))

(defn- part-problem
  "The problem of the part `key` of `type`, when the part is there."
  [path type key ok? reason]
  (when (contains? type key)
    (check (conj path key) (get type key) ok? reason)))

(defn- each-problem
  "The first problem `problem-of` finds in the vector `items`, each addressed
   by its index under `path`."
  [path items problem-of]
  (first (keep-indexed #(problem-of (conj path %1) %2) items)))

(defn- repeated-index
  "Index of the first of `xs` equal to an earlier one, or nil."
  [xs]
  (loop [index 0 seen #{} xs (seq xs)]
    (when xs
      (if (contains? seen (first xs))
        index
        (recur (inc index) (conj seen (first xs)) (next xs))))))

(declare explain-at)

(defn- kept-problem
  "The problem of what a field keeps under `:opaque`."
  [path kept]
  (or (when-not (and (map? kept) (= :opaque (:kind kept)))
        (problem path :not-opaque kept))
      (explain-at path kept)))

(defn- field-problem
  [path field]
  (or (check path field map? :not-a-field)
      (keys-problem path field [:key :type :presence] #{:opaque})
      (check (conj path :key) (:key field) keyword? :not-a-keyword)
      (explain-at (conj path :type) (:type field))
      (check (conj path :presence) (:presence field) presences :unknown-presence)
      (when (contains? field :opaque)
        (kept-problem (conj path :opaque) (:opaque field)))))

(defn- variant-problem
  "The problem of one variant: it names an optional field no sum took yet."
  [path variant {:keys [presence-of taken]}]
  (or (check path variant keyword? :not-a-keyword)
      (check path variant #(contains? presence-of %) :unknown-field)
      (check path variant #(= :optional (get presence-of %)) :variant-not-optional)
      (check path variant #(not (contains? taken %)) :variant-repeated)))

(defn- variants-problem
  [path variants context]
  (loop [index 0 context context]
    (when (< index (count variants))
      (let [variant (nth variants index)]
        (or (variant-problem (conj path index) variant context)
            (recur (inc index) (update context :taken conj variant)))))))

(defn- sum-problem
  "The problem of one sum of a record; `context` holds the presence of every
   field of that record and the variants earlier sums took."
  [path sum context]
  (or (check path sum map? :not-a-sum)
      (check (conj path :kind) (:kind sum) #{:sum} :not-a-sum)
      (keys-problem path (dissoc sum :kind) [:variants :presence] #{})
      (check (conj path :variants) (:variants sum) vector? :not-a-vector)
      (check (conj path :presence) (:presence sum) presences :unknown-presence)
      (variants-problem (conj path :variants) (:variants sum) context)
      (check (conj path :variants) (:variants sum) seq :no-variant)
      (when (= :optional (:presence sum))
        (check (conj path :variants) (:variants sum) #(< 1 (count %))
               :lone-optional-variant))))

(defn- sums-problem
  [path sums fields]
  (or (check path sums vector? :not-a-vector)
      (check path sums seq :empty-sums)
      (loop [index 0
             context {:presence-of (into {} (mapv (juxt :key :presence) fields))
                      :taken #{}}]
        (when (< index (count sums))
          (let [sum (nth sums index)]
            (or (sum-problem (conj path index) sum context)
                (recur (inc index)
                       (update context :taken into (:variants sum)))))))))

(defn- record-problem
  [path {:keys [fields closed] :as type}]
  (or (check (conj path :fields) fields vector? :not-a-vector)
      (each-problem (conj path :fields) fields field-problem)
      (when-let [index (repeated-index (mapv :key fields))]
        (problem (conj path :fields index :key) :duplicate-key
                 (:key (nth fields index))))
      (check (conj path :closed) closed boolean? :not-a-boolean)
      (when (contains? type :sums)
        (sums-problem (conj path :sums) (:sums type) fields))))

(defn- enum-problem
  [path {:keys [members]}]
  (or (check (conj path :members) members vector? :not-a-vector)
      (check (conj path :members) members seq :no-member)
      (each-problem (conj path :members) members
                    #(check %1 %2 keyword? :not-a-keyword))))

(defn- int-problem
  [path type]
  (or (part-problem path type :min integer? :not-an-integer)
      (part-problem path type :max integer? :not-an-integer)))

(defn- length?
  [value]
  (and (integer? value) (not (neg? value))))

(defn- string-problem
  [path type]
  (or (part-problem path type :min length? :not-a-length)
      (part-problem path type :max length? :not-a-length)
      (part-problem path type :pattern string? :not-a-string)))

(defn- size-problem
  "The problem of the item count bounds of a list or a map."
  [path type]
  (or (part-problem path type :min length? :not-a-length)
      (part-problem path type :max length? :not-a-length)))

(def ^:private part-problems
  "Kind -> (fn [path type]) answering the first problem among its parts."
  {:record record-problem
   :enum enum-problem
   :int int-problem
   :string string-problem
   :list (fn [path type]
           (or (explain-at (conj path :element) (:element type))
               (size-problem path type)))
   :map (fn [path type]
          (or (explain-at (conj path :key) (:key type))
              (explain-at (conj path :value) (:value type))
              (size-problem path type)))
   :ref (fn [path type]
          (check (conj path :id) (:id type) qualified-keyword?
                 :not-a-qualified-keyword))
   :opaque (fn [path type]
             (check (conj path :adapter) (:adapter type) keyword?
                    :not-a-keyword))})

(defn- explain-at
  "The first problem of `type`, addressed under `path`, or nil."
  [path type]
  (or (check path type map? :not-a-map)
      (check (conj path :kind) (:kind type) kinds :unknown-kind)
      (when (= :sum (:kind type)) (problem path :sum-outside-record type))
      (let [{:keys [required optional]} (get shapes (:kind type))]
        (keys-problem path (dissoc type :kind) (or required []) (or optional #{})))
      (when-let [problem-of (get part-problems (:kind type))]
        (problem-of path type))))

(defn explain
  "Nil when `type` is a neutral type; else `{:path :reason :value}` naming the
   first offending path, depth first and in declaration order."
  [type]
  (explain-at [] type))

(defn type?
  "True when `type` is a neutral type: plain data of a known kind, carrying
   exactly the parts that kind declares, in canonical form."
  [type]
  (nil? (explain type)))

;; --- reading -----------------------------------------------------------------

(defn- parts
  "The types, and the kept entry forms, directly inside `type`."
  [type]
  (case (:kind type)
    :record (into []
                  (mapcat (fn [field]
                            (cond-> [(:type field)]
                              (contains? field :opaque) (conj (:opaque field)))))
                  (:fields type))
    :list [(:element type)]
    :map [(:key type) (:value type)]
    []))

(defn opaque-parts
  "Every `:opaque` in `type`, itself included, depth first: the kept forms no
   adapter-independent reader can interpret. Empty for a fully neutral type."
  [type]
  (filterv #(= :opaque (:kind %)) (tree-seq map? parts type)))
