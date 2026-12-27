(ns hive-domain.adapter.malli
  "Malli as a projection of the neutral type algebra (`hive-domain.core.type`).

   `lower` turns a neutral type into a Malli form and `raise` turns a Malli
   form into a neutral type. Both read and build forms as plain data: no schema
   is instantiated, so this namespace does not require Malli.

   The projection, one row per kind:

     record  `[:map {:closed true} [key value] [key {:optional true} value]]`;
             an open record drops `{:closed true}`, and an open record of no
             field is `:map`
     sum     the record's form inside `[:and form constraint ...]`, as
             `hive-domain.proto.oneof/constrain-held` writes it
     enum    `[:enum member ...]`
     int     `:int`, or `[:int {:min m :max n}]` with the bounds declared
     float   `[:or :int :double]`: an integer is admitted where a float is
     bool    `:boolean`
     string  `:string`, `[:string {:min m :max n}]`, `[:re pattern]`, or
             `[:and [:string {...}] [:re pattern]]` when both are declared
     bytes   `bytes?`, which Malli knows on the JVM only
     list    `[:vector element]`, or `[:vector {:min m :max n} element]`
     map     `[:map-of key value]`, or `[:map-of {:min m :max n} key value]`
     ref     the qualified keyword itself
     any     `:any`
     opaque  the form kept, when this adapter kept it

   Three laws hold, and `raise` holds the first by construction:

     (a) `(= form (lower (raise form)))` for every form. `raise` answers a type
         only after lowering it gives back the form it read, compared the way
         it prints (`same-form?`); anything else is kept whole as an `:opaque`
         type tagged `:malli`. So `raise` never throws and never approximates.
     (b) `(= type (raise (lower type)))` for every neutral type without an
         `:opaque` part.
     (c) `lower` of an `:opaque` type tagged `:malli` is the form it keeps.

   `lower` refuses what it cannot project: a value that is not a neutral type,
   and an `:opaque` another adapter kept.

   `lowering` serves the type port (`hive-domain.core.port/TypeLowering`) from
   the same projection, with `refusals` saying what would be refused without
   throwing. This namespace still requires no Malli, so nothing here depends on
   the library being on the classpath."
  (:require [hive-domain.core.port :as port]
            [hive-domain.core.type :as t]
            [hive-domain.proto.oneof :as oneof]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def adapter
  "The tag of the `:opaque` types and entries this adapter keeps."
  :malli)

;; --- lower -------------------------------------------------------------------

(declare lower*)

(defn- kept-form
  "The form an `:opaque` keeps, refused unless this adapter kept it."
  [kept]
  (when-not (= adapter (:adapter kept))
    (throw (ex-info "Malli cannot lower what another adapter kept"
                    {:error :hive-domain.adapter.malli/cannot-lower
                     :reason :foreign-opaque
                     :type kept})))
  (:form kept))

(defn- bounded
  "`head` alone, or `[head {:min m :max n}]` with the bounds `type` declares."
  [head type]
  (let [bounds (cond-> {}
                 (contains? type :min) (assoc :min (:min type))
                 (contains? type :max) (assoc :max (:max type)))]
    (if (seq bounds) [head bounds] head)))

(defn- sized
  "`[head child ...]`, with `{:min m :max n}` after `head` when `type` bounds
   its count of items."
  [head type children]
  (let [bounds (bounded head type)]
    (into (if (vector? bounds) bounds [head]) children)))

(defn- lower-string
  [{:keys [pattern] :as type}]
  (let [bounds (bounded :string type)]
    (cond
      (nil? pattern) bounds
      (= :string bounds) [:re pattern]
      :else [:and bounds [:re pattern]])))

(defn- entry-properties
  "The properties of a field's map entry: what the adapter kept on the entry,
   else `{:optional true}` for an optional field, else none."
  [{:keys [presence] :as field}]
  (cond
    (contains? field :opaque) (kept-form (:opaque field))
    (= :optional presence) {:optional true}
    :else nil))

(defn- lower-entry
  [{:keys [key type] :as field}]
  (let [properties (entry-properties field)
        value (lower* type)]
    (if (seq properties) [key properties value] [key value])))

(defn- held
  "A sum as `hive-domain.proto.oneof` reads it: `[policy arms]`."
  [{:keys [variants presence]}]
  [(if (= :required presence) :exactly-one :at-most-one) variants])

(defn- lower-record
  [{:keys [fields closed sums]}]
  (let [entries (mapv lower-entry fields)
        product (cond
                  closed (into [:map {:closed true}] entries)
                  (seq entries) (into [:map] entries)
                  :else :map)]
    (oneof/constrain-held product (mapv held sums))))

(def ^:private lowerings
  "Kind -> (fn [type]) answering its Malli form."
  {:record lower-record
   :enum (fn [type] (into [:enum] (:members type)))
   :int (fn [type] (bounded :int type))
   :float (fn [_] [:or :int :double])
   :bool (fn [_] :boolean)
   :string lower-string
   :bytes (fn [_] 'bytes?)
   :list (fn [type] (sized :vector type [(lower* (:element type))]))
   :map (fn [type] (sized :map-of type [(lower* (:key type)) (lower* (:value type))]))
   :ref :id
   :any (fn [_] :any)
   :opaque kept-form})

(defn- lower*
  "The Malli form of `type`, which is known to be a neutral type."
  [type]
  ((get lowerings (:kind type)) type))

(defn lower
  "The Malli form of the neutral type `type`.

   Throws :hive-domain.adapter.malli/not-a-type, carrying the `explain` of
   `hive-domain.core.type`, for a value that is not a neutral type, and
   :hive-domain.adapter.malli/cannot-lower for an `:opaque` another adapter
   kept."
  [type]
  (when-let [problem (t/explain type)]
    (throw (ex-info "Not a neutral type"
                    {:error :hive-domain.adapter.malli/not-a-type
                     :explain problem})))
  (lower* type))

;; --- raise -------------------------------------------------------------------

(defn- same-form?
  "True when `a` and `b` print alike: equal, of the same type at every leaf,
   and with map keys in the same order. A form is emitted to a file, where
   `[:int {:max 9 :min 0}]` and `[:int {:min 0 :max 9}]` are different bytes."
  [a b]
  (cond
    (identical? a b) true
    (and (vector? a) (vector? b))
    (and (= (count a) (count b)) (every? true? (map same-form? a b)))
    (and (map? a) (map? b))
    (and (= (count a) (count b)) (every? true? (map same-form? (seq a) (seq b))))
    :else (and (= (type a) (type b)) (= a b))))

(defn- properties
  "The property map of a Malli vector form, or nil."
  [form]
  (let [found (second form)]
    (when (map? found) found)))

(defn- children
  "The members of a Malli vector form, after its head and properties."
  [form]
  (subvec form (if (properties form) 2 1)))

(declare raise)

(defn raise-field
  "The neutral field of a `:map` entry given apart: its `key`, its
   `properties` (nil when the entry has none) and the neutral `type` of its
   value.

   `{:optional true}` alone is an optional field. Any other property map is
   kept whole on the field, `:optional` included, so the entry lowers back
   with the same keys in the same order."
  [key properties type]
  (cond
    (nil? properties) (t/field key type)
    (= {:optional true} properties) (t/field key type :optional)
    :else (t/field key type
                   (if (:optional properties) :optional :required)
                   (t/opaque adapter properties))))

(defn- raise-entry
  "The field a `:map` entry declares, or nil unless it is `[key value]` or
   `[key properties value]`."
  [entry]
  (when (and (vector? entry) (keyword? (first entry)))
    (case (count entry)
      2 (raise-field (first entry) nil (raise (second entry)))
      3 (when (map? (second entry))
          (raise-field (first entry) (second entry) (raise (peek entry))))
      nil)))

(defn- raise-map
  [form]
  (let [properties (properties form)
        fields (mapv raise-entry (children form))]
    (when (and (or (nil? properties) (= {:closed true} properties))
               (every? some? fields))
      (t/record fields {:closed (some? properties)}))))

(defn- raise-enum
  [form]
  (when (and (nil? (properties form)) (every? keyword? (children form)))
    (t/enum (children form))))

(defn- raise-bounded
  "`[head {:min m :max n}]` as the type `construct` builds from the bounds."
  [construct]
  (fn [form]
    (when (and (= 2 (count form)) (properties form))
      (construct (select-keys (properties form) [:min :max])))))

(defn- raise-pattern
  [form]
  (when (and (= 2 (count form)) (string? (second form)))
    (t/string {:pattern (second form)})))

(defn- size-bounds
  "The item count bounds of a `:vector` or `:map-of` form: `{}` without
   properties, its `:min` / `:max`, or nil when it carries any other property."
  [form]
  (let [found (properties form)]
    (when (every? #{:min :max} (keys found)) (or found {}))))

(defn- raise-vector
  [form]
  (let [members (children form)
        bounds (size-bounds form)]
    (when (and bounds (= 1 (count members)))
      (merge (t/list (raise (first members))) bounds))))

(defn- raise-map-of
  [form]
  (let [members (children form)
        bounds (size-bounds form)]
    (when (and bounds (= 2 (count members)))
      (merge (t/map (raise (first members)) (raise (second members))) bounds))))

(defn- raise-or
  [form]
  (when (= [:or :int :double] form) (t/float)))

(defn- present-keys
  "The keys of `[:map [key :any] ...]`, the open map that requires them; nil
   for any other form."
  [form]
  (when (and (vector? form) (= :map (first form)) (nil? (properties form)))
    (let [entries (children form)]
      (when (and (seq entries)
                 (every? #(and (vector? %) (= 2 (count %)) (keyword? (first %))
                               (= :any (second %)))
                         entries))
        (mapv first entries)))))

(defn- excluded-pair
  "`[a b]` of `[:not [:map [a :any] [b :any]]]`, else nil."
  [form]
  (when (and (vector? form) (= 2 (count form)) (= :not (first form)))
    (let [found (present-keys (second form))]
      (when (= 2 (count found)) found))))

(defn- any-of
  "`[a b ...]` of `[:or [:map [a :any]] [:map [b :any]] ...]`, else nil."
  [form]
  (when (and (vector? form) (= :or (first form)) (nil? (properties form)))
    (let [arms (mapv present-keys (children form))]
      (when (and (seq arms) (every? #(= 1 (count %)) arms))
        (mapv first arms)))))

(defn- leading-sum
  "`[sum remaining]` for the sum the first of `constraints` open, or nil.

   A group of n arms is written as its pairs `[a b] [a c] ... [b c] ...`,
   then, when one arm is required, the clause naming every arm. A group of one
   required arm is that clause alone."
  [constraints]
  (if-let [[head] (excluded-pair (first constraints))]
    (let [variants (into [head]
                         (comp (map excluded-pair)
                               (take-while #(= head (first %)))
                               (map second))
                         constraints)
          pairs (quot (* (count variants) (dec (count variants))) 2)
          remaining (drop pairs constraints)]
      (if (= variants (any-of (first remaining)))
        [(t/sum variants :required) (rest remaining)]
        [(t/sum variants :optional) remaining]))
    (let [variants (any-of (first constraints))]
      (when (= 1 (count variants))
        [(t/sum variants :required) (rest constraints)]))))

(defn- constraint-sums
  "The sums `constraints` declare, in order; nil when one is not a sum's."
  [constraints]
  (loop [constraints (seq constraints) sums []]
    (if constraints
      (when-let [[sum remaining] (leading-sum constraints)]
        (recur (seq remaining) (conj sums sum)))
      sums)))

(defn- product-form
  "The record form a conjunction leads with: the form itself, or the first
   member of the `[:or form case ...]` that carries its sampling cases."
  [lead]
  (if (and (vector? lead) (= :or (first lead))) (second lead) lead))

(defn- held-record
  "The record `[:and lead constraint ...]` holds to sums, or nil."
  [lead constraints]
  (let [record (raise (product-form lead))
        sums (constraint-sums constraints)]
    (when (and (= :record (:kind record)) (seq sums))
      (assoc record :sums sums))))

(defn- patterned-string
  "The string `[:and [:string {...}] [:re pattern]]` declares, or nil."
  [lead constraints]
  (let [bounds (raise lead)
        pattern (raise (first constraints))]
    (when (and (= 1 (count constraints))
               (= :string (:kind bounds))
               (= :string (:kind pattern)))
      (merge bounds pattern))))

(defn- raise-and
  [form]
  (when (and (nil? (properties form)) (< 2 (count form)))
    (let [[lead & constraints] (children form)]
      (or (patterned-string lead constraints)
          (held-record lead constraints)))))

(def ^:private atoms
  "Malli forms that are not vectors -> the neutral type each one is."
  {:int (t/int)
   :boolean (t/bool)
   :string (t/string)
   :any (t/any)
   'bytes? (t/bytes)
   :map (t/record [] {:closed false})})

(def ^:private raisings
  "Head of a Malli vector form -> (fn [form]) answering the neutral type it
   may be, or nil. `raise` keeps the answer only when it lowers back."
  {:map raise-map
   :enum raise-enum
   :int (raise-bounded t/int)
   :string (raise-bounded t/string)
   :re raise-pattern
   :vector raise-vector
   :map-of raise-map-of
   :or raise-or
   :and raise-and})

(defn- candidate
  "The neutral type `form` may be, or nil when no kind reads it."
  [form]
  (cond
    (qualified-keyword? form) (t/ref form)
    (vector? form) (when-let [raising (get raisings (first form))]
                     (raising form))
    :else (get atoms form)))

(defn raise
  "The neutral type of the Malli form `form`.

   A form the algebra has a kind for becomes that type, its members raised in
   turn. Any other form, at any depth, becomes an `:opaque` type tagged
   `:malli` that keeps it verbatim: never an exception, never an
   approximation. A type is answered only when `lower` gives back `form` as
   it prints, so `(lower (raise form))` is `form` for every form."
  [form]
  (let [found (candidate form)]
    (if (and (some? found)
             (t/type? found)
             (same-form? form (lower* found)))
      found
      (t/opaque adapter form))))

;; --- a DomainSpec's types ----------------------------------------------------

(defn of-typedef
  "The neutral type of one DomainSpec type definition, raised from the Malli
   form under its `:schema`."
  [definition]
  (raise (:schema definition)))

(defn types-of
  "`{type-id neutral-type}` for every type of the normalized DomainSpec
   `spec`, sorted by type id."
  [spec]
  (into (sorted-map)
        (map (fn [[type-id definition]] [type-id (of-typedef definition)]))
        (:types spec)))

;; --- the type port -----------------------------------------------------------

(declare refusal-paths)

(defn- field-paths
  "The refusals under each field's type and under what it keeps, its index in
   the path."
  [fields path]
  (into []
        (mapcat
         (fn [[index {:keys [type] :as field}]]
           (into (refusal-paths type (conj path :fields index :type))
                 (when (contains? field :opaque)
                   (refusal-paths (:opaque field) (conj path :fields index :opaque))))))
        (map-indexed vector fields)))

(defn- refusal-paths
  "The refusals in `type`, each with the `path` it sits at: an `:opaque` part
   is refused unless this adapter kept it."
  [type path]
  (if (= :opaque (:kind type))
    (if (= adapter (:adapter type)) [] [{:path path :kind :opaque :reason :foreign-opaque}])
    (case (:kind type)
      :record (field-paths (:fields type) path)
      :list (refusal-paths (:element type) (conj path :element))
      :map (into (refusal-paths (:key type) (conj path :key))
                 (refusal-paths (:value type) (conj path :value)))
      [])))

(defn- refusals
  "The parts of `type` this lowering would refuse, without throwing.

   `hive-domain.core.type/opaque-parts` names the parts that can be one; the
   foreign ones among them are answered with their path, so the walk with
   paths only runs for a type that keeps something."
  [type]
  (if (empty? (remove #(= adapter (:adapter %)) (t/opaque-parts type)))
    []
    (refusal-paths type [])))

(def lowering
  "Malli as a `hive-domain.core.port/TypeLowering`: the `lower` projection,
   with `refusals` answering what it would refuse without throwing."
  (reify port/TypeLowering
    (adapter-id [_] adapter)
    (lower-type [_ type]
      (try
        (lower type)
        (catch #?(:clj Exception :cljs :default :cljr Exception :lpy python/Exception
                  :default :default)
                e
          (let [data (ex-data e)]
            (if (= :cannot-lower (:reason data))
              (throw e)
              (throw (ex-info (ex-message e)
                              {:reason :cannot-lower
                               :adapter adapter
                               :kind (:kind type)
                               :type type
                               :error (:error data)
                               :explain (:explain data)})))))))
    (refusals [_ type] (refusals type))))

(defmethod port/resolve-lowering :malli
  [_]
  lowering)
