(ns hive-domain.adapter.typed
  "Typed Clojure as a projection of the neutral type algebra
   (`hive-domain.core.type`).

   `lower` answers the Typed Clojure type form the `:typed-clojure` facet
   derives today, and `refusals` names what would be refused without throwing.
   Both read and build forms as plain data: no type is checked, so this
   namespace requires neither Malli nor typed.clojure.

   The projection follows `hive-domain.facet`'s facet and the mapping behind it
   (`hive-spi.schema.typed`, `schema->type`), one row per kind and one per
   part, including the parts that carry no Typed Clojure syntax at all:

     record     `(typed.clojure/HMap :mandatory {k v} :optional {k v})`; an
                empty section is left out, so a record of no field is
                `(typed.clojure/HMap)`
     :presence  which section the entry lands in: `:optional` for an optional
                field
     :closed    no syntax: an open record lowers exactly as a closed one
     :sums      no syntax of their own, and an arm is an `:optional` field of
                the algebra whatever presence its sum declares. The constraint
                is normally dropped with it, so it does not reach the form.
                Only where the held sums together would leave the samples
                below `hive-domain.proto.oneof/sampling-floor` does the facet
                carry sampling cases instead, as a disjunction, and a
                conjunction then keeps its first member alone. Such a record
                lowers as `(typed.clojure/U base case ...)`: the base record
                first, then one case per selection index, a case requiring the
                arm it picks and dropping the ones it leaves out.
     enum       `(typed.clojure/U (typed.clojure/Val member) ...)`
     int        `typed.clojure/AnyInteger`; the bounds carry no syntax
     float      `(typed.clojure/U typed.clojure/AnyInteger Double)`
     bool       `typed.clojure/Bool`
     string     `typed.clojure/Str`; the length bounds and the pattern carry no
                syntax
     bytes      `typed.clojure/Any`, since `bytes?` is no case of the mapping
     list       `(typed.clojure/Vec element)`; the item count carries no syntax
     map        `(typed.clojure/Map key value)`; the entry count carries no
                syntax
     ref        the form of the type the `:id` names: the facet resolves the
                registry entry and inlines it, and given no type for that id
                this adapter answers the alias symbol its `defalias` is named
                with
     any        `typed.clojure/Any`
     opaque     the form it keeps, when this adapter kept it

   `lower` refuses, and never approximates, a value that is not a neutral type
   and an `:opaque` type another adapter kept. `refusals` reports the second
   without throwing, each refusal with its path in the type.

   Dropping what a part declares is not a refusal: Typed Clojure checks
   nothing of a bound, a pattern or a cardinality, and the facet drops them
   today. `refusals` reports only what `lower` itself would throw on."
  (:require [clojure.string :as str]
            [hive-domain.core.type :as t]
            [hive-domain.proto.oneof :as oneof]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def adapter
  "The tag of the `:opaque` types and entries this adapter keeps."
  :typed)

;; --- the forms -----------------------------------------------------------------

(def ^:private Any 'typed.clojure/Any)
(def ^:private AnyInteger 'typed.clojure/AnyInteger)
(def ^:private Bool 'typed.clojure/Bool)
(def ^:private Str 'typed.clojure/Str)
(def ^:private U 'typed.clojure/U)
(def ^:private Val 'typed.clojure/Val)
(def ^:private HMap 'typed.clojure/HMap)
(def ^:private VecT 'typed.clojure/Vec)
(def ^:private MapT 'typed.clojure/Map)
(def ^:private DoubleT 'Double)

(defn- refuse!
  "Throw a refusal of `type` at `path`."
  [path reason type]
  (throw (ex-info "Typed Clojure cannot lower this type"
                  {:error :hive-domain.adapter.typed/cannot-lower
                   :reason reason
                   :kind (:kind type)
                   :adapter adapter
                   :path path
                   :type type})))

;; --- refs ----------------------------------------------------------------------

(declare lower*)

(defn- alias-symbol
  "The alias symbol a type id's `defalias` is named with, as
   `hive-domain.facet/alias-symbol` names it."
  [type-id]
  (symbol (namespace type-id)
          (->> (str/split (name type-id) #"-")
               (map str/capitalize)
               (apply str))))

(defn- lower-ref
  "The form of the type `:id` names: `type` inlined from `types`, as the facet
   inlines the registry entry, else the alias symbol."
  [type-id path types seen]
  (let [referenced (get types type-id)]
    (cond
      (nil? referenced) (alias-symbol type-id)
      (contains? seen type-id) (refuse! path :cycle {:kind :ref :id type-id})
      :else (lower* referenced (conj path :id) types (conj seen type-id)))))

;; --- the projection ------------------------------------------------------------

(defn- variant-keys
  "Every key a sum of `sums` names."
  [sums]
  (into #{} (comp (mapcat :variants)) sums))

(defn- hmap
  "The `HMap` form of `fields`, its `:mandatory` section first and its
   `:optional` one after, an empty section left out."
  [fields path types seen]
  (let [section (fn [wanted]
                  (into (array-map)
                        (keep-indexed
                         (fn [index {:keys [key presence type]}]
                           (when (= wanted presence)
                             [key (lower* type (conj path :fields index :type)
                                          types seen)])))
                        fields))
        sections (vec (keep (fn [wanted]
                              (when-let [entries (not-empty (section wanted))]
                                [(if (= :required wanted) :mandatory :optional)
                                 entries]))
                            [:required :optional]))]
    (if (seq sections)
      (concat (list HMap) (apply concat sections))
      (list HMap))))

(defn- selections
  "The arm sets one sum admits, in declaration order, as
   `hive-domain.proto.oneof/selections` orders them."
  [{:keys [variants presence]}]
  (if (= :optional presence)
    (conj (mapv vector variants) [])
    (mapv vector variants)))

(defn- acceptance
  "The share of `base` samples every held sum admits together, as
   `hive-domain.proto.oneof/acceptance` weighs it: a sum of `n` arms with `k`
   legal selections passes `k / 2^n` of them, and sums are independent."
  [sums held]
  (/ (double (reduce * (map count held)))
     (Math/pow 2 (reduce + (map (comp count :variants) sums)))))

(defn- picked
  "The arms the case at `index` picks: selection `index mod count` of every sum."
  [held index]
  (into #{} (mapcat (fn [selections] (nth selections (mod index (count selections)))))
        held))

(defn- case-fields
  "The fields of the case at `index`: an arm it picks is required, an arm it
   leaves out dropped, any other field untouched."
  [{:keys [fields sums]} held index]
  (let [arms (variant-keys sums)
        picked (picked held index)]
    (into []
          (keep (fn [{:keys [key] :as field}]
                  (cond
                    (contains? picked key) (assoc field :presence :required)
                    (contains? arms key) nil
                    :else field)))
          fields)))

(defn- lower-record
  [{:keys [fields sums] :as type} path types seen]
  (let [base (hmap fields path types seen)
        held (mapv selections sums)]
    (if (or (empty? sums) (not (< (acceptance sums held) oneof/sampling-floor)))
      base
      (cons U
            (cons base
                  (map (fn [index]
                         (hmap (case-fields type held index) path types seen))
                       (range (reduce max (map count held)))))))))

(def ^:private lowerings
  "Kind -> (fn [type path types seen]) answering its Typed Clojure form."
  {:record lower-record
   :enum (fn [type _path _types _seen]
           (cons U (map #(list Val %) (:members type))))
   :int (fn [_type _path _types _seen] AnyInteger)
   :float (fn [_type _path _types _seen] (list U AnyInteger DoubleT))
   :bool (fn [_type _path _types _seen] Bool)
   :string (fn [_type _path _types _seen] Str)
   :bytes (fn [_type _path _types _seen] Any)
   :list (fn [type path types seen]
           (list VecT (lower* (:element type) (conj path :element) types seen)))
   :map (fn [type path types seen]
          (list MapT (lower* (:key type) (conj path :key) types seen)
                (lower* (:value type) (conj path :value) types seen)))
   :ref (fn [type path types seen] (lower-ref (:id type) (conj path :id) types seen))
   :any (fn [_type _path _types _seen] Any)
   :opaque (fn [type path _types _seen]
             (if (= adapter (:adapter type))
               (:form type)
               (refuse! path :cannot-lower type)))})

(defn- lower*
  [type path types seen]
  (if-let [lowering (get lowerings (:kind type))]
    (lowering type path types seen)
    (refuse! path :cannot-lower type)))

(defn lower
  "The Typed Clojure form of the neutral type `type`.

   `types`, when given, is `{type-id neutral-type}`: a `:ref` inlines the type
   it names, as the `:typed-clojure` facet inlines the registry entry, and
   stays the alias symbol its `defalias` is named with when `types` has none.

   Throws :hive-domain.adapter.typed/not-a-type, carrying the `explain` of
   `hive-domain.core.type`, for a value that is not a neutral type; and
   :hive-domain.adapter.typed/cannot-lower, carrying `{:reason :cannot-lower
   :kind .. :adapter :typed :path ..}`, for an `:opaque` type another adapter
   kept and for a kind this adapter has no row for. It never approximates."
  ([type] (lower type nil))
  ([type types]
   (when-let [problem (t/explain type)]
     (throw (ex-info "Not a neutral type"
                     {:error :hive-domain.adapter.typed/not-a-type
                      :explain problem})))
   (lower* type [] types #{})))

;; --- refusals ------------------------------------------------------------------

(declare refusals-at)

(defn- of-fields
  "The refusals of each field's type and of what it keeps, under its index."
  [fields path]
  (into []
        (mapcat
         (fn [[index {:keys [type] :as field}]]
           (into (refusals-at type (conj path index :type))
                 (when (contains? field :opaque)
                   (refusals-at (:opaque field) (conj path index :opaque))))))
        (map-indexed vector fields)))

(def ^:private part-refusals
  "Kind -> (fn [type path]) answering the refusals under its parts."
  {:record (fn [{:keys [fields]} path] (of-fields fields (conj path :fields)))
   :list (fn [type path] (refusals-at (:element type) (conj path :element)))
   :map (fn [type path] (into (refusals-at (:key type) (conj path :key))
                              (refusals-at (:value type) (conj path :value))))})

(defn- refusals-at
  "The refusals in `type`, each with the `path` it sits at."
  [type path]
  (cond
    (not (map? type)) []
    (= :opaque (:kind type))
    (if (= adapter (:adapter type)) [] [{:path path :reason :cannot-lower}])
    :else (let [problem-of (get part-refusals (:kind type))]
            (if problem-of (problem-of type path) []))))

(defn refusals
  "The parts of `type` this adapter would refuse to lower, without throwing:
   `[{:path .. :reason ..}]`, in declaration order.

   An `:opaque` type another adapter kept is refused, at whatever path it sits.
   Nothing else is: a part that only loses its syntax is not refused."
  [type]
  (if (nil? (t/explain type))
    (refusals-at type [])
    [{:path [] :reason :not-a-type}]))
