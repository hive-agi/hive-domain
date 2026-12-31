(ns hive-domain.compat.containment
  "Whether every value of one declared type is a value of another.

   `gap` compares two schemas, each read in the type table of its own side, and
   answers what is still to be shown: `[]` when the first type lies within the
   second, a vector of Exprs over the value when it does as soon as they hold
   (`x <= 1` between `0..3` and `0..1`), nil when nothing it can state would do.

   Nil is also the answer for a form it cannot read, unless both sides write
   the same form with the same meaning: a containment is never guessed."
  (:require [hive-domain.adapter.malli :as adapter]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; ---------------------------------------------------------- reading a form

(defn- named-types
  "Every type of `table` that `form` names, directly or through another."
  [table form]
  (loop [found #{} forms [form]]
    (let [named (into #{} (comp (mapcat #(tree-seq coll? seq %))
                                (filter #(contains? table %))
                                (remove found))
                      forms)]
      (if (empty? named)
        found
        (recur (into found named) (map #(get-in table [% :schema]) named))))))

(defn- same?
  "True when `a` in `sub` and `b` in `super` are one form and every type it
   names is defined alike on both sides."
  [{:keys [sub super]} a b]
  (and (= a b)
       (every? #(= (get-in sub [% :schema]) (get-in super [% :schema]))
               (into (named-types sub a) (named-types super b)))))

(defn- followed
  "`form` with the type ids it consists of followed through `table`; a cycle
   ends at the id."
  [table form]
  (loop [form form seen #{}]
    (if (and (keyword? form) (contains? table form) (not (contains? seen form)))
      (recur (get-in table [form :schema]) (conj seen form))
      form)))

(def ^:private named-forms
  "Forms read as they stand."
  (merge (zipmap [:int 'int? int?] (repeat {:kind :int}))
         (zipmap [:nat-int 'nat-int? nat-int?] (repeat {:kind :int :min 0}))
         (zipmap [:pos-int 'pos-int? pos-int?] (repeat {:kind :int :min 1}))
         (zipmap [:boolean 'boolean? boolean?]
                 (repeat {:kind :members :members [false true]}))
         {[:map] (adapter/raise :map)}))

(defn- unreadable?
  "True when what stands behind the head of a vector form changes its meaning:
   under a `:registry` of its own a name need not mean what the table says, and
   Malli takes a nil in the place of the properties for none, so it is not the
   member it looks like."
  [[found :as more]]
  (and (seq more) (or (nil? found) (and (map? found) (contains? found :registry)))))

(defn- vector-form
  "The reading of a vector form the neutral algebra has no kind for."
  [[head & more]]
  (let [properties (when (map? (first more)) (first more))
        members (vec (if properties (rest more) more))]
    (case (if (unreadable? more) :unread head)
      :int (merge {:kind :int} (select-keys properties [:min :max]))
      (:enum :=) {:kind :members :members members}
      :or {:kind :union :forms members}
      :maybe {:kind :union :forms (into [[:= {} nil]] members)}
      :and {:kind :all :forms members}
      {:kind :unread})))

(defn- default-entry?
  "True when the record `type` has Malli's entry for the keys it does not name:
   it is no field, and says something of every other key."
  [type]
  (boolean (some #(= :malli.core/default (:key %)) (:fields type))))

(defn- reading
  "What `form` says in `table`, as the neutral type or one of `:members`,
   `:union`, `:all` and `:unread`."
  [table form]
  (let [form (followed table form)
        type (adapter/raise form)]
    (cond
      (contains? named-forms form) (get named-forms form)
      (= :enum (:kind type)) {:kind :members :members (:members type)}
      (= :float (:kind type)) {:kind :union :forms [:int :double]}
      (= :ref (:kind type)) {:kind :unread}
      (default-entry? type) {:kind :unread}
      (not= :opaque (:kind type)) type
      (vector? form) (vector-form form)
      :else {:kind :unread})))

;; -------------------------------------------------------------- comparing

(declare gap*)

(defn- every-gap
  "All of `gaps` together: nil as soon as one is."
  [gaps]
  (reduce (fn [found gap] (if gap (into found gap) (reduced nil))) [] gaps))

(defn- some-gap
  "The least of `gaps`: one with nothing left to show, else any."
  [gaps]
  (or (some #(when (= [] %) %) gaps) (some identity gaps)))

(defn- within?
  "True when the interval `a` lies in the interval `b`."
  [a b]
  (and (or (nil? (:min b)) (and (:min a) (<= (:min b) (:min a))))
       (or (nil? (:max b)) (and (:max a) (<= (:max a) (:max b))))))

(defn- text-within? [value {:keys [pattern] :as type}]
  (and (string? value) (nil? pattern)
       (within? {:min (count value) :max (count value)} type)))

(defn- member?
  "True when `value` is known to be a value of `form` in `table`."
  [table form value]
  (let [{:keys [kind members forms] :as type} (reading table form)]
    (case kind
      :any true
      :members (boolean (some #(= value %) members))
      :int (and (int? value) (within? {:min value :max value} type))
      :string (text-within? value type)
      :union (boolean (some #(member? table % value) forms))
      :all (every? #(member? table % value) forms)
      false)))

(defn- members-gap
  [{:keys [super]} members form at]
  (let [inside (filterv #(member? super form %) members)]
    (cond
      (= (count members) (count inside)) []
      (and at (seq inside)) [[:in at (set inside)]]
      :else nil)))

(defn- interval-gap
  [a b at]
  (let [missing (cond-> []
                  (not (within? (dissoc a :max) (dissoc b :max))) (conj [:>= at (:min b)])
                  (not (within? (dissoc a :min) (dissoc b :min))) (conj [:<= at (:max b)]))]
    (when (or at (empty? missing)) missing)))

(defn- string-gap [a b]
  (when (and (within? (merge {:min 0} a) b)
             (or (nil? (:pattern b)) (= (:pattern a) (:pattern b))))
    []))

(defn- field-gap
  "The gap of the field `b` of the wider record: `a` is the field of that key
   on the other side, one of `:presence :never` when no value there has it, nil
   when some may."
  [context a b at]
  (let [optional? (= :optional (:presence b))
        typed-gap #(gap* context (adapter/lower (:type a)) (adapter/lower (:type b)) %)]
    (case (:presence a)
      :never (when optional? [])
      :required (typed-gap (when (and at (not optional?)) [:get at (:key b)]))
      :optional (when optional? (typed-gap nil))
      nil)))

(defn- record-gap [context a b at]
  (let [fields (into {} (map (juxt :key identity)) (:fields a))
        undeclared (when (:closed a) {:presence :never})
        known (set (map :key (:fields b)))]
    (when (and (empty? (:sums b))
               (or (not (:closed b))
                   (and (:closed a) (every? known (keys fields)))))
      (every-gap (map #(field-gap context (get fields (:key %) undeclared) % at)
                      (:fields b))))))

(defn- parts-gap
  "The gap of two collections: their sizes, and the types under `parts`."
  [context a b parts]
  (when (within? (merge {:min 0} a) b)
    (every-gap (map #(gap* context (adapter/lower (% a)) (adapter/lower (% b)) nil)
                    parts))))

(defn- one-kind-gap [context a b at]
  (case (:kind a)
    :int (interval-gap a b at)
    :string (string-gap a b)
    :record (record-gap context a b at)
    :list (parts-gap context a b [:element])
    :map (parts-gap context a b [:key :value])
    :bytes []
    nil))

(defn- composite-gap
  "The gap when either side is put together from other forms, else `::none`.
   A union is taken apart on the left before the right, a conjunction on the
   right before the left."
  [context [a type-a] [b type-b] at]
  (cond
    (= :union (:kind type-a)) (every-gap (map #(gap* context % b at) (:forms type-a)))
    (= :members (:kind type-a)) (members-gap context (:members type-a) b at)
    (= :all (:kind type-b)) (every-gap (map #(gap* context a % at) (:forms type-b)))
    (= :union (:kind type-b)) (some-gap (map #(gap* context a % at) (:forms type-b)))
    (= :all (:kind type-a)) (some-gap (map #(gap* context % b at) (:forms type-a)))
    :else ::none))

(defn- gap*
  "`gap` of the forms `a` and `b`. A pair met again below itself (`:above`)
   comes from a type that names itself, and is not shown."
  [{:keys [sub super above] :as context} a b at]
  (if (same? context a b)
    []
    (when-not (contains? above [a b])
      (let [context (update context :above conj [a b])
            type-a (reading sub a)
            type-b (reading super b)
            composite (composite-gap context [a type-a] [b type-b] at)]
        (cond
          (= :any (:kind type-b)) []
          (not= ::none composite) composite
          (= (:kind type-a) (:kind type-b)) (one-kind-gap context type-a type-b at)
          :else nil)))))

(defn gap
  "What is left to show for every value of the schema `a`, read in the type
   table `sub`, to be a value of `b`, read in `super`. `at` is the Expr that
   reads the value. See the namespace docstring for the answer."
  [[sub a] [super b] at]
  (gap* {:sub sub :super super :above #{}} a b at))

(defn recursive?
  "True when `form` names a type of `table` that names itself, directly or
   through others: `gap` compares two of those only by their form."
  [table form]
  (boolean (some #(contains? (named-types table (get-in table [% :schema])) %)
                 (named-types table form))))
