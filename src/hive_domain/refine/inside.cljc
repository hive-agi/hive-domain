(ns hive-domain.refine.inside
  "The writes of a refinement tree whose value the types do not already keep
   inside the type of the variable written.

   A side condition is proven for values inside the declared types, so a write
   of another value would make the conditions after it say nothing. `writes`
   states, for each statement that writes, that the values are inside. What it
   states of a type is what a condition may assume of it: the bounds of an
   integer, the members of an enum or a Boolean
   (`hive-domain.lower.bounds`). A parameter of a called contract counts as
   written with its argument."
  (:require [hive-domain.expr :as expr]
            [hive-domain.lower.bounds :as bounds]
            [hive-domain.refine.shape :as shape]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn validator
  "The predicate of `type` over the normalized `types`, nil when neither they
   nor Malli know it."
  [types type]
  (try (m/validator type {:registry (merge (m/default-schemas) (update-vals types :schema))})
       (catch #?(:clj Exception :cljs :default) _ nil)))

;; ------------------------------------------------------ inside one type

(def ^:private unknown ::unknown)

(defn- among
  "That `value`, of shape `found`, is one of `members`."
  [members {:keys [kind] :as found} value]
  (let [kept (filterv (fn [one] (some #(= one %) members)) (:members found))]
    (cond
      (= :int kind) [:in value (into #{} (filter integer?) members)]
      (not= :members kind) unknown
      (= kept (:members found)) true
      (empty? kept) false
      (not-every? boolean? (:members found)) [:in value (set kept)]
      (= [true] kept) value
      :else [:not value])))

(defn- at-least? [limit x] (or (nil? limit) (and (some? x) (<= limit x))))
(defn- at-most? [limit x] (or (nil? limit) (and (some? x) (<= x limit))))

(defn- between
  "That `value`, of shape `found`, is inside the bounds of an integer type."
  [{lo :min hi :max} {:keys [kind members] :as found} value]
  (cond
    (= :members kind)
    (among (filterv #(and (integer? %) (at-least? lo %) (at-most? hi %)) members) found value)
    (not= :int kind) unknown
    :else (let [open (cond-> []
                       (not (at-least? lo (:min found))) (conj [:>= value lo])
                       (not (at-most? hi (:max found))) (conj [:<= value hi]))]
            (case (count open)
              0 true
              1 (first open)
              (into [:and] open)))))

(defn- anything? [types type]
  (boolean (some #{:any 'any?} (take (+ 2 (count types))
                                     (iterate #(get-in types [% :schema]) type)))))

(defn- literal
  "`[value]` when `expression` is a literal, else nil."
  [expression]
  (cond (not (vector? expression)) [expression]
        (= :literal (first expression)) [(second expression)]))

(defn- literal-inside [types type value]
  (if-let [valid? (validator types type)] (boolean (valid? value)) unknown))

(defn- read-inside
  "`inside` for a value that is computed or read."
  [{:keys [types] :as ctx} type value]
  (let [found (shape/shape ctx value)
        members (bounds/members types type)]
    (cond
      members (among members found value)
      (bounds/type-refusal types {:x type} {} [[:x]]) unknown
      :else (between (bounds/interval types type) found value))))

(declare inside)

(defn- branch-inside [ctx type [_ c then else]]
  (let [a (inside ctx type then) b (inside ctx type else)]
    (cond (or (= unknown a) (= unknown b)) unknown
          (= true a b) true
          :else [:if c a b])))

(defn- inside
  "The proposition that `value` is inside `type`: true when the types already
   say so, `::unknown` when it cannot be stated."
  [{:keys [types vars] :as ctx} type value]
  (let [[op x] (when (vector? value) value)]
    (cond
      (and op (not (shape/computable? ctx value))) unknown
      (or (anything? types type) (and (= :var op) (= type (get vars x)))) true
      (literal value) (literal-inside types type (first (literal value)))
      (= :if op) (branch-inside ctx type value)
      :else (read-inside ctx type value))))

;; ------------------------------------------------------------ the writes

(defn- stated
  "The row of one statement that gives the variables of `written` their values
   from a state where `pre` holds, as a vector of none or one."
  [{:keys [vars] :as ctx} pre path written]
  (let [open (for [[x value] (sort-by key written)
                   :let [type (get vars x)
                         proposition (if type (inside ctx type value) true)]
                   :when (not (true? proposition))]
               {:variable x :type type :value value :inside proposition})
        refused (first (filter #(= unknown (:inside %)) open))]
    (cond
      (empty? open) []
      refused [{:path path :refusal (assoc (dissoc refused :inside)
                                           :reason :value-not-comparable-with-type)}]
      :else [{:path path :expression [:implies pre (if (next open)
                                                     (into [:and] (map :inside) open)
                                                     (:inside (first open)))]}])))

(defn- call-writes
  "Variable -> value for a call: what the effect of its contract writes, the
   target of `:into`, and each parameter with its argument."
  [{:keys [params effect result]} args target]
  (let [actuals (select-keys args params)]
    (into actuals
          (update-vals (cond-> (or effect {}) target (assoc target result))
                       #(expr/substitute % actuals)))))

(declare walk)

(defn- walk-case [ctx pre [_ & branches] path]
  (mapcat (fn [i [guard s]] (walk ctx [:and pre guard] s (conj path (inc i))))
          (range) branches))

(defn- walk
  "The rows of `stmt` from a state where `pre` holds. The body of a loop is at
   the path of its `:inv` conditions."
  [ctx pre [tag a b c d :as stmt] path]
  (case tag
    :assign (stated ctx pre path a)
    :seq (concat (walk ctx pre a (conj path 1)) (walk ctx b c (conj path 3)))
    :case (walk-case ctx pre stmt path)
    :loop (walk ctx [:and (:inv a) (:guard a)] (:body a) (conj path :inv))
    :call (stated ctx pre path (call-writes (get-in ctx [:contracts a]) b d))
    :weaken (walk ctx a b (conj path 2))
    :strengthen (walk ctx pre b (conj path 2))
    []))

(defn result-refusal
  "Why the `result` of a tree cannot carry a stamp, as a vector of none or one
   row `{:path [:result] :refusal}`: the types let it be nil. `ctx` is read as by
   `writes`."
  [ctx result]
  (if (shape/valued? ctx result)
    []
    [{:path [:result] :refusal {:reason :result-can-be-nil :value result}}]))

(defn writes
  "One row per statement of `triple` that writes a value its types do not keep
   inside, in the order of the tree: `{:path :expression}`, or `{:path
   :refusal}` for a value that cannot be compared with the type. `ctx` is
   `{:types :vars :contracts}`: the normalized types, variable -> type and
   op -> contract."
  [ctx {:keys [pre stmt]}]
  (vec (walk ctx pre stmt [])))

(m/=> writes [:=> [:cat :map :map] [:vector [:map [:path vector?]]]])
