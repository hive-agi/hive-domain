(ns hive-domain.emit.go.order
  "The order clause: when a transition's cases cover every value of its type,
   not only the check scope.

   An expression built only from reads, boolean and enum literals, `min`,
   `max`, `if`, comparisons and the connectives, with NO integer literal and
   NO `+ - *`, only ever compares and selects the integers it reads. Its
   answer therefore commutes with every strictly increasing map of those
   integers: it depends only on their weak order pattern and on the boolean
   and enum values read. If the exported cases of a transition realise every
   such combination, the cases decide the transition for every value of the
   type. `order-clause` checks both halves; the header claims it only when
   both hold."
  (:require [hive-domain.expr :as expr]
            [hive-domain.declared :as declared]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def order-operators
  "The operators an order-invariant expression may use."
  #{:literal :var :get :min :max :if := :not= :< :<= :> :>= :and :or :not :implies :in})

(defn- literal-values
  "Every literal value in `x`, as the model reads it. A collection literal,
   bare (`#{2}` under `:in`) or wrapped (`[:literal #{2}]`), counts as its
   members, and a member is a VALUE, never an expression (`expr/evaluate`
   does not evaluate inside it): an integer inside a set is an integer
   literal, and a vector inside a set is a vector literal."
  [x]
  (letfn [(members [v] (if (and (coll? v) (not (vector? v))) (seq v) [v]))]
    (cond
      (and (coll? x) (not (vector? x))) (seq x)
      (not (vector? x)) [x]
      (= :literal (first x)) (members (second x))
      (#{:var :get} (first x)) []
      :else (mapcat literal-values (rest x)))))

(defn order-invariant?
  "Only operators in `order-operators`, with boolean or keyword literals.
   Collection operations are outside the order fragment regardless of source."
  [x]
  (and (every? order-operators (expr/operators-in x))
       (not-any? #(or (integer? %) (coll? %)) (literal-values x))))

(defn fubini
  "The number of weak orders of `k` elements (ordered set partitions)."
  [k]
  (letfn [(binomial [n r] (reduce (fn [acc i] (/ (* acc (- n i)) (inc i))) 1 (range r)))]
    (reduce (fn [table n]
              (conj table (reduce + (map #(* (binomial n %) (table (- n %))) (range 1 (inc n))))))
            [1] (range 1 (inc k)))))

(defn weak-order
  "The weak order pattern of the integers `xs`: each replaced by its rank
   among their distinct values."
  [xs]
  (let [rank (zipmap (sort (distinct xs)) (range))]
    (mapv rank xs)))

(defn- read-fields
  "`[[root field-model] ...]` of every field the guard or an update of the
   transition reads. A field nobody reads is carried over unchanged, which
   commutes with every map, so it takes no part in the order pattern."
  [{:keys [state-record input-record]} expressions]
  (let [read (into #{} (mapcat expr/read-paths) expressions)]
    (concat (keep #(when (read [:state (:key %)]) [:state %]) (:fields state-record))
            (keep #(when (read [:input (:key %)]) [:input %]) (:fields input-record)))))

(defn- finite-size [{:keys [kind members]}]
  (case kind :bool 2 :enum (count members)))

(defn- signature
  "The order signature of one case: the boolean and enum values read, and
   the weak order pattern of the integers read."
  [fields {:keys [state input]}]
  (let [value (fn [[root {:keys [key]}]] (get (if (= :state root) state input) key))
        ints (filter #(= :int (:kind (second %))) fields)
        finite (remove #(= :int (:kind (second %))) fields)]
    [(mapv value finite) (weak-order (mapv value ints))]))

(defn required-signatures
  "How many order signatures the read `fields` have: the product of the
   boolean and enum sizes times the weak orders of the ints."
  [fields]
  (let [models (map second fields)
        ints (count (filter #(= :int (:kind %)) models))]
    (* (reduce * 1 (map finite-size (remove #(= :int (:kind %)) models)))
       (nth (fubini ints) ints))))

(defn- updates-fit?
  "True when every int update of `t` provably lands inside its field type,
   so the Go step never answers the next-state error."
  [{:keys [updates state-record]}]
  (every? (fn [{:keys [field-key lo hi]}]
            (let [{:keys [kind min max]} (some #(when (= field-key (:key %)) %)
                                               (:fields state-record))]
              (or (not= :int kind) (and (<= min lo) (<= hi max)))))
          updates))

(defn order-clause
  "Whether the cases of transition `declaration` decide it for every value
   of its type: `{:holds? bool :reason kw :realised n :required n}`."
  [declaration t cases]
  (let [expressions (cons (declared/guard declaration false) (vals (:updates declaration)))
        fields (read-fields t expressions)
        realised (count (distinct (map #(signature fields %) cases)))
        required (required-signatures fields)]
    (cond
      (not-every? order-invariant? expressions)
      {:holds? false :reason :not-order-invariant}
      (not (updates-fit? t)) {:holds? false :reason :update-may-leave-type}
      (< realised required)
      {:holds? false :reason :order-patterns-missing :realised realised :required required}
      :else {:holds? true :reason :every-order-pattern :realised realised :required required})))
