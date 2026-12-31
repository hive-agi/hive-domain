(ns hive-domain.lower.cases
  "Rewrite chained comparisons and conditional terms into the connective
   fragment: expressions of the same language with the same value under
   `hive-domain.expr/evaluate`.

   - A chained comparison is the conjunction of its adjacent pairs:
     `[:< a b c]` is `[:and [:< a b] [:< b c]]`. `[:not= a b c]` is
     `[:not [:= a b c]]`, as `clojure.core/not=` reads it: not all equal.
   - `[:min a b]` is `[:if [:<= a b] a b]` and `[:max a b]` is
     `[:if [:>= a b] a b]`; more arguments fold from the left.
   - An atomic proposition P holding a conditional term `[:if c a b]` is the
     case split `[:and [:implies c P[a]] [:implies [:not c] P[b]]]`, and an
     `:if` in the place of a proposition splits the same way.

   Each split is exact for both values of `c`; nothing is approximated. An
   atom with k conditional terms becomes 2^k cases.")

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def comparisons
  "Comparison operators whose chains are conjunctions of adjacent pairs."
  #{:= :< :<= :> :>=})

(def ^:private connectives #{:and :or :not :implies})

(def ^:private arithmetic #{:+ :- :*})

(def ^:private extremum
  "`:min` / `:max` -> the comparison under which the first argument is kept."
  {:min :<= :max :>=})

(defn- operator [expression] (when (vector? expression) (first expression)))

(defn- as-conditional
  "`[:min a b & more]` / `[:max ...]` as nested two-argument `:if`; an `:if`
   as itself."
  [[op & args :as term]]
  (if (= :if op)
    term
    (reduce (fn [a b] [:if [(extremum op) a b] a b]) args)))

(defn- conditional-in
  "The first conditional term in term position among `terms`, or nil."
  [terms]
  (some (fn [term]
          (let [op (operator term)]
            (cond
              (or (= :if op) (extremum op)) term
              (arithmetic op) (conditional-in (rest term))
              :else nil)))
        terms))

(defn- replaced
  "`term` with `target` replaced by `value` in term position."
  [term target value]
  (cond
    (= term target) value
    (arithmetic (operator term))
    (into [(operator term)] (map #(replaced % target value)) (rest term))
    :else term))

(defn- case-split
  [c then else]
  [:and [:implies c then] [:implies [:not c] else]])

(defn chain
  "A comparison of three or more arguments as the conjunction of its adjacent
   pairs, `:not=` as the negation of the `:=` chain; anything else unchanged."
  [[op & args :as expression]]
  (cond
    (< (count args) 3) expression
    (= :not= op) [:not (into [:=] args)]
    (comparisons op) (into [:and] (map (fn [[a b]] [op a b])) (partition 2 1 args))
    :else expression))

(defn- term-count
  "How many leading arguments of the atom `[op & args]` are terms: `:in`
   reads only its first, the collection is a literal."
  [[op & args]]
  (if (= :in op) 1 (count args)))

(defn- substituted
  "The atom `expression` with `target` replaced by `value` in its terms."
  [[op & args :as expression] target value]
  (let [n (term-count expression)]
    (into [op] (concat (map #(replaced % target value) (take n args))
                       (drop n args)))))

(declare proposition)

(defn- atom-split
  "The atom `expression` with its first conditional term split into cases,
   or nil when it holds none."
  [[_ & args :as expression]]
  (when-let [found (conditional-in (take (term-count expression) args))]
    (let [[_ c a b] (as-conditional found)]
      (proposition (case-split c
                               (substituted expression found a)
                               (substituted expression found b))))))

(defn- binary
  "`[:min a b c]` / `[:max ...]` folded to two-argument applications from the
   left; a chain rewritten by `chain` with its parts rewritten again;
   anything else unchanged."
  [[op & args :as expression]]
  (let [chained (chain expression)]
    (cond
      (not= chained expression) (into [(first chained)] (map binary) (rest chained))
      (and (extremum op) (< 2 (count args))) (reduce (fn [a b] [op a b]) args)
      :else expression)))

(defn unchained
  "Rewrite comparison chains and variadic extrema recursively. A binder
   starts with a non-operator keyword, so binary preserves its shape."
  [expression]
  (if (and (vector? expression) (not= :literal (first expression)))
    (binary (into [(first expression)] (map unchained) (rest expression)))
    expression))

(def ^:private proposition-operators
  "Operators whose application denotes a proposition (a Boolean value)."
  #{:= :not= :< :<= :> :>= :and :or :not :implies :in})

(defn- proposition-operand?
  [x]
  (and (vector? x) (contains? proposition-operators (first x))))

(declare proposition)

(defn- operands-rewritten
  "A comparison with each proposition-sorted operand rewritten as a
   proposition, so a conditional term inside it is split before the Ansatz
   lowering reads it; anything else unchanged."
  [[op & args :as expression]]
  (if (some proposition-operand? args)
    (into [op] (map (fn [a] (if (proposition-operand? a) (proposition a) a))
                    args))
    expression))

(defmulti ^:private rewrite
  "One rewriting step on a proposition by its operator."
  operator)

(defmethod rewrite :default [expression] expression)

(defmethod rewrite :if [[_ c a b]]
  (case-split (proposition c) (proposition a) (proposition b)))

(doseq [op connectives]
  (defmethod rewrite op [[op & args]]
    (into [op] (map proposition) args)))

(doseq [op (conj comparisons :not= :in)]
  (defmethod rewrite op [expression]
    (let [expression (operands-rewritten expression)
          chained (chain expression)]
      (if (= chained expression)
        (or (atom-split expression) expression)
        (proposition chained)))))

(doseq [quantifier [:every :some]]
  (defmethod rewrite quantifier [[op binder body]]
    [op (unchained binder) (proposition body)]))

(defn proposition
  "`expression`, read as a proposition, with every chained comparison and
   conditional term rewritten into connectives (see the namespace doc). A
   quantifier's body is rewritten as a proposition and its binder name is
   left alone."
  [expression]
  (rewrite expression))
