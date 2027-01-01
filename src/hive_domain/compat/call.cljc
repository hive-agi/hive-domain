(ns hive-domain.compat.call
  "What the precondition of a caller says of its calls: whether there can be one
   at all, and what of it still holds when the call has returned."
  (:require [hive-domain.expr :as expr]
            [hive-domain.lower.bounds :as bounds]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- conjuncts
  "The assertions `expression` is the conjunction of, each with its quantifiers
   expanded: `:every` is the conjunction of its instances. One that cannot be
   expanded stays as it is written."
  [expression]
  (let [conjunction? #(and (vector? %) (= :and (first %)))
        expanded (if (conjunction? expression) expression (expr/unrolled expression))]
    (cond
      (conjunction? expanded) (into [] (mapcat conjuncts) (rest expanded))
      (map? expanded) [expression]
      :else [expanded])))

;; ---------------------------------------------------------- after the call

(defn- bears?
  "True when `conjunct` reads one of `names`, or is a constant other than true."
  [names conjunct]
  (let [read (expr/variables-in conjunct)]
    (if (empty? read) (not (true? conjunct)) (boolean (some names read)))))

(defn kept
  "The conjuncts of the precondition `pre` that hold after the call too and bear
   on `names`: `usable?` says which can be stated of names the call leaves
   alone, and each shares a name with `names` or with another conjunct kept. The
   rest is left out, which makes the premise weaker and never wrong."
  [pre usable? names]
  (loop [found []
         names (set names)
         left (filter usable? (conjuncts pre))]
    (let [{near true far false} (group-by #(bears? names %) left)]
      (if (seq near)
        (recur (into found near) (into names (mapcat expr/variables-in) near) far)
        found))))

;; ------------------------------------------------------- no call possible

(def valuation-limit
  "Most valuations `impossible?` evaluates. Past it the answer is not known."
  10000)

(defn- interval-values
  "The integers of a closed interval, nil when it is open or too large."
  [{:keys [min max]}]
  (when (and min max (< (- (double max) (double min)) valuation-limit))
    (mapv #(+ min %) (range (inc (- max min))))))

(defn- known-axes
  "Path -> every value it can have, for `paths` of the names one table types;
   nil when they are not all known. A path that is no integer and no member of a
   closed type, or that may be absent, is not known."
  [{:keys [types params]} paths]
  (let [members (bounds/encodings types params paths)
        intervals (bounds/of-paths types params paths)
        axes (into {} (map (juxt identity #(or (get members %)
                                               (interval-values (get intervals %)))))
                   paths)]
    (when (or (empty? paths)
              (and (every? some? (vals axes))
                   (nil? (bounds/type-refusal types params members paths))))
      axes)))

(defn- axes-of
  "Path -> every value it can have, for all paths `assertion` reads, each in the
   first of `tables` that types its name; nil when they are not all known."
  [tables assertion]
  (let [paths (expr/read-paths assertion)
        table-of (fn [[x]] (first (filter #(contains? (:params %) x) tables)))
        found (for [[table read] (group-by table-of paths)]
                (when table (known-axes table (set read))))]
    (when (every? some? found) (into {} found))))

(defn- few-enough? [axes]
  (>= valuation-limit
      (reduce (fn [size values] (min (inc valuation-limit) (* size (count values))))
              1 (vals axes))))

(defn- environments [axes]
  (reduce (fn [found [path values]]
            (for [environment found value values] (assoc-in environment path value)))
          [{}] axes))

(defn- may-hold?
  "False only when one of `assertions` is evaluated to false. A fault, or an
   evaluation that raises, decides nothing."
  [assertions environment]
  (try (not-any? #(false? (expr/evaluate % environment)) assertions)
       (catch #?(:clj Exception :cljs :default) _ true)))

(defn- never-holds?
  "True when `assertions` hold together for no values of `axes`, few enough to
   try."
  [assertions axes]
  (and (few-enough? axes)
       (not-any? #(may-hold? assertions %) (environments axes))))

(defn- without-values?
  "True when the bounds of a parameter's own type exclude each other."
  [{:keys [types params]}]
  (boolean (some (fn [{:keys [min max]}] (and min max (< max min)))
                 (vals (bounds/of-paths types params (map vector (keys params)))))))

(defn- contradictory?
  "True when `premise` is seen to hold for no values of the types that `tables`,
   each `{:types :params}`, give its names, as `impossible?` describes it."
  [tables premise]
  (let [known (keep (fn [assertion]
                      (when-let [axes (axes-of tables assertion)] [assertion axes]))
                    (conjuncts premise))]
    (or (boolean (some (fn [[assertion axes]] (never-holds? [assertion] axes)) known))
        (never-holds? (map first known) (into {} (map second) known)))))

(defn impossible?
  "True when no values of the declared types meet the precondition of `caller`,
   so that it never calls. Only the conjuncts whose paths all have finitely many
   values are evaluated: each alone, then all of them together, and neither when
   that takes more than `valuation-limit` valuations. A parameter whose type has no
   values is enough. False also when that decided nothing."
  [caller]
  (or (without-values? caller) (contradictory? [caller] (get caller :pre true))))

(defn ending
  "`half`, the post half of a pair, refused with `:no-possible-end` when `premise`
   is seen to hold for no values of the types it is read under (`impossible?`):
   whatever the caller asked for would follow from it. The names of each table of
   `:reads` are tried alone, then those of all tables together, where
   `valuation-limit` counts the values of the parameters times those of the
   answer. A parameter has one value before the call and after it, so a provider
   that promises another one never ends."
  [{:keys [refusal reads] :as half} premise]
  (cond-> half
    (and (nil? refusal)
         (or (some without-values? reads)
             (some #(contradictory? [%] premise) reads)
             (contradictory? reads premise)))
    (assoc :refusal {:reason :no-possible-end})))
