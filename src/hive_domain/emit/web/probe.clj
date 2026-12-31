(ns hive-domain.emit.web.probe
  "Which values of its types a machine is worth asking about, beside the ones of
   its check scope: both sides of the comparisons it makes, the limits of every
   field, and a few values drawn between them. A text that writes 3999 where the
   model says 2000 answers every case of a small check scope as the model does.

   A sample. Around a point, one field is moved at a time to where its
   comparison's two sides are equal: by the gap between them, and by the gap
   divided by the factor of the field and rounded to both sides, then one less
   and one more; the search starts again
   from each point it found until nothing new appears, so a threshold behind
   another one is reached from the state where the other holds, and a sum of
   fields is solved for each one. The points beside a starting point are all
   kept; the search on from them stops at `near-cases-limit` points, and `around`
   says `:capped? true` when it did. What a sample still misses: a text wrong only
   between two drawn values, a comparison solved by a product of two fields
   (neither side is linear in one field), and a wrong constant that only the
   search past the cap would reach.

   A POINT is `{:state value :input value}`, or `{:state value}` for what reads
   no input. RECORDS holds the record model of each of its roots.

   Pure, and the same on every run: what is drawn is drawn from a fixed seed."
  (:require [hive-domain.emit.web.types :as types]
            [hive-domain.expr :as expr]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private small-span
  "An int field whose limits are at most this far apart is tried with each value."
  8)

(def ^:private drawn-per-field 3)

(def ^:private record-limit
  "Most records built from the choices of one record type."
  512)

(def ^:private point-limit
  "Most points `anywhere` answers."
  20000)

;; --- the values of one field ---------------------------------------------------

(defn- drawn
  "Integers between the limits of the field, always the same for one key."
  [{:keys [key min max]}]
  (let [random (java.util.Random. (.hashCode ^String (name key)))]
    (vec (repeatedly drawn-per-field #(+' min (mod (.nextLong random) (inc' (-' max min))))))))

(defn- choices
  "The values of `field` to try: near its limits, near zero, and drawn."
  [{:keys [kind min max members] :as field}]
  (case kind
    :int (if (<= (-' max min) small-span)
           (vec (range min (inc max)))
           (into [] (comp (filter #(<= min % max)) (distinct))
                 (into [min (inc min) -1 0 1 (dec max) max] (drawn field))))
    :bool [false true]
    :enum (vec members)))

;; --- anywhere in the types -------------------------------------------------------

(defn- shuffled [xs]
  (let [shuffled (java.util.ArrayList. ^java.util.Collection xs)]
    (java.util.Collections/shuffle shuffled (java.util.Random. 0))
    (vec shuffled)))

(defn- combinations
  "One element of each of the vectors `choices`, in every way and in a mixed
   order, or `limit` seeded draws when there are more ways than that."
  [limit choices]
  (if (<= (reduce *' (map count choices)) limit)
    (shuffled (reduce (fn [chosen choice] (for [head chosen x choice] (conj head x)))
                      [[]] choices))
    (let [random (java.util.Random. 0)]
      (distinct (repeatedly limit (fn [] (mapv #(nth % (.nextInt random (count %))) choices)))))))

(defn- values-of
  "The values `declared` for `record`, and records of the choices of its fields."
  [{:keys [fields]} declared]
  (into (vec declared)
        (comp (map #(zipmap (map :key fields) %)) (remove (set declared)))
        (combinations record-limit (mapv choices fields))))

(defn anywhere
  "Points of `records` with every field at one of its choices. `declared` holds
   the values each root is declared with, tried as they are."
  [records declared]
  (let [roots (vec (keys records))]
    (map #(zipmap roots %)
         (combinations point-limit
                       (mapv #(values-of (get records %) (get declared %)) roots)))))

;; --- around a point ----------------------------------------------------------------

(defn- parts [expression]
  (tree-seq #(and (vector? %) (not= :literal (first %))) rest expression))

(defn- comparisons
  "The pairs of operands that some part of `expression` compares."
  [expression]
  (mapcat (fn [part]
            (when (vector? part)
              (let [[operator & operands] part]
                (case operator
                  (:= :not= :< :<= :> :>= :min :max) (partition 2 1 operands)
                  :in (let [[element members] operands]
                        (map #(vector element %) (if (vector? members) (second members) members)))
                  nil))))
          (parts expression)))

(defn- fields-by-path [records]
  (into {} (for [[root {:keys [fields]}] records field fields] [[root (:key field)] field])))

(defn- read-by [expressions]
  (distinct (mapcat expr/read-paths expressions)))

(defn- gap-of
  "The difference of the two sides of `comparison` at `point`, or nil when
   either side is not an integer."
  [comparison point]
  (let [[a b] (map #(expr/evaluate % point) comparison)]
    (when (and (integer? a) (integer? b))
      (-' a b))))

(defn- factor-of
  "How far one step of the field at `path` moves the two sides of `comparison`
   apart: the gap at the next value of the field less the gap at `point`."
  [comparison point path]
  (let [here (gap-of comparison point)
        after (gap-of comparison (assoc-in point path (inc' (get-in point path))))]
    (when (and here after)
      (-' after here))))

(defn- rounded
  "The floor and the ceiling of `numerator` over `denominator`, both integers,
   exact: one value when it divides."
  [numerator denominator]
  (let [[num den] (if (neg? denominator)
                    [(-' numerator) (-' denominator)]
                    [numerator denominator])
        q (quot num den)
        r (rem num den)]
    (cond
      (zero? r) [q q]
      (neg? num) [(dec' q) q]
      :else [q (inc' q)])))

(defn- distances
  "How far to move the field at `path` so that the two sides of `comparison` may
   meet, from `point`: the whole gap between them, and the gap divided by the
   factor of the field, rounded to both sides; each in both directions. The whole
   gap is kept for a field whose first step moves nothing, as on the flat side of
   a `:max`, where there is no factor to divide by. Nil when a side is no integer."
  [comparison point path]
  (when-let [here (gap-of comparison point)]
    (let [factor (factor-of comparison point path)
          divided (when (and factor (not (zero? factor)))
                    (concat (rounded (-' here) factor) (rounded here factor)))]
      (distinct (concat [(-' here) here] divided (map -' divided))))))

(defn- across
  "`point` with each integer that `comparison` reads moved by each of its
   `distances`, one less and one more, as far as its type goes: to where both
   sides are equal when the comparison is linear in that field, and by the whole
   gap in any case."
  [by-path comparison point]
  (for [path (read-by comparison)
        :let [field (by-path path)]
        :when (= :int (:kind field))
        distance (distances comparison point path)
        near [-1 0 1]
        :let [value (+' (get-in point path) distance near)]
        :when (types/value? field value)]
    (assoc-in point path value)))

(defn- one-changed
  "`point` with one field of `paths` at another of its choices."
  [by-path paths point]
  (for [path paths
        value (choices (by-path path))
        :when (not= value (get-in point path))]
    (assoc-in point path value)))

(def near-cases-limit
  "The number of points at which `around` stops searching on from the points it
   found. The points beside a starting point itself are all answered, also when
   they alone are more than this. When the search reaches the limit `:capped?` is
   true, so a caller can say the sample was cut short instead of letting it pass
   silently."
  6000)

(defn- seeds-of
  "The points beside each of `points`: both sides of each comparison one field can
   reach, then each field at another of its choices. The points themselves are left
   out."
  [{:keys [by-path paths compared]} points]
  (into [] (comp (distinct) (remove (set points)))
        (concat (for [point points comparison compared
                      moved (across by-path comparison point)]
                  moved)
                (mapcat #(one-changed by-path paths %) points))))

(defn- search-near
  "The points `seeds` reach through `compared`, `seen` holding the starts and
   the seeds, as `{:points [..] :capped? bool}`. Every seed is answered; the
   search adds to them up to `limit` points in all, and `:capped?` is true when
   the limit stopped it."
  [{:keys [by-path compared]} seeds seen limit]
  (loop [order seeds seen seen at 0]
    (cond
      (<= limit (count order)) {:points (vec (take (max limit (count seeds)) order)) :capped? true}
      (< at (count order))
      (let [fresh (into [] (comp (distinct) (remove seen))
                        (mapcat #(across by-path % (nth order at)) compared))]
        (recur (into order fresh) (into seen fresh) (inc at)))
      :else {:points (vec order) :capped? false})))

(defn- near
  "The points beside `points` that `expressions` may tell apart, as
   `{:points [..] :capped? bool}`: all points beside a start, whatever `limit`
   says, then both sides of a comparison reached from every point found, each one
   taken in the order it was found, until nothing new appears. The starts
   themselves are left out. `:capped?` is true when `limit` stopped the search,
   with points still to visit."
  [context points limit]
  (let [seeds (seeds-of context points)]
    (search-near context seeds (into (set points) seeds) limit)))

(defn around
  "Points of `records` near each of `points` that `expressions` may tell apart, as
   `{:points [..] :capped? bool}`: both sides of each comparison they make, and
   each field they read at the other choices of its type. These are always all
   answered. The search then starts again from the points it found until nothing
   new appears, so a comparison that another one hides is reached from the state
   where the other holds; it stops at `near-cases-limit` points in all. `:capped?`
   is true when that limit stopped the search, and is never silent."
  [records expressions points]
  (let [by-path (fields-by-path records)
        paths (filter by-path (read-by expressions))
        compared (distinct (mapcat comparisons expressions))]
    (near {:by-path by-path :paths paths :compared compared}
          points near-cases-limit)))

(defn spread
  "At most `limit` of `xs`, evenly over all of them."
  [limit xs]
  (let [xs (vec xs)]
    (into [] (comp (take-nth (max 1 (quot (count xs) (max 1 limit)))) (take limit)) xs)))
