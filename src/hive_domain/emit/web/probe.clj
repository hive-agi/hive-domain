(ns hive-domain.emit.web.probe
  "Which values of its types a machine is worth asking about, beside the ones of
   its check scope: both sides of the comparisons it makes, the limits of every
   field, and a few values drawn between them. A text that writes 3999 where the
   model says 2000 answers every case of a small check scope as the model does.

   A sample: one field is moved at a time, by the distance between the two sides. A
   threshold behind another one, and the edge of a comparison that multiplies the
   field, are not reached.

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

(defn- across
  "`point` with each integer that `comparison` reads moved to where both sides are
   equal, one less and one more, as far as its type goes."
  [by-path comparison point]
  (let [[a b] (map #(expr/evaluate % point) comparison)]
    (when (and (integer? a) (integer? b))
      (for [path (read-by comparison)
            :let [field (by-path path)]
            :when (= :int (:kind field))
            distance (distinct [(-' b a) (-' a b)])
            near [-1 0 1]
            :let [value (+' (get-in point path) distance near)]
            :when (types/value? field value)]
        (assoc-in point path value)))))

(defn- one-changed
  "`point` with one field of `paths` at another of its choices."
  [by-path paths point]
  (for [path paths
        value (choices (by-path path))
        :when (not= value (get-in point path))]
    (assoc-in point path value)))

(defn around
  "Points of `records` near each of `points` that `expressions` may tell apart:
   both sides of each comparison one field can reach, and each field they read at
   its choices."
  [records expressions points]
  (let [by-path (fields-by-path records)
        paths (filter by-path (read-by expressions))
        compared (distinct (mapcat comparisons expressions))]
    (distinct (concat (for [point points comparison compared
                            moved (across by-path comparison point)]
                        moved)
                      (mapcat #(one-changed by-path paths %) points)))))

(defn spread
  "At most `limit` of `xs`, evenly over all of them."
  [limit xs]
  (let [xs (vec xs)]
    (into [] (comp (take-nth (max 1 (quot (count xs) (max 1 limit)))) (take limit)) xs)))
