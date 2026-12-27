(ns hive-domain.core.bounds-equality-test
  "`hive-domain.lower.bounds` answers for every corpus type and every path
   exactly what the form-reading reader answered before it, and answers it
   through the neutral type.

   The old answer is computed in this run by private copies of the old
   functions, kept here whole. Nothing falls back: an `:opaque` part is read off
   the form it keeps, which is the whole of the old vocabulary."

  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.adapter.malli :as malli]
            [hive-domain.core.bounds :as neutral]
            [hive-domain.lower.bounds :as bounds]
            [hive-domain.neutral-corpus :as corpus]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; --- the old functions, kept whole ------------------------------------------------------

(def ^:private named
  {:nat-int {:min 0} 'nat-int? {:min 0} nat-int? {:min 0}
   :pos-int {:min 1} 'pos-int? {:min 1} pos-int? {:min 1}})

(defn- properties [form]
  (when (and (vector? form) (map? (second form))) (second form)))

(defn- children [form]
  (if (properties form) (drop 2 form) (rest form)))

(defn- resolved [types form]
  (loop [form form seen #{}]
    (cond
      (contains? seen form) nil
      (and (keyword? form) (contains? types form))
      (recur (:schema (get types form)) (conj seen form))
      :else form)))

(defn- entry [form key]
  (some (fn [child] (when (and (vector? child) (= key (first child))) (peek child)))
        (children form)))

(defn- schema-at [types form keys]
  (let [form (resolved types form)]
    (cond
      (empty? keys) form
      (and (vector? form) (= :map (first form))) (recur types (entry form (first keys)) (rest keys))
      (and (vector? form) (= :and (first form))) (recur types (first (children form)) keys)
      :else nil)))

(defn- tighter [a b]
  (cond-> {}
    (or (:min a) (:min b)) (assoc :min (reduce max (keep :min [a b])))
    (or (:max a) (:max b)) (assoc :max (reduce min (keep :max [a b])))))

(defn- legacy-interval [types form]
  (let [form (resolved types form)]
    (cond
      (contains? named form) (get named form)
      (and (vector? form) (= :int (first form))) (select-keys (properties form) [:min :max])
      (and (vector? form) (= :and (first form)))
      (reduce tighter {} (map #(legacy-interval types %) (children form)))
      :else {})))

(defn- legacy-of-paths [types params paths]
  (into {}
        (keep (fn [[parameter & keys :as path]]
                (when-let [type-id (get params parameter)]
                  (let [found (legacy-interval types (schema-at types type-id keys))]
                    (when (seq found) [path found])))))
        paths))

(defn- legacy-members [types form]
  (let [form (resolved types form)]
    (cond
      (contains? #{:boolean 'boolean? boolean?} form) [false true]
      (and (vector? form) (= :enum (first form)))
      (let [found (vec (children form))]
        (when (and (seq found) (apply distinct? found)) found))
      :else nil)))

(defn- legacy-encodings [types params paths]
  (into {}
        (keep (fn [[parameter & keys :as path]]
                (when-let [type-id (get params parameter)]
                  (when-let [found (legacy-members types (schema-at types type-id keys))]
                    [path found]))))
        paths))

;; --- the comparison --------------------------------------------------------------------

(defn- entries
  "The `[key value]` entries of a `:map` form, from the form itself."
  [form]
  (when (and (vector? form) (= :map (first form)))
    (filter vector? (if (map? (second form)) (drop 2 form) (rest form)))))

(defn- field-keys [form] (map first (entries form)))

(defn- field-keys-index
  "`[type-id key]` -> the type id the entry's value names."
  [spec]
  (into {}
        (for [[type-id definition] (:types spec)
              entry (entries (:schema definition))
              :when (keyword? (peek entry))]
          [[type-id (first entry)] (peek entry)])))

(defn- compact-paths
  "`[type-id]`, `[type-id key]` and `[type-id key key]` for every type of the
   spec used as a parameter, one and two map entries down."
  [spec]
  (let [named (field-keys-index spec)]
    (for [type-id (sort-by str (keys (:types spec)))
          path (concat [[type-id]]
                       (for [k (field-keys (get-in spec [:types type-id :schema]))]
                         [type-id k])
                       (for [k (field-keys (get-in spec [:types type-id :schema]))
                             k2 (field-keys (get-in spec [:types (named [type-id k]) :schema]))]
                         [type-id k k2]))]
      path)))

(defn- answers
  "`[legacy new legacy-enc new-enc]` of both readers over every path of the
   spec."
  [spec]
  (let [types (:types spec)
        params (into {} (map (fn [type-id] [type-id type-id])) (keys types))
        paths (vec (compact-paths spec))
        index (into {} (map (fn [[k d]] [k (malli/raise (:schema d))])) types)]
    [(legacy-of-paths types params paths)
     (neutral/of-paths index params paths)
     (legacy-encodings types params paths)
     (neutral/encodings index params paths)]))

(deftest every-corpus-spec-answers-the-same
  (let [rows (map (fn [spec] [(:types spec) spec]) (map second @corpus/corpus))
        differences (into []
                          (keep (fn [[types spec]]
                                  (let [[legacy new legacy-enc new-enc] (answers spec)]
                                    (when (or (not= legacy new) (not= legacy-enc new-enc))
                                      [(keys types)]))))
                          rows)]
    (is (< 20 (count rows)))
    (is (= [] differences))))

(deftest the-entry-points-answer-the-same
  (testing "through `bounds`' own public functions, on a hand-written domain"
    (let [types {:t/cents {:schema [:int {:min 0}]}
                 :t/small {:schema [:and :t/cents [:int {:max 9}]]}
                 :t/loop {:schema :t/loop}
                 :t/p {:schema [:map {:closed true}
                                [:due :t/cents]
                                [:paid {:optional true} [:int {:min 0 :max 500}]]
                                [:delta :int]
                                [:rank :t/small]
                                [:count 'nat-int?]
                                [:label :string]
                                [:inner [:map [:n 'pos-int?]]]]}}
          paths [[:state :due] [:state :paid] [:state :rank] [:state :count]
                 [:state :delta] [:state :label] [:state :inner :n] [:state :missing]
                 [:state :due :deeper]]]
      (is (= (legacy-of-paths types {:state :t/p} paths)
             (bounds/of-paths types {:state :t/p} paths)))
      (is (= {} (bounds/of-paths types {:x :t/loop} [[:x]])))
      (is (= (legacy-encodings types {:state :t/p} [[:state :due]])
             (bounds/encodings types {:state :t/p} [[:state :due]]))))))

(deftest an-encoded-path-is-the-members-in-order
  (let [types {:t/flag {:schema :boolean} :t/kind {:schema [:enum :a :b]}}]
    (is (= {[:x] [false true]} (bounds/encodings types {:x :t/flag} [[:x]])))
    (is (= {[:x] [:a :b]} (bounds/encodings types {:x :t/kind} [[:x]])))))
