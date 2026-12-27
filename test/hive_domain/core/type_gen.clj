(ns hive-domain.core.type-gen
  "test.check generators of neutral types (`hive-domain.core.type`). Test
   support only: the laws an adapter owes the algebra are stated over these.

   `gen-type` draws from every kind but `:opaque`, sums included, in canonical
   form: exactly the values `type?` holds for and an adapter must round-trip.
   Records lean towards optional fields and several sums, so the wide groups
   that change how an adapter writes a record are drawn, not only the narrow
   ones."
  (:require [clojure.test.check.generators :as gen]
            [hive-domain.core.type :as t]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def gen-key
  "A field key, a variant or an enum member."
  (gen/fmap #(keyword (str "k" %)) (gen/choose 0 40)))

(def gen-type-id
  "A qualified type id, as a `:ref` names one."
  (gen/fmap (fn [[package local]]
              (keyword (str "pkg" package ".v1") (str "type-" local)))
            (gen/tuple (gen/choose 0 3) (gen/choose 0 20))))

(defn- gen-parts
  "A map holding any subset of the keys of `gens`, each value drawn from the
   generator under its key."
  [gens]
  (gen/fmap #(into {} (remove nil?) %)
            (apply gen/tuple
                   (for [[k value] gens]
                     (gen/one-of [(gen/return nil)
                                  (gen/fmap (fn [v] [k v]) value)])))))

(def ^:private gen-integer
  (gen/one-of [gen/small-integer gen/large-integer]))

(def ^:private gen-length
  (gen/choose 0 300))

(def ^:private gen-pattern
  (gen/elements ["^[a-z]+$" "[^ \\t\\r\\n]" "^\\d{4}-\\d{2}-\\d{2}$" ""]))

(def gen-leaf
  "A type that holds no other type."
  (gen/one-of
   [(gen/return (t/any))
    (gen/return (t/bool))
    (gen/return (t/float))
    (gen/return (t/bytes))
    (gen/fmap t/int (gen-parts {:min gen-integer :max gen-integer}))
    (gen/fmap t/string (gen-parts {:min gen-length
                                   :max gen-length
                                   :pattern gen-pattern}))
    (gen/fmap t/enum (gen/vector gen-key 1 6))
    (gen/fmap t/ref gen-type-id)]))

(defn- cut
  "`ks` cut into consecutive groups of `sizes`, for as long as a whole group
   is left."
  [ks sizes]
  (loop [ks ks sizes sizes groups []]
    (let [size (first sizes)]
      (if (and size (<= size (count ks)))
        (recur (drop size ks) (rest sizes) (conj groups (vec (take size ks))))
        groups))))

(defn- gen-sums
  "Sums over some of `optional-keys`: disjoint groups in any order, a lone
   variant always required, as the canonical form has it."
  [optional-keys]
  (gen/let [shuffled (gen/shuffle optional-keys)
            sizes (gen/vector (gen/choose 1 5) 0 3)
            presences (gen/vector (gen/elements [:required :optional]) 3)]
    (mapv (fn [variants presence]
            (t/sum variants (if (= 1 (count variants)) :required presence)))
          (cut shuffled sizes)
          presences)))

(defn- gen-record
  "A record whose field types are drawn from `gen-inner`."
  [gen-inner]
  (gen/let [ks (gen/vector-distinct gen-key {:max-elements 12})
            types (gen/vector gen-inner (count ks))
            presences (gen/vector (gen/frequency [[1 (gen/return :required)]
                                                  [3 (gen/return :optional)]])
                                  (count ks))
            closed gen/boolean
            sums (gen-sums (keep (fn [[k presence]]
                                   (when (= :optional presence) k))
                                 (map vector ks presences)))]
    (t/record (mapv t/field ks types presences) {:closed closed :sums sums})))

(def gen-type
  "A neutral type of any kind but `:opaque`, nested to any depth."
  (gen/recursive-gen
   (fn [gen-inner]
     (gen/one-of [(gen/fmap t/list gen-inner)
                  (gen/fmap (fn [[k v]] (t/map k v)) (gen/tuple gen-inner gen-inner))
                  (gen-record gen-inner)]))
   gen-leaf))
