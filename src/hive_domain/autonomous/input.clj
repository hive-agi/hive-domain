(ns hive-domain.autonomous.input
  "How an agent passes a domain's typed arguments. An agent tool takes one
   JSON object, a domain signature is positional; this namespace is the one
   place that maps between them. Pure."
  (:require [malli.core :as m]
            [malli.json-schema :as mjs]
            [malli.util :as mu]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn schema-of
  "The Malli schema of compiled type `type-id`, with every reference to
   another domain type replaced by what it refers to, so the JSON Schema an
   agent reads stands on its own."
  [types type-id]
  (m/deref-recursive (get-in types [type-id :malli :schema])))

(defn object-schema?
  "True when values of `schema` are JSON objects."
  [schema]
  (= "object" (:type (mjs/transform schema))))

(defn- host-field?
  "True when `k`, a key of an argument, names what only the host may say: who
   is calling."
  [k]
  (contains? #{:actor :machine/actor} (keyword k)))

(defn names-caller?
  "True when an argument of `signatures`, vectors of type ids, has a field that
   only the host may fill, in any shape its type allows, also behind a `:ref`;
   or when one of `values`, declared arguments, holds it. A field deeper inside
   an argument is the domain's own."
  ([types signatures] (names-caller? types signatures nil))
  ([types signatures values]
   (let [fields (fn [type-id]
                  (into [] (comp (map :in) (filter #(= 1 (count %))) (map first))
                        (mu/subschemas (schema-of types type-id) {::m/walk-refs true})))]
     (boolean (or (some host-field? (mapcat fields (distinct (mapcat identity signatures))))
                  (some host-field? (mapcat keys (filter map? values))))))))

(defn- argument-keys
  "The keys the arguments travel under: `:input` for a lone argument, else
   `:arg0`, `:arg1`... These are the names laws and guards read them by."
  [width]
  (if (= 1 width)
    [:input]
    (mapv #(keyword (str "arg" %)) (range width))))

(defn- choice
  "One schema accepting what any of `schemas` accepts."
  [schemas]
  (if (next schemas) (into [:or] schemas) (first schemas)))

(defn- argument-entry
  "The map entry of argument `position`, optional when some signature is too
   short to have it."
  [types signatures position argument-key]
  (let [present (filterv #(< position (count %)) signatures)]
    [argument-key
     {:optional (< (count present) (count signatures))}
     (choice (mapv #(schema-of types %) (distinct (map #(nth % position) present))))]))

(defn- in-order
  "The arguments `input` holds under the first of `ks`, or nil when one is
   missing before another: they are positional, so nothing can stand in."
  [ks input]
  (let [present (take-while #(contains? input %) ks)]
    (when (= (count present) (count (select-keys input ks)))
      (mapv input present))))

(defn- wrapped
  "The passing of `signatures` as an object with one key per argument."
  [types signatures]
  (let [ks (argument-keys (apply max (map count signatures)))]
    {:schema (m/schema (into [:map {:closed true}]
                             (map-indexed #(argument-entry types signatures %1 %2))
                             ks))
     :arguments #(in-order ks %)
     :from-arguments (fn [arguments] (zipmap ks arguments))}))

(defn of-signatures
  "How an agent passes the arguments of `signatures`, vectors of type ids:

     :schema          the Malli schema of the tool's input object
     :arguments       (fn [input] [argument ...]), nil when one is missing
                      before another
     :from-arguments  the inverse

   One signature of one object type is that object itself. Anything else is
   an object with one key per argument (see `argument-keys`)."
  [types signatures]
  (let [[[type-id & more] & others] signatures
        lone (when-not (or more others) (schema-of types type-id))]
    (if (and lone (object-schema? lone))
      {:schema lone :arguments vector :from-arguments first}
      (wrapped types signatures))))
