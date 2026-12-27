(ns hive-domain.values
  "Enumerate the values a finite Malli schema admits.

   Backend-neutral: state-domain derivation, the pure explorers and every
   lowering read the same enumeration. Unsupported or unbounded schemas are
   refused with a reason rather than approximated, and nothing past
   `enumeration-limit` is built."
  (:require [malli.core :as m]
            [hive-domain.core.type :as t]
            [hive-domain.adapter.malli :as adapter]
            [hive-domain.core.values :as neutral]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def enumeration-limit
  "Most values any finite enumeration may produce; past it the enumeration refuses."
  10000)

(defn- refuse [reason detail]
  (merge {:status :unsupported :reason reason} detail))

(def ^:private product
  "Multiplication of sizes that cannot overflow before a size is compared
   with the limit: arbitrary precision on the JVM; ClojureScript numbers are
   doubles, which grow past the limit without wrapping."
  #?(:clj *' :cljs *))

(defn- span
  "How many integers `lo`..`hi` holds, without overflow (see `product`)."
  [lo hi]
  #?(:clj (inc' (-' hi lo)) :cljs (inc (- hi lo))))

(defn- map-entries [form]
  (mapv (fn [entry]
          (let [[key maybe-options maybe-schema] entry
                options? (and (= 3 (count entry)) (map? maybe-options))]
            {:key key
             :optional? (true? (:optional (when options? maybe-options)))
             :schema (if options? maybe-schema maybe-options)}))
        (if (map? (second form)) (drop 2 form) (rest form))))

(defn- cartesian [choices]
  (reduce (fn [rows values]
            (for [row rows value values] (conj row value)))
          [[]] choices))

(declare finite-values)

(defn- within-limit
  "{:values (build)} when `size` is at most the enumeration limit, else a
   refusal; `build` runs only under the limit."
  [size form build]
  (if (> size enumeration-limit)
    (refuse :enumeration-limit {:limit enumeration-limit :size size :schema form})
    {:values (build)}))

(defn- entry-values [{:keys [key optional? schema]}]
  (let [result (finite-values schema)]
    (if (:status result)
      result
      {:key key :optional? optional? :values (:values result)})))

(defn- record-rows [entries]
  (mapv (fn [row] (zipmap (map :key entries) row))
        (cartesian (mapv :values entries))))

(defn- finite-map-values
  "Malli's form of a map without options or entries is the bare keyword
   `:map`; it is read as `[:map]`."
  [form]
  (let [form (if (vector? form) form [form])
        entries (mapv entry-values (map-entries form))
        refusal (first (filter :status entries))]
    (cond
      (not (true? (:closed (second form)))) (refuse :open-map {:schema form})
      refusal refusal
      (some :optional? entries) (refuse :optional-map-field {:schema form})
      :else (within-limit (transduce (map (comp count :values)) product 1 entries)
                          form #(record-rows entries)))))

(defn- schema-options [form]
  (if (and (vector? form) (map? (second form))) (second form) {}))

(defn- int-values [_schema form]
  (let [{lo :min hi :max} (schema-options form)]
    (if (and (integer? lo) (integer? hi) (<= lo hi))
      (within-limit (span lo hi) form #(vec (range lo (inc hi))))
      (refuse :unbounded-integer {:schema form :requires [:min :max]}))))

(defn- first-refusal [results]
  (first (filter :status results)))

(defn- tagged [dispatch variant value]
  (if (map? value) (assoc value dispatch variant) {dispatch variant}))

(defn- multi-branch [[variant _ child]]
  (let [result (finite-values child)]
    (if (:status result) result {:variant variant :values (:values result)})))

(defn- union-values [dispatch branches]
  (vec (mapcat (fn [{:keys [variant values]}]
                 (map (partial tagged dispatch variant) values))
               branches)))

(defn- multi-values [schema form]
  (let [dispatch (:dispatch (schema-options form))
        branches (mapv multi-branch (m/children schema))]
    (cond
      (not (keyword? dispatch)) (refuse :missing-multi-dispatch {:schema form})
      ;; a default branch takes every other dispatch value, so its key names
      ;; none: tagging its values with it would list values outside the type
      (some #(= ::m/default (first %)) (m/children schema))
      (refuse :multi-default {:schema form})
      (first-refusal branches) (first-refusal branches)
      :else (within-limit (transduce (map (comp count :values)) + 0 branches)
                          form #(union-values dispatch branches)))))

(defn- refusing [reason]
  (fn [_schema form] (refuse reason {:schema form})))

(defn- children-values [schema form]
  (within-limit (count (m/children schema)) form #(vec (m/children schema))))

(def ^:private finite-lowerings
  "Malli schema type to (fn [schema form]) answering {:values ...} or a refusal."
  {:enum children-values
   := children-values
   :boolean (constantly {:values [false true]})
   :int int-values
   :string (refusing :unbounded-string)
   :any (refusing :unbounded-any)
   :map (fn [_schema form] (finite-map-values form))
   :multi multi-values})

(defn- unsupported-lowering [schema form]
  (refuse :unsupported-schema {:schema form :schema-type (m/type schema)}))

(defn- parsed-schema [schema]
  (try {:schema (m/schema schema)}
       (catch #?(:clj Throwable :cljs :default) _ nil)))

(defn- form-answer
  "`answer` with the refused neutral type under `:schema` lowered back to the
   Malli form a report shows."
  [answer]
  (if-let [type (:schema answer)]
    (assoc answer :schema (adapter/lower type))
    answer))

(defn- retired
  "`answer` of the reader over neutral types, its refusal's type lowered back.
   A type the enumeration does not interpret whole (`neutral/readable?`) and
   an `:opaque` part keep the form-reading path instead."
  [schema parsed form]
  (let [raised (adapter/raise form)]
    (cond
      (seq (t/opaque-parts raised))
      ((get finite-lowerings (m/type parsed) unsupported-lowering) parsed form)
      (not (neutral/readable? raised))
      ((get finite-lowerings (m/type parsed) unsupported-lowering) parsed form)
      :else (form-answer (neutral/values-of raised)))))

(defn- finite-values
  "The enumeration of `schema`, read off the neutral type it raises to."
  [schema]
  (if-let [{parsed :schema} (parsed-schema schema)]
    (retired schema parsed (m/form parsed))
    (refuse :invalid-schema {:schema schema})))

(defn values
  "Enumerate Clojure values admitted by a finite Malli schema.

   Supports enums, booleans, bounded integers, closed maps of finite fields,
   and :multi unions. Unbounded or unsupported schemas return a refusal map.
   A schema, or any part of it, admitting more than `enumeration-limit`
   values is refused with :reason :enumeration-limit, :limit and :size,
   before the values are built."
  [schema]
  (let [result (finite-values schema)]
    (if (:status result) result (:values result))))

(m/=> values [:=> [:cat :any] [:or [:vector :any] :map]])
