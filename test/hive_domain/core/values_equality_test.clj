(ns hive-domain.core.values-equality-test
  "`hive-domain.values/finite-values` answers for every form of the corpus
   exactly what the form-reading enumeration answered before it, and answers
   it through the neutral type.

   The old answer is computed in this run by `legacy-finite-values`, a private
   copy of the old function kept here whole. A form whose raised type holds an
   `:opaque` part, a sum, or is a bare open record keeps the old path, and is
   counted rather than compared."

  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.adapter.malli :as malli]
            [hive-domain.core.type :as t]
            [hive-domain.core.values :as neutral]
            [hive-domain.neutral-corpus :as corpus]
            [hive-domain.values :as values]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; --- the old function, kept whole --------------------------------------------------------

(def enumeration-limit values/enumeration-limit)

(defn- refuse [reason detail]
  (merge {:status :unsupported :reason reason} detail))

(def ^:private product *')
(defn- span [lo hi] (inc' (-' hi lo)))

(defn- map-entries [form]
  (mapv (fn [entry]
          (let [[key maybe-options maybe-schema] entry
                options? (and (= 3 (count entry)) (map? maybe-options))]
            {:key key
             :optional? (true? (:optional (when options? maybe-options)))
             :schema (if options? maybe-schema maybe-options)}))
        (if (map? (second form)) (drop 2 form) (rest form))))

(defn- cartesian [choices]
  (reduce (fn [rows values] (for [row rows value values] (conj row value)))
          [[]] choices))

(declare legacy-finite-values)

(defn- within-limit [size form build]
  (if (> size enumeration-limit)
    (refuse :enumeration-limit {:limit enumeration-limit :size size :schema form})
    {:values (build)}))

(defn- entry-values [{:keys [key optional? schema]}]
  (let [result (legacy-finite-values schema)]
    (if (:status result)
      result
      {:key key :optional? optional? :values (:values result)})))

(defn- record-rows [entries]
  (mapv (fn [row] (zipmap (map :key entries) row))
        (cartesian (mapv :values entries))))

(defn- finite-map-values [form]
  (let [entries (mapv entry-values (map-entries form))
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

(defn- first-refusal [results] (first (filter :status results)))

(defn- tagged [dispatch variant value]
  (if (map? value) (assoc value dispatch variant) {dispatch variant}))

(defn- multi-branch [[variant _ child]]
  (let [result (legacy-finite-values child)]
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
      (first-refusal branches) (first-refusal branches)
      :else (within-limit (transduce (map (comp count :values)) + 0 branches)
                          form #(union-values dispatch branches)))))

(defn- refusing [reason] (fn [_schema form] (refuse reason {:schema form})))

(defn- children-values [schema form]
  (within-limit (count (m/children schema)) form #(vec (m/children schema))))

(def ^:private finite-lowerings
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
  (try {:schema (m/schema schema)} (catch Throwable _ nil)))

(defn- legacy-finite-values [schema]
  (if-let [{parsed :schema} (parsed-schema schema)]
    ((get finite-lowerings (m/type parsed) unsupported-lowering) parsed (m/form parsed))
    (refuse :invalid-schema {:schema schema})))

;; --- the comparison ---------------------------------------------------------------------

(defn- legacy-answer
  "The old answer, or `{:threw ...}` for a form the old path threw on."
  [form]
  (try {:answer (legacy-finite-values form)}
       (catch Throwable error {:threw (ex-message error)})))

(defn- fallback-reason
  "Why `type` keeps the old path, or nil when the neutral reader answers it."
  [type]
  (cond
    (seq (t/opaque-parts type)) :opaque
    (seq (neutral/sums-in type)) :sum
    (seq (neutral/bare-open-records type)) :bare-open-record))

(defn- lower-refusal
  "The refused `:schema` of `answer` as the form a report shows; a reference
   stays the keyword it names."
  [answer]
  (if-let [refused (:schema answer)]
    (assoc answer :schema (if (t/type? refused) (malli/lower refused) refused))
    answer))

(defn- new-answer
  "`{:answer ...}` from the neutral reader, or `{:fallback reason}`."
  [form]
  (let [type (malli/raise form)]
    (if-let [reason (fallback-reason type)]
      {:fallback reason}
      {:answer (lower-refusal (neutral/values-of type))})))

(deftest every-form-of-the-corpus-is-answered-the-same
  (let [forms (concat (map (fn [[label form]] [label form]) (corpus/schemas))
                      (corpus/hand-written))
        rows (mapv (fn [[label form]] {:label label :form form
                                       :legacy (legacy-answer form)
                                       :new (new-answer form)})
                   forms)
        differences (into []
                          (keep (fn [{:keys [label form legacy new]}]
                                  (when (and (:answer new)
                                             (not= (:answer legacy) (:answer new)))
                                    [label form legacy new])))
                          rows)
        fallbacks (frequencies (keep :fallback (map :new rows)))]
    (is (< 200 (count forms)) (pr-str (corpus/total)))
    (is (= [] differences))
    (testing "what falls back is an opaque part, a sum or a bare open record"
      (is (empty? (remove #{:opaque :sum :bare-open-record} (keys fallbacks)))))))

(deftest a-refusal-carries-the-form-it-refused
  (testing "a nested refusal names the offending form, which `values` shows"
    (is (= {:status :unsupported :reason :unbounded-string :schema :string}
           (values/values [:map {:closed true} [:n :string]])))
    (is (= {:status :unsupported :reason :enumeration-limit :limit 10000 :size 20001
            :schema [:int {:min 0 :max 20000}]}
           (values/values [:map {:closed true} [:big [:int {:min 0 :max 20000}]] [:x :any]])))))

(deftest an-opaque-part-a-sum-or-a-bare-open-record-keeps-the-old-path
  (is (= :opaque (fallback-reason (malli/raise [:= "BRL"]))))
  (is (= :sum (fallback-reason
               (malli/raise
                [:and [:map {:closed true} [:a {:optional true} :int]
                       [:b {:optional true} :int]]
                 [:not [:map [:a :any] [:b :any]]]]))))
  (is (= :bare-open-record (fallback-reason (malli/raise :map))))
  (testing "and a plain finite record does not"
    (is (nil? (fallback-reason (malli/raise [:map {:closed true} [:a :boolean]]))))))
