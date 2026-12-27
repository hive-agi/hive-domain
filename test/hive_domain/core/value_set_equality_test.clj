(ns hive-domain.core.value-set-equality-test
  "`hive-domain.lower.tla/value-set` answers for every form of the corpus
   exactly what the form-reading renderer answered before it, and answers it
   through the neutral type.

   The old answer is computed in this run by a private copy of the old
   function, kept here whole. A type the enumeration does not read whole keeps
   that answer unchanged, and is counted."

  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.adapter.malli :as malli]
            [hive-domain.core.type :as t]
            [hive-domain.core.values :as neutral]
            [hive-domain.lower.tla :as tla]
            [hive-domain.neutral-corpus :as corpus]
            [hive-domain.values :as finite]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; --- the old function, kept whole ------------------------------------------------------

(defn- literal [value]
  ;; Same denotation as the legacy oracle, using the new distinct text tags.
  (cond
    (true? value) "TRUE"
    (false? value) "FALSE"
    (keyword? value) (pr-str (str value))
    (string? value) (pr-str (str "s:" value))
    (integer? value) (str value)))

(defn- identifier [field]
  (let [text (if (keyword? field) (subs (str field) 1) (str field))
        allowed "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_"]
    (apply str (map (fn [ch] (if (some? (str/index-of allowed (str ch))) ch \_)) text))))

(defn- tla-value [value]
  (if (map? value)
    (let [fields (mapv (fn [[field item]]
                         (when-let [rendered (literal item)]
                           (str (identifier field) " |-> " rendered)))
                       (sort-by (comp str key) value))]
      (when (every? some? fields)
        (str "[" (str/join ", " fields) "]")))
    (literal value)))

(defn- refuse [reason detail]
  (merge {:status :unsupported :reason reason} detail))

(defn- legacy-value-set [schema]
  (let [found (finite/values schema)]
    (if (:status found)
      found
      (let [rendered (mapv tla-value found)
            invalid (first (keep-indexed (fn [i value] (when-not value i)) rendered))]
        (if (some? invalid)
          (refuse :unsupported-value {:schema (m/form (m/schema schema))
                                      :value (nth found invalid)})
          {:status :lowered
           :text (str "{" (str/join ", " (distinct rendered)) "}")})))))

;; --- the comparison --------------------------------------------------------------------

(defn- fallback-reason
  "Why the raised type keeps the old path, or nil."
  [type]
  (cond
    (seq (t/opaque-parts type)) :opaque
    (not (neutral/readable? type)) :not-readable))

(defn- new-answer [form]
  (let [raised (malli/raise form)]
    (if (fallback-reason raised)
      {:fallback (fallback-reason raised)}
      {:answer (tla/value-set form)})))

(defn- legacy-answer [form]
  (try {:answer (legacy-value-set form)}
       (catch Throwable error {:threw (ex-message error)})))

(deftest every-form-of-the-corpus-is-rendered-the-same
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
    (is (< 200 (count forms)))
    (is (= [] differences))
    (testing "what falls back is an opaque part or a type the enumeration skips"
      (is (empty? (remove #{:opaque :not-readable} (keys fallbacks)))))))

(deftest a-refusal-names-the-form-it-refused
  (testing "the offending nested form, as `values` names it"
    (is (= {:status :unsupported :reason :unbounded-string :schema :string}
           (tla/value-set [:map {:closed true} [:n :string]])))
    (is (= {:status :unsupported :reason :enumeration-limit :limit 10000 :size 20001
            :schema [:int {:min 0 :max 20000}]}
           (tla/value-set [:map {:closed true} [:big [:int {:min 0 :max 20000}]] [:x :any]])))))

(deftest a-finite-set-is-rendered
  (is (= {:status :lowered :text "{\":a\", \":b\"}"} (tla/value-set [:enum :a :b])))
  (is (= {:status :lowered :text "{FALSE, TRUE}"} (tla/value-set :boolean)))
  (testing "a row is a TLA+ record with its fields sorted"
    (is (= {:status :lowered
            :text (str "{[a |-> FALSE, n |-> 0], [a |-> FALSE, n |-> 1], "
                       "[a |-> TRUE, n |-> 0], [a |-> TRUE, n |-> 1]}")}
           (tla/value-set [:map {:closed true} [:a :boolean] [:n [:int {:min 0 :max 1}]]])))))
