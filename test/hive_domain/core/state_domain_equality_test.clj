(ns hive-domain.core.state-domain-equality-test
  "`hive-domain.state-domain/finite-domain` answers for every form of the
   corpus exactly what the form-reading derivation answered before it, and
   answers it through the neutral type.

   The old answer is computed in this run by a private copy of the old
   functions, kept here whole. A raised state type holding an `:opaque` part, a
   sum or a bare open record anywhere keeps the old path, and is counted."

  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.adapter.malli :as malli]
            [hive-domain.core.state-domain :as neutral]
            [hive-domain.core.type :as t]
            [hive-domain.core.values :as values]
            [hive-domain.neutral-corpus :as corpus]
            [hive-domain.state-domain :as state-domain]
            [hive-domain.values :as finite]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; --- the old functions, kept whole ------------------------------------------------------

(defn- composite? [form kind] (and (vector? form) (= kind (first form))))

(defn- split-children [form]
  (let [n (if (map? (second form)) 2 1)] [(subvec form 0 n) (drop n form)]))

(defn- map-entry [[field maybe-options maybe-schema :as entry]]
  (if (and (= 3 (count entry)) (map? maybe-options))
    {:field field :options maybe-options :schema maybe-schema}
    {:field field :schema maybe-options}))

(defn- entry-form [{:keys [field options schema]}]
  (if options [field options schema] [field schema]))

(defn- map-entries [form]
  (when (composite? form :map)
    (map map-entry (second (split-children form)))))

(declare legacy-resolve-form)

(defn- resolve-children [form f]
  (let [[head children] (split-children form)] (into head (map f) children)))

(defn- resolve-map [domain form seen]
  (resolve-children form #(entry-form (update (map-entry %) :schema legacy-resolve-form domain seen))))

(defn- resolve-branch [domain seen entry]
  (if (and (vector? entry) (= 2 (count entry)))
    [(first entry) (legacy-resolve-form (second entry) domain seen)]
    entry))

(defn- named-type? [domain form]
  (and (keyword? form) (contains? (:types domain) form)))

(defn- legacy-resolve-form [form domain seen]
  (cond
    (and (named-type? domain form) (not (contains? seen form)))
    (legacy-resolve-form (get-in domain [:types form :schema]) domain (conj seen form))
    (composite? form :map) (resolve-map domain form seen)
    (composite? form :multi) (resolve-children form (partial resolve-branch domain seen))
    :else form))

(defn- legacy-resolve-state-schema [domain state]
  (legacy-resolve-form (get-in domain [:types state :schema]) domain #{}))

(defn- legacy-unsupported-field [schema]
  (some (fn [{:keys [field schema]}]
          (let [result (finite/values schema)]
            (cond
              (map? result) field
              (composite? schema :map) (legacy-unsupported-field schema)
              :else nil)))
        (map-entries schema)))

(defn- legacy-refusal [schema {:keys [reason] :as refused}]
  (let [field (legacy-unsupported-field schema)]
    (cond-> (merge {:status :unsupported :reason reason :schema (:schema refused)}
                   (select-keys refused [:limit :size]))
      field (assoc :field field))))

(defn- legacy-finite-domain [domain state]
  (let [schema (legacy-resolve-state-schema domain state)
        found (finite/values schema)]
    (if (map? found)
      (legacy-refusal schema found)
      {:status :derived :values found})))

;; --- the comparison --------------------------------------------------------------------


(defn- legacy-answer [spec state]
  (try {:answer (legacy-finite-domain spec state)}
       (catch Throwable error {:threw (ex-message error)})))

(defn- fallback-reason
  "Why a raised state type keeps the old path, or nil."
  [type]
  (cond
    (seq (t/opaque-parts type)) :opaque
    (seq (values/sums-in type)) :sum
    (seq (values/bare-open-records type)) :bare-open-record))

(defn- new-answer
  "`{:answer ...}` as the entry point composes it, or `{:fallback reason}`."
  [spec state]
  (let [index (into {}
                    (map (fn [[type-id definition]]
                           [type-id (malli/raise (:schema definition))]))
                    (:types spec))
        type (get index state)]
    (if-let [reason (fallback-reason type)]
      {:fallback reason}
      (let [answer (neutral/finite-domain index type)]
        {:answer (if-let [refused (:schema answer)]
                   (assoc answer :schema (malli/lower refused))
                   answer)}))))

(deftest every-state-of-the-corpus-is-answered-the-same
  (let [specs (map second @corpus/corpus)
        rows (for [spec specs
                   type-id (sort-by str (keys (:types spec)))]
               {:label type-id :spec spec :state type-id})
        differences (into []
                          (keep (fn [{:keys [label spec state]}]
                                  (let [legacy (legacy-answer spec state)
                                        new (new-answer spec state)]
                                    (when (and (:answer new)
                                               (not= (:answer legacy) (:answer new)))
                                      [label (:schema (get-in spec [:types state]))
                                       legacy new]))))
                          rows)
        fallbacks (frequencies (keep :fallback (map #(new-answer (:spec %) (:state %)) rows)))]
    (is (< 200 (count rows)))
    (is (= [] differences))
    (testing "what falls back is an opaque part, a sum or a bare open record"
      (is (empty? (remove #{:opaque :sum :bare-open-record} (keys fallbacks)))))))

(deftest a-refusal-names-the-state-field-at-fault
  (testing "the derivation names a field, at any depth, and the form it refused"
    (is (= {:status :unsupported :reason :unbounded-string :schema :string :field :note}
           (state-domain/finite-domain {:types {:s {:schema [:map {:closed true} [:note :string]]}}}
                                       :s)))
    (is (= :nested
           (:field (state-domain/finite-domain
                    {:types {:s {:schema [:map {:closed true} [:nested [:map {:closed true} [:x :string]]]]}}}
                    :s))))))
