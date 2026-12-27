(ns hive-domain.core.schema-type-equality-test
  "`hive-domain.check-machine/schema-type` answers for every type of the corpus
   exactly what the form-reading reader answered before it, and answers it
   through the neutral type.

   The old answer is computed in this run by a private copy of the whole old
   function, kept here whole. Nothing falls back: an `:opaque` part is read off
   its form and a sum reads as `:any`, as the form reader read the `[:and ...]`
   they lower to."

  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.adapter.malli :as malli]
            [hive-domain.check-machine :as check-machine]
            [hive-domain.core.schema-type :as neutral]
            [hive-domain.neutral-corpus :as corpus]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; --- the old function, kept whole ------------------------------------------------------

(defn- children [form]
  (if (map? (second form)) (drop 2 form) (rest form)))

(defn- map-entries [form]
  (into {} (map (fn [entry] [(first entry) (peek entry)])) (children form)))

(def ^:private integer-forms
  #{:int 'int? int? :nat-int 'nat-int? nat-int? :pos-int 'pos-int? pos-int?})

(defn- enum-type [members]
  (cond
    (every? keyword? members) {:kind :enum :members (set members)}
    (every? integer? members) {:kind :int}
    (every? boolean? members) {:kind :boolean}
    :else {:kind :any}))

(defn- resolved [types form]
  (loop [form form seen #{}]
    (cond
      (contains? seen form) nil
      (and (keyword? form) (contains? types form))
      (recur (get-in types [form :schema]) (conj seen form))
      :else form)))

(defn- legacy-schema-type [types form]
  (let [form (resolved types form)
        head (when (vector? form) (first form))]
    (cond
      (or (contains? integer-forms form) (= :int head)) {:kind :int}
      (contains? #{:boolean 'boolean? boolean?} form) {:kind :boolean}
      (= :enum head) (enum-type (children form))
      (= :map head) {:kind :record :fields (map-entries form)}
      :else {:kind :any})))

;; --- the composition the entry point makes --------------------------------------------

(defn- index-of [spec]
  (into {} (map (fn [[type-id definition]] [type-id (malli/raise (:schema definition))]))
        (:types spec)))

(defn- new-answer [spec form]
  (if-let [form (resolved (:types spec) form)]
    {:answer (neutral/expression-type (index-of spec) #{} malli/lower (malli/raise form))}
    {:answer {:kind :any}}))

(defn- legacy-answer [spec form]
  (try {:answer (legacy-schema-type (:types spec) form)}
       (catch Throwable error {:threw (ex-message error)})))

(deftest every-type-of-the-corpus-is-read-the-same
  (let [rows (for [spec (map second @corpus/corpus)
                   [_ definition] (:types spec)]
               {:form (:schema definition) :spec spec})
        differences (into []
                          (keep (fn [{:keys [form spec]}]
                                  (let [legacy (legacy-answer spec form)
                                        new (new-answer spec form)]
                                    (when (not= (:answer legacy) (:answer new))
                                      [form legacy new]))))
                          rows)]
    (is (< 200 (count rows)))
    (is (= [] differences))))

(deftest the-entry-point-answers-the-same
  (testing "over every type of the corpus, through `check`'s own reader"
    (doseq [spec (map second @corpus/corpus)
            [_ definition] (:types spec)
            :let [form (:schema definition)]]
      (is (= (legacy-schema-type (:types spec) form)
             (#'check-machine/schema-type (:types spec) form))
          (pr-str form)))))

(deftest a-cycle-and-an-unregistered-reference-are-any
  (let [types {:t/loop {:schema :t/loop}}]
    (is (= {:kind :any} (#'check-machine/schema-type types :t/loop))))
  (is (= {:kind :any} (#'check-machine/schema-type {} :no/such)))
  (testing "and neither throws"
    (is (= {:kind :any}
           (neutral/expression-type {:t/loop (malli/raise :t/loop)} #{}
                                    malli/lower (malli/raise :t/loop))))))
