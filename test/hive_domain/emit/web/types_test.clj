(ns hive-domain.emit.web.types-test
  (:require [clojure.test :refer [are deftest is testing]]
            [hive-domain.adapter.malli :as malli-adapter]
            [hive-domain.emit.web.types :as types]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- model-of
  "The model of `:x/record` declared by the Malli form `form`."
  [form]
  (types/record-model {:x/record (malli-adapter/raise form)
                       :x/color (malli-adapter/raise [:enum :red :blue])
                       :x/spaced (malli-adapter/raise [:enum :a/red :a/blue])}
                      :x/record))

(defn- closed [& entries] (into [:map {:closed true}] entries))

(deftest a-closed-record-of-scalars-is-modelled
  (is (= {:type-id :x/record :type-name "Record"
          :fields [{:key :last-read :name "lastRead" :kind :int :min -1 :max 5}
                   {:key :open :name "open" :kind :bool}
                   {:key :tint :name "tint" :kind :enum :enum-id :x/color
                    :enum-name "Color" :members [:red :blue]}]}
         (model-of (closed [:last-read [:int {:min -1 :max 5}]] [:open :boolean]
                           [:tint :x/color]))))
  (is (= [] (:fields (model-of (closed)))) "an input that reads nothing"))

(defn- refusal-of [form]
  (try (model-of form) nil
       (catch clojure.lang.ExceptionInfo e (ex-data e))))

(deftest a-type-outside-the-slice-is-refused-by-name
  (are [reason form] (= [reason :unsupported :web/core]
                        ((juxt :reason :status :emitter) (refusal-of form)))
    :web/unbounded-int (closed [:n :int])
    :web/unbounded-int (closed [:n [:int {:min 0}]])
    :web/unsafe-int-range (closed [:n [:int {:min 0 :max (inc types/safe-max)}]])
    :web/unsafe-int-range (closed [:n [:int {:min (dec types/safe-min) :max 0}]])
    :web/optional-field (closed [:n {:optional true} :boolean])
    :web/inline-enum (closed [:n [:enum :a :b]])
    :web/reference-to-non-enum (closed [:n :x/record])
    :web/reference-to-non-enum (closed [:n :x/absent])
    :web/enum-members-not-keywords (closed [:n :x/spaced])
    :web/unsupported-field-type (closed [:n :string])
    :web/unsupported-field-type (closed [:n [:map [:a :boolean]]])
    :web/field-key-not-a-keyword (closed [:a/n :boolean])
    :web/open-record [:map [:n :boolean]]
    :web/state-or-input-not-a-record [:enum :a :b]
    :web/field-name-collision (closed [:last-read :boolean] [:lastRead :boolean]))
  (testing "the widest safe range is accepted"
    (is (nil? (refusal-of (closed [:n [:int {:min types/safe-min :max types/safe-max}]])))))
  (testing "the names that coincide are said"
    (is (= ["lastRead"]
           (:names (refusal-of (closed [:last-read :boolean] [:last_read :boolean]))))))
  (testing "neutral types written by hand"
    (are [reason type] (= reason (try (types/record-model {:x/r type} :x/r) nil
                                      (catch clojure.lang.ExceptionInfo e (:reason (ex-data e)))))
      :web/empty-int-range
      {:kind :record :closed true
       :fields [{:key :n :presence :required :type {:kind :int :min 2 :max 1}}]}
      :web/record-with-a-sum
      {:kind :record :closed true :sums [{:variants [:a :b] :presence :required}]
       :fields [{:key :a :presence :required :type {:kind :bool}}
                {:key :b :presence :required :type {:kind :bool}}]})))

(deftest a-record-value-has-exactly-the-declared-fields
  (let [record (model-of (closed [:n [:int {:min 0 :max 5}]] [:open :boolean] [:tint :x/color]))
        value {:n 5 :open false :tint :red}]
    (is (types/record-value? record value))
    (are [x] (not (types/record-value? record x))
      nil
      (assoc value :n 6)
      (assoc value :n -1)
      (assoc value :n 1.0)
      (assoc value :open nil)
      (assoc value :tint :green)
      (dissoc value :open)
      (assoc value :extra 1))))
