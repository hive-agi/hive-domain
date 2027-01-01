(ns hive-domain.emit.web.js-threshold-gate-test
  "Wrong texts that differ from the model only past the check scope, for the
   JavaScript gate: a constant behind another threshold, and a constant on a
   comparison that multiplies a field. Both are refused."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.case-export :as case-export]
            [hive-domain.emit.web.fixtures :as fixtures]
            [hive-domain.emit.web.js :as js]
            [hive-domain.emit.web.js.gate :as gate]
            [hive-domain.emit.web.js.source :as source]
            [hive-domain.emit.web.plan :as plan]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private a [:get [:var :state] :a])

(def ^:private b [:get [:var :state] :b])

(defn- threshold-spec
  "Two fields of a million values, the check scope 0..2 x 0..2, and one
   transition whose guard is `guard`."
  [guard]
  {:domain/id :threshold/v1
   :domain/version "0.1.0"
   :types {:threshold/state [:map {:closed true}
                             [:a [:int {:min 0 :max 1000000}]]
                             [:b [:int {:min 0 :max 1000000}]]]
           :threshold/none [:map {:closed true}]}
   :laws {}
   :machines
   {:threshold/m
    {:state :threshold/state
     :state-domain (vec (for [x (range 3) y (range 3)] {:a x :b y}))
     :initial {:a 0 :b 0}
     :transitions {:threshold/go {:id :threshold/go :state :threshold/state
                                  :input :threshold/none :input-domain [{}]
                                  :guard guard :updates {}}}}}})

(defn- texts-of [guard]
  (let [compiled (fixtures/lowered (threshold-spec guard))
        text-of #(first (vals (:files (js/render compiled :threshold/m
                                                 {:module "threshold" :form %}))))]
    {:js (text-of :js) :ts (text-of :ts)}))

(defn- refusal-of [guard texts]
  (let [compiled (fixtures/lowered (threshold-spec guard))]
    (try
      (gate/check! texts compiled
                   (plan/machine-plan compiled :threshold/m source/target nil)
                   (case-export/export-cases compiled :threshold/m {}))
      nil
      (catch clojure.lang.ExceptionInfo e (ex-data e)))))

(def ^:private hosts?
  (delay (try (some? (gate/hosts!)) (catch clojure.lang.ExceptionInfo _ false))))

(defmacro ^:private with-hosts [& body]
  `(if @hosts?
     (do ~@body)
     (println "SKIP: no node or no deno on PATH, a live JavaScript gate test did not run")))

(deftest a-constant-behind-a-threshold-turns-the-js-gate-red
  (with-hosts
    (let [guard [:and [:<= 5000 a] [:<= 7000 b]]
          {:keys [js ts]} (texts-of guard)]
      (is (nil? (refusal-of guard {:js js :ts ts})))
      (is (str/includes? js "(5000 <= state_.a) && (7000 <= state_.b)"))
      (is (= [:unsupported :js/gate-refused :js :replay]
             ((juxt :status :reason :form :step)
              (refusal-of guard {:js (str/replace-first js "(7000 <= state_.b)"
                                                        "(7900 <= state_.b)")
                                 :ts ts})))))))

(deftest a-constant-with-a-factor-turns-the-js-gate-red
  (with-hosts
    (let [guard [:<= [:* 3 a] 30000]
          {:keys [js ts]} (texts-of guard)]
      (is (nil? (refusal-of guard {:js js :ts ts})))
      (is (str/includes? js "((3 * state_.a) <= 30000)"))
      (is (= [:unsupported :js/gate-refused :js :replay]
             ((juxt :status :reason :form :step)
              (refusal-of guard {:js (str/replace-first js "((3 * state_.a) <= 30000)"
                                                        "((3 * state_.a) <= 30300)")
                                 :ts ts})))))))
