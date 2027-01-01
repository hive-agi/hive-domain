(ns hive-domain.emit.web.probe-gate-test
  "Wrong texts that differ from the model only past the check scope: a constant
   behind another threshold, and a constant on a comparison that multiplies a
   field. The CLJC gate must refuse both."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.case-export :as case-export]
            [hive-domain.emit.web.cljc :as cljc]
            [hive-domain.emit.web.cljc.gate :as gate]
            [hive-domain.emit.web.cljc.source :as source]
            [hive-domain.emit.web.fixtures :as fixtures]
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

(defn- threshold-text [guard]
  (first (vals (:files (cljc/render (fixtures/lowered (threshold-spec guard))
                                    :threshold/m {:namespace 'demo.threshold})))))

(defn- refusal-of [guard text]
  (let [compiled (fixtures/lowered (threshold-spec guard))]
    (try
      (gate/check! text compiled
                   (plan/machine-plan compiled :threshold/m source/target nil)
                   (case-export/export-cases compiled :threshold/m {}))
      nil
      (catch clojure.lang.ExceptionInfo e (ex-data e)))))

(deftest a-constant-behind-a-threshold-turns-the-cljc-gate-red
  (let [guard [:and [:<= 5000 a] [:<= 7000 b]]
        text (threshold-text guard)]
    (is (nil? (refusal-of guard text)))
    (is (str/includes? text "(<= 7000 (:b state*))"))
    (is (= [:unsupported :cljc/gate-refused :replay]
           ((juxt :status :reason :step)
            (refusal-of guard (str/replace-first text "(<= 7000 (:b state*))"
                                                "(<= 7900 (:b state*))")))))))

(deftest a-constant-with-a-factor-turns-the-cljc-gate-red
  (let [guard [:<= [:* 3 a] 30000]
        text (threshold-text guard)]
    (is (nil? (refusal-of guard text)))
    (is (str/includes? text "(<= (* 3 (:a state*)) 30000)"))
    (is (= [:unsupported :cljc/gate-refused :replay]
           ((juxt :status :reason :step)
            (refusal-of guard (str/replace-first text "(<= (* 3 (:a state*)) 30000)"
                                                "(<= (* 3 (:a state*)) 30300)")))))))

(def ^:private many
  "So many fields that the points one field away from the starting points alone
   are more than `hive-domain.emit.web.probe/near-cases-limit`."
  (mapv #(keyword (str "f" %)) (range 90)))

(defn- many-spec
  "The fields of `many`, which stay 0, and a counter z that gives a dozen starting
   points. `go` asks every field to be at most 5000."
  []
  (let [z [:get [:var :state] :z]
        state #(assoc (zipmap many (repeat 0)) :z %)
        step (fn [id guard]
               {:id id :state :many/state :input :many/none :input-domain [{}]
                :guard guard :updates {:z [:+ z 1]}})]
    {:domain/id :many/v1
     :domain/version "0.1.0"
     :types {:many/state (into [:map {:closed true} [:z [:int {:min 0 :max 12}]]]
                               (map #(vector % [:int {:min 0 :max 1000000}])) many)
             :many/none [:map {:closed true}]}
     :laws {}
     :machines
     {:many/m
      {:state :many/state
       :state-domain (mapv state (range 13))
       :initial (state 0)
       :transitions
       {:many/go (step :many/go (into [:and [:< z 8]]
                                      (map #(vector :<= [:get [:var :state] %] 5000)) many))
        :many/on (step :many/on [:< z 12])}}}}))

(deftest a-constant-among-many-fields-turns-the-cljc-gate-red
  (let [compiled (fixtures/lowered (many-spec))
        text (first (vals (:files (cljc/render compiled :many/m {:namespace 'demo.many}))))
        core-plan (plan/machine-plan compiled :many/m source/target nil)
        export (case-export/export-cases compiled :many/m {})
        refusal (fn [text]
                  (try (gate/check! text compiled core-plan export)
                       nil
                       (catch clojure.lang.ExceptionInfo e (ex-data e))))]
    (is (nil? (refusal text)))
    (doseq [field [:f0 :f45 :f89]
            :let [right (str "(<= (" field " state*) 5000)")]]
      (testing (name field)
        (is (str/includes? text right))
        (is (= [:unsupported :cljc/gate-refused :replay]
               ((juxt :status :reason :step)
                (refusal (str/replace-first text right (str/replace right "5000" "5900"))))))))))

(defn- flat-spec
  "`many-spec` with a and b beside it. The threshold of `go` stands on a :max that
   one step of a does not move, because b is larger at every starting point, and
   behind a premise that is false there."
  []
  (let [field #(vector :get [:var :state] %)
        wide [:int {:min 0 :max 1000000}]
        premised [:implies [:< 0 (field :a)] [:<= 5000 [:max (field :a) (field :b)]]]]
    (-> (many-spec)
        (update-in [:types :many/state] conj [:a wide] [:b wide])
        (update-in [:machines :many/m :state-domain] (partial mapv #(assoc % :a 0 :b 1)))
        (update-in [:machines :many/m :initial] assoc :a 0 :b 1)
        (update-in [:machines :many/m :transitions :many/go :guard] conj premised))))

(deftest a-constant-on-the-flat-side-of-a-max-turns-the-cljc-gate-red
  (let [compiled (fixtures/lowered (flat-spec))
        text (first (vals (:files (cljc/render compiled :many/m {:namespace 'demo.flat}))))
        core-plan (plan/machine-plan compiled :many/m source/target nil)
        export (case-export/export-cases compiled :many/m {})
        refusal (fn [text]
                  (try (gate/check! text compiled core-plan export)
                       nil
                       (catch clojure.lang.ExceptionInfo e (ex-data e))))]
    (is (nil? (refusal text)))
    (is (str/includes? text "(<= 5000 (max"))
    (is (= [:unsupported :cljc/gate-refused :replay]
           ((juxt :status :reason :step)
            (refusal (str/replace-first text "(<= 5000 (max" "(<= 5900 (max")))))))
