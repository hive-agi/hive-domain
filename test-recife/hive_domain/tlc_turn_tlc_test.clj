(ns hive-domain.tlc-turn-tlc-test
  "A module whose model check runs past its limit, then another module in the
   same process, with the real TLC: the second gets the verdict it gets alone."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.prove :as prove]
            [hive-domain.recife-port :as recife-port]
            [hive-domain.stage :as stage]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private top 20)

(defn- field [k] [:get [:var :state] k])

(def ^:private slow
  "Three counters: 9261 states."
  (let [n [:int {:min 0 :max top}]
        step (fn [k]
               (let [id (keyword "slow" (name k))]
                 [id {:id id :state :slow/state :input :slow/in :input-domain [:go]
                      :guard [:< (field k) top] :updates {k [:+ (field k) 1]}}]))]
    {:domain/id :slow/v1 :domain/version "1.0.0"
     :types {:slow/state [:map {:closed true} [:a n] [:b n] [:c n]] :slow/in [:enum :go]}
     :laws {:slow/fine {:kind :invariant :params {:state :slow/state}
                        :assert [:>= (field :a) 0]}}
     :machines {:slow/m {:state :slow/state :initial {:a 0 :b 0 :c 0}
                         :invariants [:slow/fine]
                         :terminal (into [:and] (for [k [:a :b :c]] [:= (field k) top]))
                         :transitions (into {} (map step) [:a :b :c])}}}))

(defn- small
  "One move. Its law is false after it when `broken?`."
  [broken?]
  {:domain/id :small/v1 :domain/version "1.0.0"
   :types {:small/state [:map {:closed true} [:on :boolean]] :small/in [:enum :go]}
   :laws {:small/law {:kind :invariant :params {:state :small/state}
                      :assert (if broken?
                                [:= (field :on) false]
                                [:in (field :on) #{true false}])}}
   :machines {:small/m {:state :small/state :initial {:on false}
                        :invariants [:small/law] :terminal [:= (field :on) true]
                        :transitions {:small/set {:id :small/set :state :small/state
                                                  :input :small/in :input-domain [:go]
                                                  :guard [:= (field :on) false]
                                                  :updates {:on true}}}}}})

(defn- lowered [spec] (domain/compile-unchecked (domain/normalize spec)))

(defn- seen [{:keys [model-checks failures]}]
  [(mapv (juxt :verdict :distinct-states) (vals model-checks)) (mapv :reason failures)])

(deftest the-next-module-after-an-overrun-gets-its-own-verdict
  (let [port (recife-port/port)
        [slow good bad] (map lowered [slow (small false) (small true)])
        ;; The first run is slow because the JVM is cold; the second is timed.
        _ (prove/model-checks slow port)
        began (System/nanoTime)
        full (seen (prove/model-checks slow port))
        full-ms (quot (- (System/nanoTime) began) 1000000)
        alone (into {} (for [artifact [good bad]]
                         [artifact (seen (prove/model-checks artifact port))]))]
    (is (= [[[:ok (* 21 21 21)]] []] full))
    (is (= [[[:ok 2]] []] (alone good)))
    (is (not= :ok (ffirst (first (alone bad)))))
    (let [rows (vec (for [i (range 12)
                          :let [next-one (if (even? i) bad good)
                                overruns (atom 0)
                                limit (max 200 (quot (* full-ms (+ 2 (mod i 6))) 10))]]
                      (do (prove/model-checks
                           slow port {:limits (stage/limits {:model-check limit :grace 100})
                                      :on-overrun (fn [_] (swap! overruns inc))})
                          {:row i :limit limit :overran? (pos? @overruns)
                           :expected (alone next-one)
                           :actual (seen (prove/model-checks next-one port))})))]
      (println "slow alone" full-ms "ms, runs past their limit"
               (count (filter :overran? rows)) "of" (count rows))
      (is (< 3 (count (filter :overran? rows))) "without an overrun this says nothing")
      (doseq [{:keys [row expected actual]} rows]
        (testing (str "row " row)
          (is (= expected actual)))))))
