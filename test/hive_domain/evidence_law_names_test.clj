(ns hive-domain.evidence-law-names-test
  "A violation is attributed to a law only through the lowering's component
   table, and a model-check entry records the options its run used. Port
   doubles answer the hive-recife 0.2.1 ModelCheckResult shape."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.emit.component-names :as names]
            [hive-domain.evidence :as evidence]
            [hive-domain.failure :as failure]
            [hive-domain.law-names-fixture :as fixture]
            [hive-domain.prove :as prove]
            [hive-domain.recife-port :as recife-port]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private machine fixture/machine)

(defn- bundle-of
  [spec port]
  (let [art (domain/compile-domain spec)]
    (evidence/bundle art (assoc (prove/gather art {:model-check port} {}) :module "tank"))))

(defn- violating
  "A port double whose run reports a violation of the component `component`,
   in a namespace of its own, as hive-recife 0.2.1 does."
  [component]
  (fn [_ _]
    {:status :fail
     :details {:counterexample {:violation-type :safety :length 4
                                :states [{:tank/n 0} {:tank/n 1} {:tank/n 2} {:tank/n 3}]}
               :trace-info {:violation {:type :invariant
                                        :name (keyword "tank.model.run-1" component)}}}
     :options {:run-local true :workers 1 :no-deadlock true}}))

(defn- statuses
  [bundle]
  (update-vals (get-in bundle [:machines machine :invariants]) :status))

(defn- rechecking
  "A port double held to the port's contract: its first run violates
   `component`; a re-check without the `excluded` laws passes over 4 states."
  [component]
  (fn
    ([artifact id] ((violating component) artifact id))
    ([_ _ excluded]
     {:status :ok :details {:distinct-states 4}
      :options {:run-local true :workers 1 :no-deadlock true}
      :excluded excluded})))

(deftest a-recheck-without-the-refuted-law-checks-the-others
  (let [bundle (bundle-of fixture/two-lows (rechecking (names/component-name :tank/low)))]
    (is (nil? (evidence/explain bundle)) (pr-str (evidence/explain bundle)))
    (is (= [] (evidence/audit bundle)))
    (is (= {:tank/low :failed :other/low :model-checked} (statuses bundle)))
    (is (= {:verdict :ok :distinct-states 4 :laws [:other/low]
            :options {:run-local true :workers 1 :no-deadlock true} :bounded? false}
           (get-in bundle [:model-checks machine :recheck])))
    (is (= [{:subject {:machine machine :law :tank/low} :reason :tlc-violation}]
           (:failures bundle)))))

(deftest the-tank-reproduction-fails-the-false-law-alone
  (let [bundle (bundle-of fixture/two-lows (violating (names/component-name :tank/low)))]
    (is (nil? (evidence/explain bundle)) (pr-str (evidence/explain bundle)))
    (is (= [] (evidence/audit bundle)))
    (is (= [:tank/low] (get-in bundle [:model-checks machine :violated])))
    (testing "the false law is :failed; the true one is not claimed by a run that stopped"
      (is (= {:tank/low :failed :other/low :unproven} (statuses bundle))))
    (is (= [{:subject {:machine machine :law :tank/low} :reason :tlc-violation}]
           (:failures bundle)))))

(deftest a-short-name-alone-is-never-attributed
  (let [bundle (bundle-of fixture/two-lows (violating "low"))]
    (is (nil? (evidence/explain bundle)) (pr-str (evidence/explain bundle)))
    (is (not-any? #{:failed} (vals (statuses bundle))))
    (testing "a name outside the table is a machine-level failure keeping the component name"
      (is (= ["low"] (get-in bundle [:model-checks machine :unattributed])))
      (is (= [{:subject {:machine machine} :reason :tlc-violation}] (:failures bundle))))))

(deftest a-colliding-model-is-refused-by-name-not-run
  (let [ran (atom 0)
        bundle (bundle-of (fixture/spec [[:tank/a+b 2] [:tank/a-PLUS-pb 3]])
                          (fn [_ _] (swap! ran inc) {:status :ok :details {:distinct-states 4}}))]
    (is (zero? @ran))
    (is (nil? (evidence/explain bundle)) (pr-str (evidence/explain bundle)))
    (is (empty? (:model-checks bundle)))
    (is (= #{[{:machine machine :law :tank/a-PLUS-pb} :identifier-collision]
             [{:machine machine :law :tank/a+b} :identifier-collision]}
           (failure/pairs (:failures bundle))))))

(defn- ok-with
  [options]
  (fn [_ _] {:status :ok :details {:distinct-states 4} :options options}))

(deftest a-model-check-records-the-options-its-run-used
  (let [exhaustive {:run-local true :workers 1 :no-deadlock true}
        cut {:run-local true :workers 2 :no-deadlock false :depth 10}
        a (bundle-of fixture/two-lows (ok-with exhaustive))
        b (bundle-of fixture/two-lows (ok-with cut))]
    (is (= exhaustive (get-in a [:model-checks machine :options])))
    (is (= cut (get-in b [:model-checks machine :options])))
    (testing ":bounded? is derived from the options: a depth or simulation cut"
      (is (false? (get-in a [:model-checks machine :bounded?])))
      (is (true? (get-in b [:model-checks machine :bounded?]))))
    (testing "a run that reports no options claims no bound either way"
      (is (not (contains? (get-in (bundle-of fixture/two-lows
                                             (fn [_ _] {:status :ok :details {:distinct-states 4}}))
                                  [:model-checks machine])
                          :bounded?))))
    (testing "a bundle written and read back keeps them"
      (let [file (java.io.File/createTempFile "hive-domain-bundle" ".edn")]
        (evidence/write! file b)
        (is (= cut (get-in (evidence/read file) [:model-checks machine :options])))
        (is (= b (evidence/read file)))))))

(deftest a-prove-run-checks-deadlock-because-the-spec-opts-win
  ;; The lowered ModelSpec carries :opts {:no-deadlock false}; the port's
  ;; default is :no-deadlock true. The spec must win, or a prove run silently
  ;; stops checking deadlock (recife adds -deadlock only for a truthy value).
  (let [art (domain/compile-domain fixture/two-lows)
        ns-sym (#'recife-port/lowered-namespace machine)
        source (#'recife-port/lowered-source art machine ns-sym [])
        model-spec (some #(when (and (seq? %) (= 'defn (first %)) (= 'model-spec (second %)))
                            (last %))
                         (read-string (str "[" (subs source (.indexOf ^String source "(ns")) "]")))]
    (is (true? (:no-deadlock @#'recife-port/run-options)) "the port default skips deadlock")
    (is (= {:no-deadlock false} (:opts model-spec)))
    (is (false? (:no-deadlock (#'recife-port/options-of model-spec))))
    (is (false? (:no-deadlock (#'recife-port/options-of {:opts {:no-deadlock false}}))))))
