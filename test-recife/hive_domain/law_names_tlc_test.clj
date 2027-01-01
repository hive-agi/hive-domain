(ns hive-domain.law-names-tlc-test
  "The review's law-name reproduction with REAL TLC: `:tank/low` (false) and
   `:other/low` (true) share a short name. Run from a warm :recife-test REPL
   started after `mkdir -p classes`; two bounded TLC runs of 4 states, one
   after the other."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.law-names-fixture :as fixture]
            [hive-domain.prove :as prove]
            [hive-domain.recife-port :as recife-port]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(deftest the-false-law-fails-and-the-true-one-is-model-checked
  (let [artifact (domain/compile-domain fixture/two-lows)
        data (prove/gather artifact {:model-check (recife-port/port)} {})
        bundle (evidence/bundle artifact (assoc data :module "tank"))
        check (get-in bundle [:model-checks fixture/machine])]
    (is (nil? (evidence/explain bundle)) (pr-str (evidence/explain bundle)))
    (is (= [] (evidence/audit bundle)))
    (is (= {:tank/low :failed :other/low :model-checked}
           (update-vals (get-in bundle [:machines fixture/machine :invariants]) :status))
        (pr-str check))
    (testing "the violation is attributed through the table, the re-check covers the rest"
      (is (= [:tank/low] (:violated check)))
      (is (= :ok (get-in check [:recheck :verdict])))
      (is (= [:other/low] (get-in check [:recheck :laws]))))
    (testing "both runs record the options they used: deadlock is checked"
      (is (= {:run-local true :workers 1 :no-deadlock false} (:options check)))
      (is (= {:run-local true :workers 1 :no-deadlock false} (get-in check [:recheck :options])))
      (is (false? (:bounded? check))))
    (is (= [{:subject {:machine fixture/machine :law :tank/low} :reason :tlc-violation}]
           (:failures bundle)))))

(deftest a-model-check-prints-no-operator-dump
  (let [artifact (domain/compile-domain fixture/two-lows)
        verdict (atom nil)
        printed (with-out-str
                  (reset! verdict (:status ((recife-port/port) artifact fixture/machine))))]
    (is (= :fail @verdict))
    (is (= "" printed))))

(defn- flag-spec
  "A flag that is set once and never cleared. Its one liveness law, of `kind`,
   names its state parameter `parameter` and claims that `from` leads to `to`."
  [kind parameter from to]
  (let [flag [:get [:var :state] :flag/on]
        read-flag [:get [:var parameter] :flag/on]]
    {:domain/id :flag/v1
     :types {:flag/state [:map {:closed true} [:flag/on :boolean]]
             :flag/input [:enum :go]}
     :laws {:flag/law {:kind kind :params {parameter :flag/state}
                       :when [:= read-flag from] :assert [:= read-flag to]}}
     :machines {:flag/machine
                {:state :flag/state :initial {:flag/on false}
                 :invariants [] :liveness [:flag/law] :terminal [:= flag true]
                 :transitions {:flag/set {:id :flag/set :state :flag/state
                                          :input :flag/input :input-domain [:go]
                                          :guard [:= flag false]
                                          :updates {:flag/on true}}}}}}))

(defn- stamped
  "What a real TLC run stamps on the law of `spec`:
   `[TLC verdict, law status, run verdict]`."
  [spec]
  (let [artifact (domain/compile-domain spec)
        data (prove/gather artifact {:model-check (recife-port/port)} {})
        bundle (evidence/bundle artifact (assoc data :module "flag"))]
    [(get-in bundle [:model-checks :flag/machine :verdict])
     (get-in bundle [:machines :flag/machine :liveness :flag/law :status])
     (evidence/run-verdict artifact bundle)]))

(deftest the-name-of-the-state-parameter-does-not-change-the-verdict
  (doseq [kind [:leads-to :always-eventually]
          parameter [:state :s]]
    (testing (str kind " over " parameter)
      (is (= [:violated :failed :failures]
             (stamped (flag-spec kind parameter true false)))
          "the flag is never cleared, so the law is false")
      (is (= [:ok :model-checked :verified]
             (stamped (flag-spec kind parameter false true)))
          "the flag is set, so the law is true"))))

(defn- as-invariant
  "`spec` with its law checked as an invariant instead of a liveness law."
  [spec]
  (-> spec
      (assoc-in [:laws :flag/law :kind] :invariant)
      (assoc-in [:machines :flag/machine :liveness] [])
      (assoc-in [:machines :flag/machine :invariants] [:flag/law])))

(deftest an-invariant-that-skips-its-assertion-at-the-initial-state-is-still-refuted
  ;; The premise is false at the initial state, so the initial check never
  ;; reaches the assertion. Only the set flag breaks the law.
  (let [invariant (fn [premise-parameter parameter]
                    (-> (as-invariant (flag-spec :invariant parameter true false))
                        (assoc-in [:laws :flag/law :when]
                                  [:= [:get [:var premise-parameter] :flag/on] true])
                        (assoc-in [:laws :flag/law :assert]
                                  [:not= [:get [:var parameter] :flag/on] true])))]
    (doseq [parameter [:state :s]]
      (testing (str parameter)
        (let [artifact (domain/compile-domain (invariant parameter parameter))
              data (prove/gather artifact {:model-check (recife-port/port)} {})
              bundle (evidence/bundle artifact (assoc data :module "flag"))]
          (is (= :violated (get-in bundle [:model-checks :flag/machine :verdict])))
          (is (= :failed (get-in bundle [:machines :flag/machine :invariants :flag/law :status])))
          (is (= :failures (evidence/run-verdict artifact bundle))))))
    (testing "two names for the state, one of them undeclared, are refused"
      (is (= [:law-parameter-ambiguous]
             (mapv :reason (:errors (domain/check (invariant :state :s)))))))))
