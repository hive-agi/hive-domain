(ns hive-domain.evidence-expect-test
  "Expected violations. A machine may declare,
   with a reason, that one of its laws is violated: a documented defect the
   model reproduces on purpose. The violation is then reported as expected,
   the law stays `:failed` (never a pass of the law it violates), the module
   is not red for it, and a declared violation that the run does NOT find is
   red. Port doubles answer the hive-recife 0.2.1 ModelCheckResult shape."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.emit.component-names :as names]
            [hive-domain.evidence :as evidence]
            [hive-domain.failure :as failure]
            [hive-domain.law-names-fixture :as fixture]
            [hive-domain.prove :as prove]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private machine fixture/machine)

(def ^:private reason
  "the watermark follower skips an id; kept to reproduce the defect")

(defn- expecting
  "The two-lows tank declaring that `law` is violated, with a reason."
  [law]
  (assoc-in fixture/two-lows [:machines machine :expect] {law {:verdict :violated
                                                                :reason reason}}))

(defn- violating
  "A port double: the first run violates `law`'s component, the re-check
   without it passes over 4 states."
  [law]
  (fn
    ([_ _]
     {:status :fail
      :details {:counterexample {:violation-type :safety :length 2
                                 :states [{:tank/n 0} {:tank/n 1}]}
                :trace-info {:violation {:type :invariant
                                         :name (keyword "tank.model.run-1"
                                                        (names/component-name law))}}}})
    ([_ _ _] {:status :ok :details {:distinct-states 4}})))

(def ^:private clean
  (fn [_ _] {:status :ok :details {:distinct-states 4}}))

(defn- bundle-of
  [spec port]
  (let [art (domain/compile-domain spec)]
    (evidence/bundle art (assoc (prove/gather art {:model-check port} {}) :module "tank"))))

(defn- entry [bundle law] (get-in bundle [:machines machine :invariants law]))

(deftest an-expectation-is-declared-on-a-law-of-its-machine-with-a-reason
  (is (:valid? (domain/check (expecting :tank/low))))
  (testing "a law the machine does not check is a missing reference"
    (let [errors (:errors (domain/check (expecting :ghost/law)))]
      (is (= [{:kind :missing-reference :path [:machines machine :expect]
               :reference :ghost/law :expected :machine-law}]
             (mapv #(select-keys % [:kind :path :reference :expected]) errors)))))
  (testing "an expectation without a reason is refused"
    (is (not (:valid? (domain/check
                       (assoc-in fixture/two-lows [:machines machine :expect]
                                 {:tank/low {:verdict :violated}}))))))
  (testing "an empty reason is refused"
    (is (not (:valid? (domain/check
                       (assoc-in fixture/two-lows [:machines machine :expect]
                                 {:tank/low {:verdict :violated :reason ""}})))))))

(deftest a-found-expected-violation-is-reported-as-expected-not-as-a-pass
  (let [bundle (bundle-of (expecting :tank/low) (violating :tank/low))
        low (entry bundle :tank/low)]
    (is (nil? (evidence/explain bundle)) (pr-str (evidence/explain bundle)))
    (is (= [] (evidence/audit bundle)))
    (testing "the law it violates stays :failed, with the declared reason"
      (is (= :failed (:status low)))
      (is (= {:reason reason} (:expected low)))
      (is (= :failed (get-in bundle [:laws :tank/low :status]))))
    (testing "the other law is still checked by the re-check"
      (is (= :model-checked (:status (entry bundle :other/low)))))
    (testing "the pair says expected, never :tlc-violation"
      (is (= [{:subject {:machine machine :law :tank/low} :reason :expected-violation}]
             (:failures bundle))))
    (testing "the module is not red for it"
      (is (= :verified (evidence/run-verdict bundle))))
    (testing "a bundle written and read back is the same bundle"
      (let [file (java.io.File/createTempFile "hive-domain-expect" ".edn")]
        (evidence/write! file bundle)
        (is (= bundle (evidence/read file)))))))

(deftest an-expected-violation-that-is-not-found-is-red
  (testing "a clean run"
    (let [bundle (bundle-of (expecting :tank/low) clean)
          low (entry bundle :tank/low)]
      (is (nil? (evidence/explain bundle)) (pr-str (evidence/explain bundle)))
      (is (= {:reason reason} (:expected low)))
      (is (contains? (failure/pairs (:failures bundle))
                     [{:machine machine :law :tank/low} :expected-violation-missing]))
      (is (= :failures (evidence/run-verdict bundle)))))
  (testing "no model check at all"
    (let [bundle (bundle-of (expecting :tank/low) nil)]
      (is (contains? (failure/pairs (:failures bundle))
                     [{:machine machine :law :tank/low} :expected-violation-missing]))
      (is (not= :verified (evidence/run-verdict bundle))))))

(deftest an-unexpected-violation-is-still-red
  (let [bundle (bundle-of (expecting :tank/low) (violating :other/low))]
    (is (= #{[{:machine machine :law :other/low} :tlc-violation]
             [{:machine machine :law :tank/low} :expected-violation-missing]}
           (failure/pairs (:failures bundle))))
    (is (= :failures (evidence/run-verdict bundle)))))

(deftest a-bundle-cannot-declare-an-expectation-the-spec-does-not
  (let [spec (expecting :tank/low)
        art (domain/compile-domain spec)
        backend {:verify (fn [_] true)}
        honest (bundle-of spec (violating :tank/low))]
    (is (true? (:ok? (evidence/verify art backend honest))))
    (testing "an :expected added by hand is unsupported"
      (let [forged (bundle-of fixture/two-lows (violating :tank/low))
            forged (-> forged
                       (assoc-in [:machines machine :invariants :tank/low :expected]
                                 {:reason reason})
                       (assoc :failures [{:subject {:machine machine :law :tank/low}
                                          :reason :expected-violation}]))
            result (evidence/verify (domain/compile-domain fixture/two-lows) backend forged)]
        (is (false? (:ok? result)))
        (is (= :unsupported (:reason result)) (pr-str (select-keys result [:reason :unsupported])))))
    (testing "an :expected removed by hand is unsupported too"
      (let [stripped (update-in honest [:machines machine :invariants :tank/low]
                                dissoc :expected)
            result (evidence/verify art backend stripped)]
        (is (false? (:ok? result)))
        (is (= :unsupported (:reason result)))))))
