(ns hive-domain.law-kind-test
  "A machine lists a law under `:invariants` or `:liveness`, and only a law of
   that kind is judged there. A step law is proven at the steps of its own
   transition, so a machine that lists it gets nothing from that proof: the
   counter 0..3 below lists `step` (n <= 1), proven on a counter 0..1 and false
   at n = 2."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.joint-induction-test :as joint]
            [hive-domain.machine :as machine]
            [hive-domain.proof :as proof]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private n [:get [:var :state] :n])

(defn- listing-spec
  "The counter 0..3 beside `small`, a counter 0..1 whose transition the step law
   `step` is checked on. The counter lists that law under `bucket`; with a nil
   `bucket` it does not."
  [bucket]
  (cond-> (-> (#'joint/counter "own" @#'joint/true-pair @#'joint/up)
              (assoc-in [:types :own/low] [:map {:closed true} [:n [:int {:min 0 :max 1}]]])
              (assoc-in [:laws :own/step]
                        {:kind :relation :params {} :assert [:<= n 1] :targets #{:ansatz}
                         :checked-on {:transition :own/rise}})
              (assoc-in [:machines :own/small]
                        {:state :own/low :initial {:n 0} :commands {}
                         :invariants [] :liveness [] :terminal [:= n 1]
                         :transitions {:own/rise {:id :own/rise :state :own/low
                                                  :input :own/input :input-domain [{:by 1}]
                                                  :guard [:< n 1] :updates {:n [:+ n 1]}}}}))
    bucket (update-in [:machines :own/machine bucket] conj :own/step)))

(deftest a-step-law-that-another-machine-lists-is-never-verified
  (let [ruled (fn [spec]
                (try (:verdict (#'joint/pipeline spec @#'joint/oracle))
                     (catch clojure.lang.ExceptionInfo e
                       (into (sorted-set) (map :reason) (:errors (ex-data e))))))]
    (is (= :verified (ruled (listing-spec nil))))
    (doseq [bucket [:invariants :liveness]]
      (is (= #{:law-kind-mismatch} (ruled (listing-spec bucket))) (pr-str bucket)))))

(deftest a-stored-bundle-of-a-listed-step-law-is-unsupported
  ;; What 0.5.3 wrote for a spec `check` refuses now. Its hash and its lowering
  ;; version still fit, so the rows themselves have to tell.
  (doseq [[bucket kind] {:invariants :invariant :liveness :liveness}]
    (testing (pr-str bucket)
      (let [artifact (domain/compile-unchecked (domain/normalize (listing-spec bucket)))
            backend (@#'joint/oracle artifact)
            bundle (evidence/bundle (proof/prove! artifact backend) {:module "own"})]
        (is (= :proven (get-in bundle [:laws :own/step :status])))
        (is (= :current (evidence/status (:domain artifact) bundle)))
        (is (= [{:path [:machines :own/machine bucket :own/step]
                 :claimed kind :supported :relation}]
               (evidence/audit bundle)))
        (is (= :unsupported (evidence/run-verdict bundle)))
        (is (= :unsupported (evidence/run-verdict (:domain artifact) bundle)))
        (is (= [false :unsupported]
               ((juxt :ok? :reason) (evidence/verify artifact backend bundle))))))))

(deftest a-machine-lists-only-laws-of-the-kind-of-the-list
  (let [law {:params {:state :own/state} :when [:<= n 2] :assert [:>= n 0]}
        listed (fn [bucket law]
                 (-> (listing-spec nil)
                     (assoc-in [:laws :own/listed] law)
                     (update-in [:machines :own/machine bucket] conj :own/listed)))
        found (fn [spec]
                (mapv #(select-keys % [:subject :reason :law :actual :expected])
                      (:errors (domain/check spec))))
        mismatch (fn [bucket kind expected]
                   [{:subject [:own/machine bucket :own/listed]
                     :reason :law-kind-mismatch :law :own/listed
                     :actual kind :expected expected}])
        temporal [:always-eventually :leads-to :liveness]]
    (testing "a list takes the laws of its own kind"
      (is (= [] (found (listed :invariants (assoc law :kind :invariant)))))
      (doseq [kind temporal]
        (is (= [] (found (listed :liveness (assoc law :kind kind)))) (pr-str kind))))
    (testing "a law between input and output, or of one step, is in neither"
      (doseq [step [(assoc law :kind :relation)
                    (assoc law :kind :relation :checked-on {:transition :own/up})]]
        (is (= (mismatch :invariants :relation [:invariant])
               (found (listed :invariants step))))
        (is (= (mismatch :liveness :relation temporal)
               (found (listed :liveness step))))))
    (testing "a liveness law is no invariant"
      (doseq [kind temporal]
        (is (= (mismatch :invariants kind [:invariant])
               (found (listed :invariants (assoc law :kind kind))))
            (pr-str kind))))
    (testing "`defmachine` refuses it as `check` does"
      (doseq [bucket [:invariants :liveness]]
        (is (= :hive-domain/invalid
               (try (machine/declaration-spec {:domain (listing-spec bucket)
                                               :machine :own/machine})
                    nil
                    (catch clojure.lang.ExceptionInfo e (:error (ex-data e))))))))))
