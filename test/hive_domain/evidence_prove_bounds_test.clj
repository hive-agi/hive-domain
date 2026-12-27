(ns hive-domain.evidence-prove-bounds-test
  "A bounded
   run is recorded as bounded whichever way it was cut and never stamps
   `:model-checked`; a re-check that gives no verdict, or a violation it cannot
   attribute, leaves a failure pair; an unattributed name is reproducible; and
   the data a prove run merges never claims more than its parts. Port doubles
   answer the hive-recife 0.2.1 ModelCheckResult shape."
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

(defn- art [] (domain/compile-domain fixture/two-lows))

(defn- bundle-of
  ([port] (bundle-of port {}))
  ([port data]
   (let [a (art)]
     (evidence/bundle a (assoc (prove/gather a (if port {:model-check port} {}) data)
                               :module "tank")))))

(defn- ok-with [options]
  (fn [_ _] {:status :ok :details {:distinct-states 4} :options options}))

(defn- statuses [bundle]
  (update-vals (get-in bundle [:machines machine :invariants]) :status))

(defn- violation [component]
  {:status :fail
   :details {:counterexample {:violation-type :safety :length 2
                              :states [{:tank/n 0} {:tank/n 1}]}
             :trace-info {:violation {:type :invariant :name component}}}})

(def ^:private low-violated
  (violation (keyword "tank.model.run-1" (names/component-name :tank/low))))

;; H5 -------------------------------------------------------------------------

(deftest a-run-cut-through-tlc-args-is-bounded
  (doseq [args [["-simulate"] ["-depth" "3"] ["-simulate" "num=10"] ["-generate"]]]
    (let [b (bundle-of (ok-with {:run-local true :tlc-args args}))]
      (is (true? (get-in b [:model-checks machine :bounded?])) (pr-str args))))
  (testing "tlc-args that cut nothing claim no bound"
    (is (false? (get-in (bundle-of (ok-with {:tlc-args ["-workers" "2"]}))
                        [:model-checks machine :bounded?])))))

;; H6 -------------------------------------------------------------------------

(deftest a-bounded-run-never-stamps-model-checked
  (doseq [options [{:depth 10} {:simulate true} {:tlc-args ["-simulate"]}]]
    (let [b (bundle-of (ok-with options))]
      (is (nil? (evidence/explain b)) (pr-str (evidence/explain b)))
      (is (= [] (evidence/audit b)))
      (is (= {:tank/low :unproven :other/low :unproven} (statuses b)) (pr-str options))
      (is (not-any? #{:model-checked} (map :status (vals (:laws b)))))
      (testing "the run itself is still recorded, as bounded"
        (is (= 4 (get-in b [:model-checks machine :distinct-states])))
        (is (true? (get-in b [:model-checks machine :bounded?]))))))
  (testing "a hand-made :model-checked stamp on a bounded run is unsupported"
    (let [exhaustive (bundle-of (ok-with {:run-local true}))
          forged (assoc-in exhaustive [:model-checks machine :bounded?] true)]
      (is (= :model-checked (get-in exhaustive [:machines machine :invariants :tank/low :status])))
      (is (seq (evidence/audit forged))))))

;; H3 -------------------------------------------------------------------------

(deftest a-recheck-violation-it-cannot-attribute-is-a-machine-failure
  (let [port (fn ([_ _] low-violated)
               ([_ _ _] (assoc-in (violation :tank.model.run-2/mystery)
                                  [:details :counterexample :violation-type] :deadlock)))
        b (bundle-of port)]
    (is (nil? (evidence/explain b)) (pr-str (evidence/explain b)))
    (is (= #{[{:machine machine :law :tank/low} :tlc-violation]
             [{:machine machine} :tlc-violation]}
           (failure/pairs (:failures b))))
    (is (= :unproven (:other/low (statuses b))))))

;; H4 -------------------------------------------------------------------------

(deftest a-recheck-that-gives-no-verdict-leaves-a-trace
  (testing "a :skip re-check"
    (let [b (bundle-of (fn ([_ _] low-violated)
                         ([_ _ _] {:status :skip :details {:reason :indeterminate}})))]
      (is (contains? (failure/pairs (:failures b)) [{:machine machine} :tlc-error]))
      (is (= :unproven (:other/low (statuses b))))))
  (testing "an ArityException thrown from INSIDE a 3-arity port"
    (let [inner (fn [a b] [a b])
          b (bundle-of (fn ([_ _] low-violated)
                         ([x y _] (inner x y :extra))))]
      (is (contains? (failure/pairs (:failures b)) [{:machine machine} :tlc-error]))))
  (testing "a port without the 3-arity is no re-check, and no failure"
    (let [b (bundle-of (fn [_ _] low-violated))]
      (is (= [{:subject {:machine machine :law :tank/low} :reason :tlc-violation}]
             (:failures b)))
      (is (not (contains? (get-in b [:model-checks machine]) :recheck))))))

;; H2 -------------------------------------------------------------------------

(deftest an-unattributed-name-keeps-only-the-component
  (let [named (fn [ns-part]
                (bundle-of (fn [_ _] (violation (keyword ns-part "low")))))]
    (is (= ["low"] (get-in (named "hive-domain.recife-prove.machine-123") [:model-checks machine :unattributed])))
    (is (= (named "hive-domain.recife-prove.machine-1") (named "hive-domain.recife-prove.machine-2"))
        "two runs differing only in the lowered namespace give the same bundle")))

(deftest the-lowered-model-spec-names-its-machine
  (let [a (art)
        source (#'recife-port/lowered-source a machine 'hive-domain.recife-prove.x [])]
    (is (not (re-find #"ModelSpec for \.\"" source)))
    (is (re-find #"tank/machine" source))))

;; Residue --------------------------------------------------------------------

(deftest supplied-data-never-claims-more-than-the-run
  (testing "a supplied :ok entry for a machine whose own run gave no verdict is dropped"
    (let [supplied {:model-checks {machine {:verdict :ok :distinct-states 99
                                            :laws [:tank/low :other/low]}}}
          b (bundle-of (fn [_ _] {:status :skip :details {:reason :tlc-error}}) supplied)]
      (is (empty? (:model-checks b)) (pr-str (:model-checks b)))
      (is (not-any? #{:model-checked} (vals (statuses b))))
      (is (contains? (failure/pairs (:failures b)) [{:machine machine} :tlc-error]))))
  (testing "a supplied entry for a machine the artifact does not declare is dropped"
    (let [b (bundle-of nil {:model-checks {:ghost/machine {:verdict :ok :distinct-states 3
                                                           :laws [:tank/low]}}})]
      (is (not (contains? (:model-checks b) :ghost/machine)))))
  (testing "supplied tests and conformance are bounded to declared ids"
    (let [gathered (prove/gather (art) {} {:tests {:tank/low {:seeds [1] :trials 5}
                                                   :ghost/law {:seeds [1] :trials 5}}
                                           :conformance {:ghost/machine {:status :tested}}})]
      (is (= [:tank/low] (keys (:tests gathered))))
      (is (empty? (:conformance gathered)))))
  (testing "a supplied entry claiming laws its machine does not check keeps only the machine's"
    (let [b (bundle-of nil {:model-checks {machine {:verdict :ok :distinct-states 3
                                                    :laws [:tank/low :ghost/law]}}})]
      (is (= [:tank/low] (get-in b [:model-checks machine :laws])))))
  (testing "a supplied entry without a port run is kept, as before"
    (let [b (bundle-of nil {:model-checks {machine {:verdict :ok :distinct-states 3
                                                    :laws [:tank/low]}}})]
      (is (= :model-checked (:tank/low (statuses b)))))))
