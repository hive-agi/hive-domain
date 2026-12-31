(ns hive-domain.evidence-prove-test
  "The runners a prove run feeds its bundle from, through STUB ports: model-check
   intake (a hive-recife ModelCheckResult), mutant intake, conformance intake and
   the stable failure pairs. No tool runs here; `evidence-prove-live-test` runs
   the real ones."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.conformance :as conformance]
            [hive-domain.evidence :as evidence]
            [hive-domain.evidence-test :as base]
            [hive-domain.failure :as failure]
            [hive-domain.proof :as proof]
            [hive-domain.prove :as prove]
            [hive-domain.tools :as tools]
            [hive-domain.core :as domain]
            [hive-domain.workspace :as workspace]
            [hive-domain.mutate :as mutate]
            [hive-domain.examples.caixa :as caixa]
            [hive-domain.certificate :as cert]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private machine :tank/machine)

(defn- artifact [] @base/compiled)

(defn- bundle-of
  [ports data]
  (let [art (artifact)]
    (evidence/bundle art (assoc (prove/gather art ports data) :module "tank"))))

(defn- check-stub
  "A model-check port answering `result`, a hive-recife ModelCheckResult."
  [result]
  (fn [_artifact _machine-id] result))

(def ^:private counterexample
  {:violation-type :liveness
   :length 2
   :states [{:n 0 :m 3} {:n 1 :m 2}]})

(deftest model-check-intake-records-the-verdict-and-the-state-count
  (let [bundle (bundle-of {:model-check (check-stub {:status :ok
                                                     :details {:distinct-states 16}})} {})
        check (get-in bundle [:model-checks machine])]
    (is (nil? (evidence/explain bundle)) (pr-str (evidence/explain bundle)))
    (is (= {:verdict :ok :distinct-states 16
            :laws [:tank/conserved :tank/low :tank/eventually-drained]}
           check)
        "a run that reports no options claims no bound")
    (is (= {:recife {:status :ran}} (:tools bundle)))
    (testing "the checked laws are :model-checked, liveness included"
      (is (= :model-checked (get-in bundle [:laws :tank/low :status])))
      (is (= :model-checked (get-in bundle [:laws :tank/eventually-drained :status])))
      (is (= {:machine machine :distinct-states 16}
             (get-in bundle [:laws :tank/low :model-checked]))))
    (is (= [] (evidence/audit bundle)))
    (is (empty? (:failures bundle [])))))

(deftest a-liveness-law-has-its-own-entry-whatever-the-run
  (let [path [:machines machine :liveness :tank/eventually-drained]]
    (testing "no model check ran: :unproven"
      (is (= :unproven (get-in (bundle-of {} {}) (conj path :status)))))
    (testing "a clean check: :model-checked"
      (is (= :model-checked
             (get-in (bundle-of {:model-check (check-stub {:status :ok
                                                           :details {:distinct-states 4}})} {})
                     (conj path :status)))))))

(deftest a-refuted-liveness-law-is-failed-and-keeps-its-counterexample
  (let [result {:status :fail
                :details {:counterexample counterexample
                          :trace-info {:violation {:type :back-to-state
                                                   :name :tank.model/tank++eventually-drained}}}}
        bundle (bundle-of {:model-check (check-stub result)} {})
        entry (get-in bundle [:machines machine :liveness :tank/eventually-drained])]
    (is (nil? (evidence/explain bundle)) (pr-str (evidence/explain bundle)))
    (is (= :failed (:status (get-in bundle [:laws :tank/eventually-drained]))))
    (is (= [] (evidence/audit bundle)))
    (testing "the failed entry names the refutation and keeps the replayable trace"
      (is (= :failed (:status entry)))
      (is (= :tlc-violation (:reason entry)))
      (is (= {:machine machine :counterexample counterexample} (:refuted entry))))
    (testing "the failure pair names the law"
      (is (contains? (failure/pairs (:failures bundle))
                     [{:machine machine :law :tank/eventually-drained} :tlc-violation])))
    (testing "a failed status the data does not support is caught by the audit"
      (let [forged (assoc-in (bundle-of {} {}) (conj [:machines machine :liveness
                                                      :tank/eventually-drained] :status)
                             :failed)]
        (is (= 1 (count (evidence/audit forged))))))))

(deftest an-endless-run-without-a-name-refutes-the-laws-that-are-false-on-it
  (let [refuted (fn [counterexample]
                  (let [entry (get-in (bundle-of {:model-check
                                                  (check-stub {:status :fail
                                                               :details {:counterexample counterexample
                                                                         :trace-info {:violation {:type :back-to-state}}}})}
                                                 {})
                                      [:machines machine :liveness :tank/eventually-drained])]
                    [(:status entry) (get-in entry [:refuted :counterexample])]))
        endless {:violation-type :liveness :length 2 :loop-to 0
                 :states [{:hive-domain/state {:n 0 :m 3}} {:hive-domain/state {:n 1 :m 2}}]}]
    (is (= [:failed endless] (refuted endless)) "and the user gets where the run goes back to")))

(deftest a-violation-that-names-no-law-is-a-machine-failure
  (let [bundle (bundle-of {:model-check
                           (check-stub {:status :fail
                                        :details {:counterexample
                                                  (assoc counterexample :violation-type :safety)
                                                  :trace-info {}}})} {})]
    (is (= [{:subject {:machine machine} :reason :tlc-violation}] (:failures bundle)))
    (is (= :unproven (get-in bundle [:laws :tank/low :status])))))

(deftest a-skip-is-never-model-checked
  (testing "an indeterminate run is an error, not a pass"
    (let [bundle (bundle-of {:model-check
                             (check-stub {:status :skip :details {:reason :indeterminate}})} {})]
      (is (empty? (:model-checks bundle)))
      (is (not-any? #{:model-checked} (map :status (vals (:laws bundle)))))
      (is (= [{:subject {:machine machine} :reason :tlc-error}] (:failures bundle)))))
  (testing "a checker that could not run is unavailable, with the reason"
    (let [bundle (bundle-of {:model-check
                             (check-stub {:status :skip :details {:reason :recife-absent}})} {})]
      (is (= [{:subject {:tool :recife} :reason :tool-unavailable}] (:failures bundle)))
      (is (= :unavailable (get-in bundle [:tools :recife :status])))
      (is (string? (get-in bundle [:tools :recife :reason]))))))

(deftest an-ok-without-a-state-count-is-not-a-pass
  (let [bundle (bundle-of {:model-check (check-stub {:status :ok :details {}})} {})]
    (is (empty? (:model-checks bundle)))
    (is (= [{:subject {:machine machine} :reason :tlc-error}] (:failures bundle)))))

(deftest an-absent-checker-is-said-so-and-never-passes
  (let [bundle (bundle-of {:model-check (tools/unavailable "recife is absent")} {})]
    (is (= {:recife {:status :unavailable :reason "recife is absent"}} (:tools bundle)))
    (is (empty? (:model-checks bundle)))
    (is (not-any? #{:model-checked} (map :status (vals (:laws bundle)))))
    (is (= [{:subject {:tool :recife} :reason :tool-unavailable}] (:failures bundle)))))

(deftest a-model-check-of-one-machine-never-covers-another
  ;; Review finding: covering-checks looked a law up in EVERY machine's result,
  ;; so a law shared by two machines became :model-checked on a machine that
  ;; was never checked (its own run gave no verdict).
  (let [two (assoc-in base/spec [:machines :tank/machine2]
                      (get-in base/spec [:machines machine]))
        art (domain/compile-domain two)
        check (fn [_ id] (if (= id machine)
                           {:status :ok :details {:distinct-states 4}}
                           {:status :skip :details {:reason :tlc-error}}))
        bundle (evidence/bundle art (assoc (prove/gather art {:model-check check} {})
                                           :module "tank"))
        other (get-in bundle [:machines :tank/machine2])]
    (is (= :model-checked (get-in bundle [:machines machine :invariants :tank/low :status])))
    (is (not-any? #{:model-checked}
                  (map :status (concat (vals (:invariants other)) (vals (:liveness other)))))
        (pr-str other))
    (testing "and a refutation found on one machine does not fail the other's entry"
      (let [refute (fn [_ id] (if (= id machine)
                                {:status :fail
                                 :details {:counterexample counterexample
                                           :trace-info {:violation {:name :tank.model/tank++low}}}}
                                {:status :ok :details {:distinct-states 4}}))
            bundle (evidence/bundle art (assoc (prove/gather art {:model-check refute} {})
                                               :module "tank"))]
        (is (= :failed (get-in bundle [:machines machine :invariants :tank/low :status])))
        (is (= :model-checked
               (get-in bundle [:machines :tank/machine2 :invariants :tank/low :status])))))))

(deftest every-stamp-names-the-machine-of-its-entry
  ;; Machine B's entry carried
  ;; {:status :model-checked :model-checked {:machine A}}, and with two :ok runs
  ;; every entry carried ONE run. Pinned through the prove path (gather ->
  ;; bundle): each stamp names its own machine and its own run's state count,
  ;; and a violated run never raises a status.
  (let [two (assoc-in base/spec [:machines :tank/machine2]
                      (get-in base/spec [:machines machine]))
        art (domain/compile-domain two)
        bundle-of (fn [check data]
                    (evidence/bundle art (assoc (prove/gather art {:model-check check} data)
                                                :module "tank")))
        stamps (fn [bundle]
                 (set (for [[m {:keys [invariants liveness]}] (:machines bundle)
                            [law entry] (concat invariants liveness)
                            k [:model-checked :refuted]
                            :when (get entry k)]
                        [m law k (get-in entry [k :machine])])))
        own? (fn [bundle] (every? (fn [[m _ _ stamped]] (= m stamped)) (stamps bundle)))
        tests {:tank/low {:seeds [1] :trials 10} :tank/conserved {:seeds [1] :trials 10}}]
    (testing "two machines, one run: the unchecked machine carries no stamp"
      (let [b (bundle-of (fn [_ id] (if (= id machine)
                                      {:status :ok :details {:distinct-states 4}}
                                      {:status :skip :details {:reason :tlc-error}}))
                         {})]
        (is (own? b) (pr-str (stamps b)))
        (is (= #{:unproven}
               (set (map :status (vals (get-in b [:machines :tank/machine2 :invariants])))))
            (pr-str (get-in b [:machines :tank/machine2])))))
    (testing "two machines, two runs: each entry carries its own run"
      (let [b (bundle-of (fn [_ id] {:status :ok
                                     :details {:distinct-states (if (= id machine) 4 9)}})
                         {})]
        (is (own? b) (pr-str (stamps b)))
        (is (= {:machine machine :distinct-states 4}
               (get-in b [:machines machine :invariants :tank/low :model-checked])))
        (is (= {:machine :tank/machine2 :distinct-states 9}
               (get-in b [:machines :tank/machine2 :invariants :tank/low :model-checked])))))
    (testing "a violated run fails its law and never stamps :tested or higher"
      (let [b (bundle-of (fn [_ id] (if (= id machine)
                                      {:status :ok :details {:distinct-states 4}}
                                      {:status :fail
                                       :details {:counterexample counterexample
                                                 :trace-info {:violation {:name :tank.model/tank++low}}}}))
                         {:tests tests})
            low (get-in b [:machines :tank/machine2 :invariants :tank/low])]
        (is (own? b) (pr-str (stamps b)))
        (is (= :failed (:status low)) (pr-str low))
        (is (= :tank/machine2 (get-in low [:refuted :machine])))
        (is (not (contains? low :model-checked)) (pr-str low))
        (is (= :model-checked (get-in b [:machines machine :invariants :tank/low :status])))
        (is (= :tank/machine (get-in b [:machines machine :invariants :tank/low :model-checked :machine])))))))

(deftest a-bundle-with-a-failure-does-not-verify
  ;; Review finding: verify answered {:ok? true :reason :verified} for a bundle
  ;; holding a :failed law, a surviving mutant, a run with no verdict or an
  ;; absent checker; only a conformance failure failed it.
  (let [store (atom {})
        backend (proof/ansatz-backend (#'base/kernel store #{}))
        art (proof/prove! (artifact) backend)
        bundle (fn [ports] (evidence/bundle art (assoc (prove/gather art ports {}) :module "tank")))
        refuted {:model-check (check-stub {:status :fail
                                           :details {:counterexample counterexample
                                                     :trace-info {:violation {:name :tank.model/tank++low}}}})}]
    (testing "the honest bundle without failures still verifies"
      (is (true? (:ok? (evidence/verify art backend (bundle {}))))))
    (doseq [[label ports] {"a refuted law" refuted
                           "a surviving mutant" {:mutants (fn [_] [{:transition :tank/move
                                                                    :dropped [:> 1 0]}])}
                           "a run with no verdict" {:model-check (check-stub {:status :skip
                                                                              :details {:reason :tlc-error}})}
                           "an absent checker" {:model-check (tools/unavailable "absent")}}]
      (testing label
        (let [result (evidence/verify art backend (bundle ports))]
          (is (false? (:ok? result)) (pr-str (select-keys result [:ok? :reason])))
          (is (seq (:failures result))))))))

(deftest a-port-that-throws-is-a-tlc-error-not-a-crash
  ;; Review finding: recife throws ex-info on a machine whose state keys are not
  ;; namespaced (tank, caixa without fairness); gather let it escape, so the
  ;; prove task died instead of recording the run as giving no verdict.
  (let [boom (fn [_ _] (throw (ex-info "For the initial state, all the keywords should be namespaced" {})))
        bundle (bundle-of {:model-check boom} {})]
    (is (empty? (:model-checks bundle)))
    (is (not-any? #{:model-checked} (map :status (vals (:laws bundle)))))
    (is (= [{:subject {:machine machine} :reason :tlc-error}] (:failures bundle)))))

(deftest failure-pairs-survive-a-write-and-read
  ;; Review finding: failure/failures de-duplicated by pr-str; after a bundle
  ;; is written (keys sorted) and read back, a recorded pair printed differently
  ;; from the derived one and every pair appeared twice.
  (let [bundle (bundle-of {:model-check (check-stub {:status :fail
                                                     :details {:counterexample counterexample
                                                               :trace-info {:violation {:name :tank.model/tank++low}}}})
                           :mutants (fn [_] [{:transition :tank/move :dropped [:> 1 0]}])}
                          {})
        file (java.io.File/createTempFile "hive-domain-bundle" ".edn")
        read-back (do (evidence/write! file bundle) (evidence/read file))]
    (is (= 2 (count (:failures bundle))))
    (is (= (failure/failures bundle) (failure/failures read-back)))))

(deftest mutant-intake-reports-the-surviving-guards
  (let [survivor {:transition :tank/move :dropped [:> 1 0] :machine {}}
        bundle (bundle-of {:mutants (fn [_machine] [survivor])} {})]
    (is (nil? (evidence/explain bundle)))
    (is (= {:mutants 1 :unjustified [{:transition :tank/move :dropped [:> 1 0]}]
            :domain-exits []
            :negated {:mutants 1 :unjustified [] :equivalent []}}
           (get-in bundle [:mutants machine])))
    (is (= [{:subject {:machine machine :transition :tank/move :dropped [:> 1 0]}
             :reason :mutant-survived}]
           (:failures bundle)))
    (testing "every mutant refuted is no failure"
      (is (empty? (:failures (bundle-of {:mutants (fn [_] [])} {})))))))

(deftest conformance-intake-keeps-tested-with-or-without-seeds
  (let [seeded (conformance/entry {:status :tested :seeds [1 2] :traces 10 :steps 50})
        seedless (conformance/entry {:status :tested :seeds [] :traces 3 :steps 9})]
    (is (= {:status :tested :seeds [1 2] :traces 10 :steps 50} seeded))
    (testing "traces from exploration or recife carry no seed and are evidence"
      (is (= {:status :tested :seeds [] :traces 3 :steps 9} seedless)))
    (testing "bounds and uncovered commands are copied when present"
      (is (= {:status :tested :seeds [] :traces 3 :steps 9
              :bounds {:depth 4} :uncovered [:tank/move]}
             (conformance/entry {:status :tested :traces 3 :steps 9
                                 :bounds {:depth 4} :uncovered [:tank/move]
                                 :extra :ignored}))))
    (let [bundle (bundle-of {} {:conformance {machine {:status :tested :seeds []
                                                       :traces 3 :steps 9}}})]
      (is (nil? (evidence/explain bundle)))
      (is (= seedless (get-in bundle [:conformance machine])))
      (is (empty? (:failures bundle [])))
      (testing "the Tested entry of a law is not loosened"
        (is (not-any? :tested (vals (:laws bundle))))))))

(deftest a-failed-conformance-run-keeps-its-replayable-failure
  (let [trace {:init {:n 0 :m 3} :seed 7 :steps [{:command :tank/move :input {:by 1}
                                                  :state-after {:n 1 :m 2}}]}
        result {:status :failed :seeds [7] :traces 4 :steps 12
                :failure {:reason :mismatch :step 0 :command :tank/move
                          :input {:by 1} :expected {:n 1 :m 2} :actual {:n 1 :m 3}
                          :trace trace :seed 7}}
        recorded (conformance/entry result)
        bundle (bundle-of {} {:conformance {machine result}})]
    (is (= :failed (:status recorded)))
    (is (= trace (get-in recorded [:failure :trace])))
    (is (= 7 (get-in recorded [:failure :seed])))
    (is (nil? (evidence/explain bundle)))
    (is (= [{:subject {:machine machine :transition :tank/move}
             :reason :conformance-mismatch}]
           (:failures bundle)))))

(deftest only-traces-and-steps-make-a-conformance-run-tested
  (doseq [[result reason]
          [[{:status :tested :seeds [] :traces 0 :steps 0} :no-traces]
           [{:status :tested :seeds [5]} :no-traces]
           [{:status :tested :seeds [5] :traces 3 :steps 0} :no-steps]
           [{:status :tested :seeds [5] :traces 3} :no-steps]
           [{:status :failed :seeds [] :traces 0 :steps 0
             :failure {:reason :no-traces}} :no-traces]
           [{:status :failed :traces 2 :steps 5
             :failure {:reason :bad-trace}} :bad-trace]
           [{:status :failed :traces 2 :steps 5
             :failure {:reason :nondeterministic-trace}} :nondeterministic-trace]
           [{:status :failed :traces 2 :steps 5 :failure {:reason :no-steps}} :no-steps]
           [{:status :unknown :traces 2 :steps 5} :error]
           [{} :no-traces]]]
    (let [recorded (conformance/entry result)]
      (is (= :failed (:status recorded)) (pr-str result))
      (is (= reason (get-in recorded [:failure :reason])) (pr-str result))))
  (testing "each reason has a stable failure pair"
    (doseq [reason [:no-traces :no-steps :bad-trace :nondeterministic-trace]]
      (is (= [{:subject {:machine machine} :reason reason}]
             (:failures (bundle-of {} {:conformance
                                       {machine {:status :failed :traces 1 :steps 1
                                                 :failure {:reason reason}}}})))))))

(deftest a-conformance-error-is-named-as-one
  (let [bundle (bundle-of {} {:conformance
                              {machine {:status :failed :seeds [] :traces 1 :steps 1
                                        :failure {:reason :error :command :tank/move
                                                  :error {:message "boom" :data {}}}}}})]
    (is (= [{:subject {:machine machine :transition :tank/move}
             :reason :conformance-error}]
           (:failures bundle)))))

(defn- proven-bundle
  "The tank bundle of one run: a fresh kernel double and a fresh store."
  []
  (let [store (atom {})
        kernel (assoc (#'base/kernel store #{})
                      :prover (fn [theorem _ _ _]
                                (when (base/low-theorems theorem)
                                  "omega failed")))
        art (proof/prove! (artifact) (proof/ansatz-backend kernel))]
    (evidence/bundle art {:module "tank"})))

(deftest the-same-failing-spec-gives-the-same-subject-reason-pairs
  (let [first-run (:failures (proven-bundle))
        second-run (:failures (proven-bundle))
        pairs (failure/pairs first-run)]
    (is (seq first-run) "the open invariant is a failure")
    (is (= pairs (failure/pairs second-run)))
    (is (contains? pairs [{:machine machine :law :tank/low} :not-inductive]))
    (testing "every reason is of the closed set"
      (is (every? failure/reasons (map :reason first-run))))
    (testing "no run id, path, timestamp or generated name is in a subject or reason"
      (let [text (pr-str (map (juxt :subject :reason) first-run))]
        (is (not (re-find #"/tmp/|hive-domain-evidence|proof-|sha256:|\d{13}" text)))))))

(deftest the-bundle-schema-and-spec-hash-are-unchanged-without-additions
  (let [art (artifact)
        plain (evidence/bundle art {:module "tank"})]
    (is (nil? (evidence/explain plain)))
    (is (not-any? #(contains? plain %) [:conformance :tools :version-gaps :failures]))
    (is (= (evidence/spec-hash (:domain art)) (:spec-hash plain)))))

(deftest an-unknown-version-says-why
  (let [bundle (evidence/bundle (artifact) {:module "tank"
                                            :versions {:hive-ansatz nil :ansatz "0.2.715"}})]
    (is (= [:hive-ansatz] (keys (:version-gaps bundle))))
    (is (string? (get-in bundle [:version-gaps :hive-ansatz :reason])))
    (is (nil? (evidence/explain bundle)))))

(deftest a-proven-status-without-a-certificate-is-reported-by-the-audit
  (let [backend (proof/ansatz-backend (#'base/kernel (atom {}) #{}))
        bundle (evidence/bundle (proof/prove! (artifact) backend) {:module "tank"})
        entry (get-in bundle [:machines machine :invariants :tank/conserved])
        stripped (update bundle :certificates dissoc (first (:obligations entry)))]
    (is (= :proven (:status entry)))
    (is (= [] (evidence/audit bundle)))
    (is (seq (evidence/audit stripped)))
    (is (every? #(= :proven (:claimed %)) (evidence/audit stripped)))))

(deftest verify-reports-a-failed-conformance-run-and-still-checks-the-hash
  (let [store (atom {})
        kernel (#'base/kernel store #{})
        backend (proof/ansatz-backend kernel)
        art (proof/prove! (artifact) backend)
        failed {:status :failed :seeds [] :traces 2 :steps 4
                :failure {:reason :mismatch :command :tank/move}}
        bundle (evidence/bundle art {:module "tank" :conformance {machine failed}})]
    (testing "a recorded conformance failure fails verification, with its pair"
      (let [result (evidence/verify art backend bundle)]
        (is (false? (:ok? result)))
        (is (= :conformance-failed (:reason result)))
        (is (= [{:subject {:machine machine :transition :tank/move}
                 :reason :conformance-mismatch}]
               (:failures result)))))
    (testing "a passing conformance run does not fail it"
      (let [ok (evidence/bundle art {:module "tank"
                                     :conformance {machine {:status :tested :seeds []
                                                            :traces 2 :steps 4}}})]
        (is (true? (:ok? (evidence/verify art backend ok))))))
    (testing "a spec hash mismatch still fails before any certificate is looked at"
      (let [calls (atom 0)
            result (evidence/verify art {:verify (fn [_] (swap! calls inc) true)}
                                    (assoc bundle :spec-hash (evidence/sha256 "other")))]
        (is (= :stale (:reason result)))
        (is (zero? @calls))))))

(defn- result-of
  "What `workspace/prove-module!` answers for `bundle`, without a module on disk."
  [bundle]
  {:module "tank"
   :audit (evidence/audit bundle)
   :failures (:failures bundle [])
   :verdict (evidence/run-verdict bundle)})

(defn- exit-of [& bundles]
  (#'workspace/prove-exit (mapv result-of bundles)))

(def ^:private clean-check
  {:model-check (check-stub {:status :ok :details {:distinct-states 16}})})

(deftest prove-exits-by-the-rule-verify-applies
  ;; Review finding (pf4-int-review A): prove exited 0 on a machine TLC refuted;
  ;; the exit was keyed on the audit alone.
  (testing "a clean run exits 0"
    (let [bundle (bundle-of clean-check {})]
      (is (= :verified (evidence/run-verdict bundle)))
      (is (= 0 (exit-of bundle)))))
  (testing "a TLC violation exits 1"
    (let [bundle (bundle-of {:model-check
                             (check-stub {:status :fail
                                          :details {:counterexample
                                                    (assoc counterexample :violation-type :deadlock)
                                                    :trace-info {}}})} {})]
      (is (= [] (evidence/audit bundle)))
      (is (= :failures (evidence/run-verdict bundle)))
      (is (= 1 (exit-of bundle)))
      (is (= 1 (exit-of (bundle-of clean-check {}) bundle)) "one failed module fails the run")))
  (testing "an audit finding exits 1, as before"
    (let [forged (assoc-in (bundle-of clean-check {})
                           [:machines machine :liveness :tank/eventually-drained :status]
                           :failed)]
      (is (seq (evidence/audit forged)))
      (is (= :unsupported (evidence/run-verdict forged)))
      (is (= 1 (exit-of forged)))))
  (testing "an absent checker exits 1: it established nothing it was asked to"
    (let [bundle (bundle-of {:model-check (tools/unavailable "recife is absent")} {})]
      (is (= :failures (evidence/run-verdict bundle)))
      (is (= 1 (exit-of bundle)))))
  (testing "an unjustified surviving mutant exits 1"
    (let [bundle (bundle-of (assoc clean-check
                                   :mutants (fn [_] [{:transition :tank/move :dropped [:> 1 0]}]))
                            {})]
      (is (= :failures (evidence/run-verdict bundle)))
      (is (= 1 (exit-of bundle)))))
  (testing "nothing established exits 1"
    (let [bundle (bundle-of {} {})]
      (is (= :nothing-established (evidence/run-verdict bundle)))
      (is (= 1 (exit-of bundle)))))
  (testing "open obligations alone keep the run verified"
    (let [bundle (proven-bundle)]
      (is (seq (:failures bundle)))
      (is (every? failure/reasons (map :reason (:failures bundle))))
      (is (every? #{:not-inductive :assumes-unproven :kernel-refused :not-lowerable
                    :kernel-error :solver-budget :timeout}
                  (map :reason (:failures bundle))))
      (is (= :verified (evidence/run-verdict bundle)))
      (is (= 0 (exit-of bundle))))))

(deftest caixa-survivors-are-equivalent-modulo-stuttering-and-no-failure
  (let [art (domain/compile-domain (caixa/spec "stutter"))
        report (get (prove/mutants art mutate/unjustified) :stutter/machine)
        bundle (evidence/bundle art (assoc (prove/gather art (assoc clean-check :mutants mutate/unjustified) {})
                                           :module "caixa"))]
    (is (= 8 (:mutants report)))
    (is (= [] (:unjustified report)))
    (is (= #{:stutter/close :stutter/reject-closed :stutter/replay-r1 :stutter/replay-r2}
           (set (map :transition (:equivalent report)))))
    (is (every? #{:stutter-only} (map :class (:equivalent report))))
    (is (nil? (evidence/explain bundle)) (pr-str (evidence/explain bundle)))
    (is (not-any? #{:mutant-survived} (map :reason (:failures bundle []))))
    (is (= 4 (count (get-in bundle [:mutants :stutter/machine :equivalent]))))))

(def ^:private stuck-n [:get [:var :state] :n])

(def ^:private stuck-spec
  "A valid machine that never moves: `{:n 0}` is its initial state, declared
   terminal, and `ping` is enabled only at `{:n 1}`, which nothing reaches.
   Dropping ping's guard adds only the self-loop 0 -> 0 and no law refutes it,
   so the mutant survives, and `mutate/classify` refuses to compare it with an
   original that explores no move between distinct states."
  {:domain/id :stuck/v1 :domain/version "1.0.0" :operations {}
   :types {:stuck/state {:schema [:map {:closed true} [:n [:int {:min 0 :max 1}]]]}
           :stuck/input {:schema [:enum :go]}}
   :laws {}
   :machines {:stuck/machine
              {:state :stuck/state :initial {:n 0} :commands {}
               :invariants [] :liveness []
               :terminal [:= stuck-n 0]
               :state-domain [{:n 0} {:n 1}]
               :transitions {:stuck/ping {:id :stuck/ping :state :stuck/state
                                          :input :stuck/input :input-domain [:go]
                                          :guard [:= stuck-n 1] :updates {}}}}}})

(def ^:private vacuous-refusal
  {:reason :hive-domain.mutate/vacuous-original :states 1 :moves 0})

(deftest a-vacuous-machines-bundle-names-the-refusal
  (is (:valid? (domain/check stuck-spec)))
  (let [art (domain/compile-domain stuck-spec)
        bundle (evidence/bundle art (assoc (prove/gather art {:mutants mutate/unjustified} {})
                                           :module "stuck"))
        report (get-in bundle [:mutants :stuck/machine])]
    (is (nil? (evidence/explain bundle)) (pr-str (evidence/explain bundle)))
    (testing "the report carries the refusal classify answered, by name"
      (is (= vacuous-refusal (:refusal report))))
    (testing "the survivor stays an unjustified :mutant-survived failure"
      (is (= [{:transition :stuck/ping :dropped [:= stuck-n 1]}] (:unjustified report)))
      (is (not (contains? report :equivalent)))
      (is (contains? (failure/pairs (:failures bundle))
                     [{:machine :stuck/machine :transition :stuck/ping
                       :dropped [:= stuck-n 1]}
                      :mutant-survived])))
    (testing "a refusal is never a pass"
      (is (= :failures (evidence/run-verdict bundle)))))
  (testing "a certificate view of the machine is refused the same way"
    (let [view (cert/machine-view stuck-spec :stuck/machine)
          report (get (prove/mutants {:machines {:stuck/machine view}} mutate/unjustified)
                      :stuck/machine)]
      (is (= vacuous-refusal (:refusal report)))
      (is (= [:stuck/ping] (mapv :transition (:unjustified report)))))))

(deftest a-resource-stopped-verification-is-unproven-with-a-reason-never-failed
  ;; A heap exhaustion, a solver budget or a
  ;; timeout is reported like a refusal today. The bundle records an error as
  ;; :unproven with a reason of the closed set (:kernel-error, :solver-budget,
  ;; :timeout), NEVER as a refutation and never as :failed, and the run is not
  ;; failed by it.
  (let [low-pairs (fn [bundle] (failure/pairs (:failures bundle)))
        low-entry (fn [bundle] (get-in bundle [:machines machine :invariants :tank/low]))
        bundle-of-kernel (fn [patch]
                           (let [store (atom {})]
                             (evidence/bundle
                              (proof/prove! (artifact)
                                            (proof/ansatz-backend
                                             (assoc (#'base/kernel store #{}) :prover
                                                    (or (:prover patch)
                                                        (fn [theorem _ _ _]
                                                          (when (base/low-theorems theorem)
                                                            "omega failed"))))))
                              {:module "tank"})))
        heap (bundle-of-kernel
              {:prover (fn [theorem _ _ _]
                         (when (base/low-theorems theorem)
                           "omega failed"))})
        budget (fn [store]
                 (let [kernel (assoc (#'base/kernel store #{})
                                     :prover (fn [theorem _ _ _]
                                               (when (base/low-theorems theorem)
                                                 "Tactic error: omega work budget exhausted (1000000)")))]
                   (evidence/bundle (proof/prove! (artifact) (proof/ansatz-backend kernel))
                                    {:module "tank"})))
        exhausted (let [store (atom {})
                        kernel (assoc (#'base/kernel store #{})
                                      :verify-artifact
                                      (fn [& _] (throw (OutOfMemoryError. "Java heap space"))))]
                    (evidence/bundle (proof/prove! (artifact) (proof/ansatz-backend kernel))
                                     {:module "tank"}))]
    (testing "a verifier that exhausts the heap records :kernel-error"
      (is (= :unproven (:status (low-entry exhausted))))
      (is (not= :failed (:status (low-entry exhausted)))
          "an error is never a failed entry")
      (is (contains? (low-pairs exhausted)
                     [{:machine machine :law :tank/low} :kernel-error]))
      (is (every? failure/reasons (map :reason (:failures exhausted)))))
    (testing "a prover that runs out of solver budget records :solver-budget"
      (let [bundle (budget (atom {}))]
        (is (= :unproven (:status (low-entry bundle))))
        (is (not= :failed (:status (low-entry bundle))))
        (is (contains? (low-pairs bundle)
                       [{:machine machine :law :tank/low :transition :tank/move
                         :input {:by 1}}
                        :solver-budget]))
        (is (every? failure/reasons (map :reason (:failures bundle))))))
    (testing "a genuine refusal is still a refusal, and never an error"
      (is (contains? (low-pairs heap)
                     [{:machine machine :law :tank/low :transition :tank/move
                       :input {:by 1}}
                      :kernel-refused]))
      (is (not-any? #{:kernel-error :solver-budget :timeout}
                    (map :reason (:failures heap)))))))

(deftest a-normal-machines-bundle-has-no-refusal-key
  (let [art (domain/compile-domain (caixa/spec "stutter"))
        bundles [(bundle-of (assoc clean-check :mutants mutate/unjustified) {})
                 (evidence/bundle art (assoc (prove/gather art {:mutants mutate/unjustified} {})
                                             :module "caixa"))]]
    (doseq [bundle bundles]
      (is (nil? (evidence/explain bundle)) (pr-str (evidence/explain bundle)))
      (is (seq (:mutants bundle)))
      (is (not-any? #(contains? % :refusal) (vals (:mutants bundle)))
          "a machine that moves is classified, not refused"))))
