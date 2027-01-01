(ns hive-domain.evidence-test
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [clojure.test.check.generators :as gen]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.mutate :as mutate]
            [hive-domain.proof :as proof]
            [hive-domain.lower.inductive :as inductive]
            [hive-domain.lower.ansatz :as ansatz]
            [hive-test.trifecta :refer [deftrifecta]]
            [malli.core :as m])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def spec
  "Two integers trade one unit per move. `:conserved` is inductive; `:low` is
   not; `:eventually-drained` is liveness."
  (let [n [:get [:var :state] :n]
        m [:get [:var :state] :m]
        by [:get [:var :input] :by]]
    {:domain/id :tank/v1
     :domain/version "0.1.0"
     :types {:tank/state [:map {:closed true}
                          [:n [:int {:min 0 :max 3}]]
                          [:m [:int {:min 0 :max 3}]]]
             :tank/input [:map {:closed true} [:by [:int {:min 1 :max 1}]]]}
     :operations {}
     :laws {:tank/conserved {:kind :invariant
                             :params {:state :tank/state}
                             :assert [:= [:+ n m] 3]
                             :targets #{:ansatz}}
            :tank/low {:kind :invariant
                       :params {:state :tank/state}
                       :assert [:<= n 2]
                       :targets #{:ansatz}}
            :tank/eventually-drained {:kind :liveness
                                      :params {:state :tank/state}
                                      :assert [:= m 0]
                                      :targets #{:recife}}}
     :machines {:tank/machine
                {:state :tank/state
                 :initial {:n 0 :m 3}
                 :commands {}
                 :invariants [:tank/conserved :tank/low]
                 :liveness [:tank/eventually-drained]
                 :terminal [:= m 0]
                 :transitions
                 {:tank/move {:id :tank/move
                              :state :tank/state
                              :input :tank/input
                              :input-domain [{:by 1}]
                              :guard [:> m 0]
                              :updates {:n [:+ n by] :m [:- m by]}}}}}}))

(def compiled (delay (domain/compile-domain spec)))

(defn- kernel
  "A kernel double. It accepts every proof except those of `refuse` (a set of
   theorem names), stores artifacts by theorem, and re-verifies from the store."
  [store refuse]
  {:prover (fn [theorem _ _ _] (when (refuse theorem) "omega failed"))
   :persist (fn [{:keys [theorem]}]
              (let [address (evidence/sha256 (str theorem))]
                (swap! store assoc address theorem)
                address))
   :verify-artifact (fn [address theorem _params _prop] (= theorem (get @store address)))})

(defn- backend
  [store refuse]
  (proof/ansatz-backend (kernel store refuse)))

(def low-theorems
  #{(ansatz/theorem-symbol :tank/low)
    (ansatz/theorem-symbol (inductive/obligation-id :tank/machine :tank/low ["step" :tank/move 1]))})

(defn- artifact
  "The tank artifact proven by `backend*`, whose store is `store`."
  [store]
  (proof/prove! @compiled (proof/ansatz-backend
                           (assoc (kernel store #{})
                                  :prover (fn [theorem _ _ _]
                                            (when (low-theorems theorem)
                                              "omega failed"))))))

(defn- temp-dir []
  (str (Files/createTempDirectory "hive-domain-evidence"
                                  (make-array FileAttribute 0))))

(defn- built
  ([] (built {}))
  ([data]
   (let [store (atom {})
         art (artifact store)]
     {:store store
      :artifact art
      :bundle (evidence/bundle art (merge {:module "tank"} data))})))

(deftrifecta canonical-form-ignores-map-and-set-order
  evidence/canonical-form
  {:gen (gen/return {:b #{3 1 2} :a {:y 1 :x 2}})
   :pred #(= % (evidence/canonical-form {:a {:x 2 :y 1} :b #{1 2 3}}))
   :num-tests 1})

(deftrifecta spec-hash-is-a-sha256-address
  evidence/spec-hash
  {:gen (gen/return spec)
   :pred #(re-matches #"sha256:[0-9a-f]{64}" %)
   :num-tests 1})

(deftest the-spec-hash-is-pinned-and-sensitive
  (testing "it is a fixed function of the spec text, not of the JVM"
    (is (= (evidence/sha256 "abc")
           "sha256:ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")))
  (is (= (evidence/spec-hash spec) (evidence/spec-hash spec)))
  (testing "a normalized and a bare spec hash alike"
    (is (= (evidence/spec-hash spec)
           (evidence/spec-hash (domain/normalize spec)))))
  (testing "any change of the spec changes the hash"
    (is (not= (evidence/spec-hash spec)
              (evidence/spec-hash (assoc-in spec [:laws :tank/low :assert]
                                            [:<= [:get [:var :state] :n] 3]))))))

(deftest every-status-is-backed-by-bundle-data
  (let [{:keys [bundle]} (built)
        machine (get-in bundle [:machines :tank/machine])]
    (is (nil? (evidence/explain bundle)) (pr-str (evidence/explain bundle)))
    (is (= [] (evidence/audit bundle)))
    (testing "an inductive invariant is proven from its certificates, without the
              sibling that is not"
      (let [entry (get-in machine [:invariants :tank/conserved])]
        (is (= :proven (:status entry)))
        (is (= #{:tank/conserved}
               (into #{} (mapcat #(get-in bundle [:certificates % :assumes]))
                     (:obligations entry))))
        (is (= 2 (count (:obligations entry))))
        (is (every? #(contains? (:certificates bundle) %) (:obligations entry)))))
    (testing "the invariant a step breaks is not proven"
      (is (= :unproven (get-in machine [:invariants :tank/low :status])))
      (is (= :open (get-in bundle [:inductive :tank/machine :tank/low :status]))))
    (testing "a liveness law is never proven"
      (is (= :unproven (get-in machine [:liveness :tank/eventually-drained :status])))
      (is (= :unproven (get-in bundle [:laws :tank/eventually-drained :status]))))
    (testing "a law has a certificate only when it proved"
      (is (= :proven (get-in bundle [:laws :tank/conserved :status])))
      (is (contains? (get-in bundle [:laws :tank/conserved]) :certificate)))))

(deftest model-checked-and-tested-need-their-data
  (let [{:keys [bundle]} (built
                          {:model-checks
                           {:tank/machine {:verdict :ok
                                           :distinct-states 4
                                           :laws [:tank/low
                                                  :tank/eventually-drained]}}
                           :tests {:tank/low {:seeds [1 2 3] :trials 100}}
                           :mutants {:tank/machine {:mutants 1 :unjustified []
                                                    :domain-exits []}}
                           :seeds [1 2 3]
                           :versions {:tlc "2.19"}})
        low (get-in bundle [:machines :tank/machine :invariants :tank/low])
        live (get-in bundle [:machines :tank/machine :liveness
                             :tank/eventually-drained])]
    (is (nil? (evidence/explain bundle)))
    (testing "the strongest evidence wins and the weaker stays recorded"
      (is (= :model-checked (:status low)))
      (is (= {:machine :tank/machine :distinct-states 4} (:model-checked low)))
      (is (= {:seeds [1 2 3] :trials 100} (:tested low))))
    (testing "a TLC verdict can carry a liveness law, a certificate cannot"
      (is (= :model-checked (:status live))))
    (is (= [] (evidence/audit bundle)))
    (testing "a violated run supports nothing"
      (let [{:keys [bundle]} (built {:model-checks
                                     {:tank/machine {:verdict :violated
                                                     :distinct-states 4
                                                     :laws [:tank/low]}}})]
        (is (= :unproven (get-in bundle [:laws :tank/low :status])))))
    (testing "tested alone is :tested"
      (let [{:keys [bundle]} (built {:tests {:tank/low {:seeds [7] :trials 5}}})]
        (is (= :tested (get-in bundle [:laws :tank/low :status])))))))

(deftest a-hand-waved-status-is-caught-by-the-audit
  (let [{:keys [bundle]} (built)]
    (testing "a promoted law with no certificate"
      (let [forged (assoc-in bundle [:laws :tank/low :status] :proven)]
        (is (= [{:path [:laws :tank/low] :claimed :proven :supported :unproven}]
               (evidence/audit forged)))))
    (testing "a liveness law cannot be proven even with a certificate in hand"
      (let [certificate (first (keys (:certificates bundle)))
            forged (-> bundle
                       (assoc-in [:laws :tank/eventually-drained :certificate]
                                 certificate)
                       (assoc-in [:laws :tank/eventually-drained :status] :proven))]
        (is (= :unproven (:supported (first (evidence/audit forged)))))))
    (testing "a model-checked claim whose verdict is not in the bundle"
      (let [forged (assoc-in bundle [:laws :tank/low]
                             {:kind :invariant :status :model-checked
                              :model-checked {:machine :tank/machine
                                              :distinct-states 9}})]
        (is (= 1 (count (evidence/audit forged))))))))

(deftest a-stamp-crossed-to-another-machine-does-not-conform
  ;; The schema accepted a stamp naming another
  ;; machine; a crossed :refuted machine passed both valid? and audit.
  (let [art (domain/compile-domain
             (assoc-in spec [:machines :tank/machine2]
                       (get-in spec [:machines :tank/machine])))
        run (fn [states] {:verdict :ok :distinct-states states
                          :laws [:tank/conserved :tank/low]})
        bundle-of (fn [checks] (evidence/bundle art {:module "tank" :model-checks checks}))
        low [:invariants :tank/low]
        one (bundle-of {:tank/machine (run 4)})
        two (bundle-of {:tank/machine (run 4) :tank/machine2 (run 9)})
        violated (bundle-of {:tank/machine (run 4)
                             :tank/machine2 {:verdict :violated :laws [:tank/low]
                                             :violated [:tank/low]}})
        crossed {"one run, machine2 stamped with machine's run"
                 (assoc-in one (into [:machines :tank/machine2] low)
                           {:kind :invariant :status :model-checked
                            :model-checked {:machine :tank/machine :distinct-states 4}})
                 "two runs, machine2 stamped with machine's run"
                 (assoc-in two (into [:machines :tank/machine2] (conj low :model-checked))
                           {:machine :tank/machine :distinct-states 4})
                 "a refutation filed under the machine it was not found on"
                 (assoc-in violated (into [:machines :tank/machine2] (conj low :refuted :machine))
                           :tank/machine)}]
    (testing "the bundles the producer writes conform"
      (doseq [b [one two violated]]
        (is (true? (evidence/valid? b)) (pr-str (evidence/explain b))))
      (is (= :failed (get-in violated (into [:machines :tank/machine2] (conj low :status))))))
    (doseq [[label b] crossed]
      (testing label
        (is (false? (evidence/valid? b)))
        (is (= [{:path [:machines]
                 :message "a :model-checked or :refuted stamp names another machine"}]
               (evidence/explain b)))
        (is (= :stale (evidence/status (:domain art) b)))
        (is (thrown? clojure.lang.ExceptionInfo
                     (evidence/write! (io/file (temp-dir) "crossed.edn") b)))))))

(deftest bundle-refuses-a-result-that-does-not-conform
  (let [{:keys [artifact]} (built)]
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"does not conform"
                          (evidence/bundle artifact {:module "tank"
                                                     :tools {:recife {:status :maybe}}})))))

(deftest a-changed-spec-makes-the-bundle-stale
  (let [{:keys [bundle]} (built)
        changed (assoc-in spec [:laws :tank/low :assert]
                          [:<= [:get [:var :state] :n] 3])]
    (is (= :current (evidence/status spec bundle)))
    (is (= :stale (evidence/status changed bundle)))
    (is (= :missing (evidence/status spec nil)))
    (testing "a bundle of another format version is stale"
      (is (= :stale (evidence/status spec (assoc bundle :bundle/version 0)))))
    (testing "a bundle that does not conform is stale"
      (is (= :stale (evidence/status spec (dissoc bundle :laws)))))))

(deftest a-bundle-round-trips-through-its-file
  (let [{:keys [bundle]} (built {:seeds [4 2] :versions {:ansatz "0.2.715"}})
        file (io/file (temp-dir) "out" "tank.evidence.edn")]
    (is (= (.getCanonicalPath file) (evidence/write! file bundle)))
    (is (= bundle (evidence/read file)))
    (testing "writing is deterministic"
      (let [first-text (slurp file)]
        (evidence/write! file (evidence/read file))
        (is (= first-text (slurp file)))))
    (testing "no file reads as nil"
      (is (nil? (evidence/read (io/file (temp-dir) "absent.edn")))))
    (testing "a nonconforming bundle is not written"
      (is (thrown? clojure.lang.ExceptionInfo
                   (evidence/write! (io/file (temp-dir) "bad.edn")
                                    (dissoc bundle :spec-hash)))))
    (testing "a file that is not a bundle is refused"
      (let [bad (io/file (temp-dir) "bad.edn")]
        (spit bad "{:not :a-bundle}")
        (is (thrown? clojure.lang.ExceptionInfo (evidence/read bad)))))))

(deftest verify-rechecks-certificates-and-never-searches
  (let [{:keys [store artifact bundle]} (built)
        searched (atom 0)
        checking {:prove (fn [_] (swap! searched inc) {:status :error})
                  :verify (:verify (backend store #{}))}]
    (testing "a current bundle verifies through the kernel"
      (let [result (evidence/verify artifact checking bundle)]
        (is (true? (:ok? result)) (pr-str result))
        (is (= :verified (:reason result)))
        (is (= (set (keys (:certificates bundle)))
               (set (keys (filter (comp #{:valid} val) (:certificates result))))))
        (is (zero? @searched))))
    (testing "a tampered certificate fails"
      ;; one a :proven stamp rests on makes the stamp unsupported; one that no
      ;; stamp rests on fails on replay
      (doseq [[invariant status reason] [[:tank/conserved :proven :unsupported]
                                         [:tank/low :unproven :certificate-failed]]
              :let [entry (get-in bundle [:machines :tank/machine :invariants invariant])
                    id (first (filter (:certificates bundle) (:obligations entry)))
                    tampered (assoc-in bundle [:certificates id :prop] '(= Int 1 1))
                    result (evidence/verify artifact checking tampered)]]
        (is (= status (:status entry)))
        (is (false? (:ok? result)))
        (is (= reason (:reason result)))
        (is (= #{id} (set (keys (:failed result)))))
        (is (zero? @searched))))
    (testing "a certificate the kernel no longer holds fails"
      (let [result (evidence/verify artifact (backend (atom {}) #{}) bundle)]
        (is (false? (:ok? result)))
        (is (= :certificate-failed (:reason result)))))
    (testing "a spec hash mismatch fails before any certificate is looked at"
      (let [kernel-calls (atom 0)
            counting {:verify (fn [_] (swap! kernel-calls inc) true)}
            result (evidence/verify artifact counting
                                    (assoc bundle :spec-hash
                                           (evidence/sha256 "another spec")))]
        (is (false? (:ok? result)))
        (is (= :stale (:reason result)))
        (is (zero? @kernel-calls))))
    (testing "a missing bundle fails"
      (is (= :missing (:reason (evidence/verify artifact checking nil)))))
    (testing "a status the data does not support fails"
      (let [result (evidence/verify artifact checking
                                    (assoc-in bundle [:laws :tank/low :status]
                                              :proven))]
        (is (false? (:ok? result)))
        (is (= :unsupported (:reason result)))))))

(deftest the-report-is-filled-from-the-bundle
  (let [{:keys [artifact bundle]} (built)
        blank (-> artifact
                  (assoc-in [:report :assurance :proven] [])
                  (update-in [:report :assurance] dissoc :inductive))
        filled (evidence/fill-report blank bundle)]
    (is (= [:tank/conserved] (get-in filled [:report :assurance :proven])))
    (is (= (:inductive bundle) (get-in filled [:report :assurance :inductive])))
    (is (= :open (get-in filled [:report :assurance :inductive
                                 :tank/machine :tank/low :status])))
    (testing "a law without a certificate is not listed as proven"
      (let [forged (assoc-in bundle [:laws :tank/low :status] :proven)]
        (is (= [:tank/conserved]
               (get-in (evidence/fill-report blank forged)
                       [:report :assurance :proven])))
        (is (seq (evidence/audit forged)))))))

(deftest the-mutant-report-counts-and-names-unjustified-guards
  (let [machine (get-in @compiled [:domain :machines :tank/machine])
        compiled-machine (assoc machine :transitions (:transitions machine))
        unjustified [{:transition :tank/move :dropped [:> 1 0] :machine {}}]
        report (evidence/mutant-report compiled-machine unjustified)]
    (is (= (count (mutate/guard-mutants compiled-machine)) (:mutants report)))
    (is (= [{:transition :tank/move :dropped [:> 1 0]}] (:unjustified report)))))

(def ^:private vacuous-refusal
  {:reason :hive-domain.mutate/vacuous-original :states 1 :moves 0})

(deftest the-mutant-report-carries-a-refusal-only-when-one-was-answered
  (let [machine (get-in @compiled [:domain :machines :tank/machine])
        unjustified [{:transition :tank/move :dropped [:> 1 0] :machine {}}]]
    (testing "a refusal is passed through, by name, beside the survivors"
      (let [report (evidence/mutant-report machine unjustified [] []
                                           {:refusal vacuous-refusal})]
        (is (= vacuous-refusal (:refusal report)))
        (is (= [{:transition :tank/move :dropped [:> 1 0]}] (:unjustified report)))
        (is (m/validate evidence/MutantReport report))))
    (testing "no refusal, no key"
      (is (not (contains? (evidence/mutant-report machine unjustified [] [] nil) :refusal)))
      (is (not (contains? (evidence/mutant-report machine unjustified) :refusal))))))

(deftest a-mutant-report-refusal-round-trips-through-the-schema-and-the-file
  (let [{:keys [bundle]} (built)
        report {:mutants 1
                :unjustified [{:transition :tank/move :dropped [:> 1 0]}]
                :domain-exits []}
        with-refusal (assoc-in bundle [:mutants :tank/machine]
                               (assoc report :refusal vacuous-refusal))
        without (assoc-in bundle [:mutants :tank/machine] report)
        dir (Files/createTempDirectory "mutant-refusal" (make-array FileAttribute 0))]
    (testing "both shapes conform: the key is optional"
      (is (nil? (evidence/explain with-refusal)) (pr-str (evidence/explain with-refusal)))
      (is (nil? (evidence/explain without)) (pr-str (evidence/explain without))))
    (testing "written and read back, each is what was written"
      (doseq [[name b] [["with" with-refusal] ["without" without]]]
        (let [file (io/file (str dir) (str name ".evidence.edn"))]
          (evidence/write! file b)
          (is (= b (evidence/read file))))))
    (testing "the refusal names its reason; an unnamed one does not conform"
      (is (some? (evidence/explain
                  (assoc-in with-refusal [:mutants :tank/machine :refusal] {})))))
    (testing "the report stays closed"
      (is (some? (evidence/explain
                  (assoc-in without [:mutants :tank/machine :refused?] true)))))))
