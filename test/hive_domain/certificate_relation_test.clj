(ns hive-domain.certificate-relation-test
  "The certificate reads the declared step laws of a machine: a `:relation`
   law `:checked-on` one of its transitions must hold at every enabled step
   of that transition from a reachable state. A guard mutant that only adds a
   step the law refuses, such as a self-loop, dies by a `:relation` witness.

   Each new branch of the certificate has a test that kills its mutant:
   relations-enter-the-machine-hash (machine-view drops :relations),
   the-refusal-law-kills-the-self-loop-mutant (refutation ignores relations),
   a-forged-relation-witness-is-refused (witness-holds? accepts any
   :relation witness), a-certificate-passing-off-a-broken-step-law-is-refused
   (check skips the relation pass), a-machine-breaking-its-step-law-gets-no-certificate
   (generate ignores relations), a-law-checked-on-one-input-binds-only-that-input
   (the :input of :checked-on is ignored),
   a-law-reads-the-state-under-its-own-parameter-name (state-typed
   parameters left unbound), and
   an-old-certificate-file-still-checks (a machine with no step law changes
   its view or hash)."
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.certificate :as cert]
            [hive-domain.certificate-test]
            [hive-domain.core :as domain]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private phase [:get [:var :state] :phase])
(def ^:private rows [:get [:var :state] :rows])
(def ^:private version "test-1")

(def ^:private close-only-pending
  "The refusal of Close as a declared step law: Close is refused unless the
   charge is pending, so a landed charge is never closed again."
  {:kind :relation :params {:state :t/state}
   :checked-on {:transition :t/close}
   :assert [:= phase :pending]})

(def ^:private toy
  "The ChargeReverse shape: Insert writes the row, Close lands a pending
   charge with its row. Close's guard holds `phase = pending`; dropping it
   enables only the self-loop landed -> landed, which no invariant, dead end
   or goal sees."
  {:domain/id :t/v1
   :domain/version "1.0.0"
   :types {:t/state {:schema [:map {:closed true}
                              [:phase [:enum :pending :landed]]
                              [:rows [:int {:min 0 :max 1}]]]}
           :t/input {:schema [:enum :go]}}
   :operations {}
   :laws {:t/landed-has-its-row {:kind :invariant :params {:state :t/state}
                                 :assert [:implies [:= phase :landed] [:= rows 1]]}}
   :machines {:t/charge
              {:state :t/state
               :initial {:phase :pending :rows 0}
               :invariants [:t/landed-has-its-row]
               :terminal [:= phase :landed]
               :transitions
               {:t/insert {:id :t/insert :state :t/state :input :t/input :input-domain [:go]
                           :guard [:and [:= rows 0] [:= phase :pending]]
                           :updates {:rows [:+ rows 1]}}
                :t/close {:id :t/close :state :t/state :input :t/input :input-domain [:go]
                          :guard [:and [:= phase :pending] [:= rows 1]]
                          :updates {:phase :landed}}}}}})

(def ^:private with-law (assoc-in toy [:laws :t/close-only-pending] close-only-pending))

(def ^:private close-mutant [:t/close [:= phase :pending]])

(defn- verdicts
  [c]
  (into {} (map (fn [{:keys [transition dropped verdict witness]}]
                  [[transition dropped] (if witness [verdict (:kind witness)] [verdict])]))
        (:mutants c)))

(defn- generated [spec] (cert/generate (cert/machine-view spec :t/charge) {:version version}))

(deftest both-toys-are-valid-domains
  (is (:valid? (domain/check toy)))
  (is (:valid? (domain/check with-law))))

(deftest the-refusal-law-kills-the-self-loop-mutant
  (testing "without the law the mutant survives: it adds only landed -> landed"
    (is (= [:survived] (get (verdicts (generated toy)) close-mutant))))
  (testing "with the law declared it is killed by a :relation witness at the landed state"
    (let [c (generated with-law)
          entry (some #(when (= close-mutant [(:transition %) (:dropped %)]) %) (:mutants c))]
      (is (= [:killed :relation] (get (verdicts c) close-mutant)))
      (is (= {:kind :relation :law :t/close-only-pending
              :state {:phase :landed :rows 1} :step [:t/close :go]
              :trace [[:t/insert :go] [:t/close :go]]}
             (:witness entry)))
      (is (:ok? (cert/check (cert/machine-view with-law :t/charge) c
                            {:version version :expect {:killed 3 :survived 1}})))))
  (testing "the other mutants keep their verdicts"
    (is (= (dissoc (verdicts (generated toy)) close-mutant)
           (dissoc (verdicts (generated with-law)) close-mutant)))))

(deftest relations-enter-the-machine-hash
  (let [plain (cert/machine-view toy :t/charge)
        lawful (cert/machine-view with-law :t/charge)]
    (is (not (contains? plain :relations)))
    (is (= {:t/close-only-pending {:transition :t/close :expression [:= phase :pending]
                                   :state-params [:state]}}
           (:relations lawful)))
    (is (not= (cert/machine-hash plain) (cert/machine-hash lawful)))
    (testing "a changed law is a stale certificate"
      (let [changed (assoc-in with-law [:laws :t/close-only-pending :assert] [:= rows 1])]
        (is (= :stale (:reason (cert/check (cert/machine-view changed :t/charge)
                                           (generated with-law) {:version version}))))))
    (testing "a law checked on a transition of another machine is not this machine's"
      (is (= plain (cert/machine-view
                    (assoc-in toy [:laws :t/elsewhere]
                              (assoc close-only-pending :checked-on {:transition :t/other}))
                    :t/charge))))))

(deftest a-forged-relation-witness-is-refused
  (let [view (cert/machine-view with-law :t/charge)
        c (generated with-law)
        i (first (keep-indexed (fn [i m] (when (= close-mutant [(:transition m) (:dropped m)]) i))
                               (:mutants c)))
        failure #(get-in (cert/check view % {:version version}) [:failure :reason])]
    (is (:ok? (cert/check view c {:version version})))
    (testing "a step at which the law holds"
      (is (= :witness-does-not-replay
             (failure (update-in c [:mutants i :witness] assoc
                                 :trace [[:t/insert :go]] :state {:phase :pending :rows 1})))))
    (testing "a state that is not where the trace leads"
      (is (= :witness-does-not-replay
             (failure (assoc-in c [:mutants i :witness :state] {:phase :pending :rows 1})))))
    (testing "a law the view does not declare"
      (is (= :witness-does-not-replay
             (failure (assoc-in c [:mutants i :witness :law] :t/landed-has-its-row)))))
    (testing "a step that is not enabled"
      (is (= :witness-does-not-replay
             (failure (assoc-in c [:mutants i :witness :step] [:t/insert :go])))))
    (testing "a survivor relabelled killed with a relation witness"
      (let [j (first (keep-indexed (fn [j m] (when (= :survived (:verdict m)) j)) (:mutants c)))]
        (is (= :witness-does-not-replay
               (failure (update-in c [:mutants j] merge
                                   {:verdict :killed
                                    :witness {:kind :relation :law :t/close-only-pending
                                              :trace [] :state {:phase :pending :rows 0}
                                              :step [:t/close :go]}}))))))))

(deftest a-certificate-passing-off-a-broken-step-law-is-refused
  (let [broken (assoc-in with-law [:machines :t/charge :transitions :t/close :guard] [:= rows 1])
        view (cert/machine-view broken :t/charge)
        forged (-> (cert/generate (dissoc view :relations) {:version version :mutants? false})
                   (assoc :machine-hash (cert/machine-hash view)))]
    (is (= {:property :relations :reason :violated :index 2
            :law :t/close-only-pending :move [:t/close :go]}
           (:failure (cert/check view forged {:version version}))))))

(deftest a-machine-breaking-its-step-law-gets-no-certificate
  (let [broken (assoc-in with-law [:machines :t/charge :transitions :t/close :guard] [:= rows 1])
        error (try (generated broken) (catch clojure.lang.ExceptionInfo e (ex-data e)))]
    (is (= ::cert/refuted (:error error)))
    (is (= {:kind :relation :law :t/close-only-pending :state {:phase :landed :rows 1}
            :step [:t/close :go] :trace [[:t/insert :go] [:t/close :go]]}
           (:witness error)))))

(deftest a-law-checked-on-one-input-binds-only-that-input
  (let [two-inputs (-> with-law
                       (assoc-in [:types :t/input :schema] [:enum :go :retry])
                       (assoc-in [:machines :t/charge :transitions :t/close :input-domain]
                                 [:go :retry])
                       (assoc-in [:machines :t/charge :transitions :t/close :guard] [:= rows 1]))
        on-retry (assoc-in two-inputs [:laws :t/close-only-pending :checked-on :input] :retry)
        failure (try (generated on-retry) (catch clojure.lang.ExceptionInfo e (ex-data e)))]
    (is (= {:transition :t/close :input :retry :expression [:= phase :pending]
            :state-params [:state]}
           (get-in (cert/machine-view on-retry :t/charge) [:relations :t/close-only-pending])))
    (testing "the step on :go is not the law's; the one on :retry is refused"
      (is (= [:t/close :retry] (get-in failure [:witness :step]))))))

(deftest a-law-reads-the-state-under-its-own-parameter-name
  (let [named (assoc-in toy [:laws :t/close-only-pending]
                        (assoc close-only-pending
                               :params {:charge :t/state}
                               :assert [:= [:get [:var :charge] :phase] :pending]))]
    (is (:valid? (domain/check named)))
    (is (= [:killed :relation] (get (verdicts (generated named)) close-mutant)))))

(def ^:private pre-relations-file
  "A certificate of the counter machine (which declares no step law) written
   by the certificate code before it read relation laws."
  "test/fixtures/certificates/counter-pre-relations.cert.edn")

(deftest an-old-certificate-file-still-checks
  (let [spec @(resolve 'hive-domain.certificate-test/counter-spec)
        view (cert/machine-view spec :c/counter)]
    (is (.isFile (io/file pre-relations-file)))
    (is (= "sha256:dde62ddacddbd1bc08c7a321ff54b61b111f674239684a65fc3e5e5c5a3f7a99"
           (cert/machine-hash view))
        "the view of a machine with no step law is the one hashed before")
    (let [result (cert/check-file view pre-relations-file
                                  {:version version :expect {:killed 2 :survived 3}})]
      (is (:ok? result) (pr-str result))
      (is (not (contains? (:properties result) :relations))))
    (is (= [] (cert/differences (cert/read-certificate pre-relations-file)
                                (cert/generate view {:version version
                                                     :source (:source (cert/read-certificate
                                                                       pre-relations-file))}))))))
