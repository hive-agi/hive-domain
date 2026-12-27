(ns hive-domain.certificate-test
  "The finite-machine certificate: generated once, checked without search, and
   every tampering refused."
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.certificate :as cert]
            [hive-domain.core :as domain]
            [hive-domain.deadlock :as deadlock]
            [hive-domain.examples.todo :as todo]
            [hive-domain.mutate :as mutate])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private n [:get [:var :state] :c/n])
(def ^:private done [:get [:var :state] :c/done])

(def ^:private counter-spec
  "Count to 3, finish, reset. Invariant: done only at 3. Goal: done."
  {:domain/id :c/v1
   :domain/version "1.0.0"
   :types {:c/state {:schema [:map {:closed true}
                              [:c/n [:int {:min 0 :max 3}]] [:c/done :boolean]]}
           :c/input {:schema [:enum :go]}}
   :operations {}
   :laws {:c/done-at-three {:kind :invariant :assert [:implies done [:= n 3]]}
          :c/eventually-done {:kind :liveness :assert done}}
   :machines {:c/counter
              {:state :c/state :initial {:c/n 0 :c/done false}
               :invariants [:c/done-at-three] :liveness [:c/eventually-done]
               :transitions
               {:c/inc {:id :c/inc :state :c/state :input :c/input :input-domain [:go]
                        :guard [:and [:not done] [:< n 3]]
                        :updates {:c/n [:+ n 1]}}
                :c/finish {:id :c/finish :state :c/state :input :c/input :input-domain [:go]
                           :guard [:and [:not done] [:= n 3]]
                           :updates {:c/done true}}
                :c/reset {:id :c/reset :state :c/state :input :c/input :input-domain [:go]
                          :guard done
                          :updates {:c/n 0 :c/done false}}}}}})

(def ^:private version "test-1")
(def ^:private view (cert/machine-view counter-spec :c/counter))
(def ^:private certificate (delay (cert/generate view {:version version})))

(defn- checked [c] (cert/check view c {:version version}))
(defn- failure [c] (get-in (checked c) [:failure :reason]))

(deftest the-spec-is-a-valid-domain
  (is (:valid? (domain/check counter-spec))))

(deftest a-generated-certificate-checks
  (let [c @certificate
        result (checked c)]
    (is (:ok? result) (pr-str result))
    (is (= 5 (:states result)) "0..3 counting, then done at 3")
    (is (= {:c/n 0 :c/done false} (first (:states c))))
    (is (= 5 (count (:mutants c))) "five top-level guard conjuncts")
    (testing "per property, checkable or attestation"
      (is (= :attestation (get-in result [:properties :survived-mutants])))
      (is (every? #{:checkable} (vals (dissoc (:properties result) :survived-mutants)))))
    (testing "killed mutants carry witnesses; survivors are attested by hash"
      (is (= 2 (:killed result)))
      (is (= #{[:c/inc [:not done]] [:c/finish [:not done]] [:c/reset done]}
             (set (map (juxt :transition :dropped) (:attested result)))))
      (is (= {[:c/inc [:< n 3]] :domain-exit [:c/finish [:= n 3]] :invariant}
             (into {} (keep (fn [{:keys [transition dropped witness]}]
                              (when witness [[transition dropped] (:kind witness)])))
                   (:mutants c)))))))

(defn- explored
  "The states `hive-domain.deadlock/reachable` finds for view `v`, each
   transition stepping over the view's state domain."
  [v]
  (set (:states (deadlock/reachable
                 (update v :transitions update-vals
                         #(merge {:state-domain (:state-domain v)} %))))))

(deftest the-reachable-set-agrees-with-the-explorer
  (testing "counter"
    (is (= (explored view) (set (:states @certificate)))))
  (testing "todo example, 28 states, terminal declared"
    (let [v (cert/machine-view (todo/spec) :todo/list)
          c (cert/generate v {:version version :mutants? false})]
      (is (= 28 (count (:states c))))
      (is (= (explored v) (set (:states c))))
      (is (:ok? (cert/check v c {:version version}))))))

(deftest every-tampering-is-refused
  (let [c @certificate]
    (testing "one state removed from S"
      (let [t (-> c (update :states pop) (update :parents pop)
                  (update :ranks update-vals pop))]
        (is (= :not-closed (failure t)))))
    (testing "one extra state added to S"
      (let [extra {:c/n 1 :c/done true}
            t (-> c (update :states conj extra) (update :parents conj [0 :c/inc :go])
                  (update :ranks update-vals #(conj % 1)))]
        (is (= :bad-parent (failure t)))))
    (testing "an extra state with no parent at all"
      (let [t (-> c (update :states conj {:c/n 1 :c/done true}) (update :parents conj nil)
                  (update :ranks update-vals #(conj % 1)))]
        (is (= :bad-parent (failure t)))))
    (testing "one rank changed"
      (let [t (assoc-in c [:ranks :c/eventually-done 1] 1)]
        (is (= :no-lower-successor (failure t))))
      (let [t (assoc-in c [:ranks :c/eventually-done 0] 0)]
        (is (= :rank-zero-off-goal (failure t)))))
    (testing "one parent pointer changed"
      (let [t (assoc-in c [:parents 2] [0 :c/inc :go])]
        (is (= :bad-parent (failure t))))
      (let [t (assoc-in c [:parents 2] [3 :c/inc :go])]
        (is (= :bad-parent (failure t)) "a parent must precede its child")))
    (testing "a forged mutant trace"
      (let [i (first (keep-indexed (fn [i m] (when (= :invariant (get-in m [:witness :kind])) i))
                                   (:mutants c)))
            t (assoc-in c [:mutants i :witness :trace] [])]
        (is (= :witness-does-not-replay (failure t))))
      (testing "a survivor relabelled killed with an invented witness"
        (let [i (first (keep-indexed (fn [i m] (when (= :survived (:verdict m)) i)) (:mutants c)))
              t (update-in c [:mutants i] merge {:verdict :killed
                                                 :witness {:kind :dead-end :trace [[:c/inc :go]]}})]
          (is (= :witness-does-not-replay (failure t)))))
      (testing "a mutant dropped from the list"
        (is (= :mutant-set-mismatch (failure (update c :mutants pop))))))
    (testing "a stale hash"
      (let [changed (assoc-in counter-spec [:machines :c/counter :transitions :c/inc :guard]
                              [:and [:not done] [:< n 2]])
            result (cert/check (cert/machine-view changed :c/counter) c {:version version})]
        (is (= :stale (:reason result)))
        (is (string? (:regenerate result))))
      (is (= :stale (:reason (cert/check view c {:version "another"}))))
      (is (= :stale (:reason (checked (assoc c :machine-hash "sha256:00"))))))
    (testing "a missing certificate is never a pass"
      (is (= :missing (:reason (checked nil)))))))

(defn- variant
  "The counter's view after `f` is applied to its spec."
  [f]
  (cert/machine-view (f counter-spec) :c/counter))

(defn- passed-off
  "A certificate claiming view `v`: generated for `lax`, a weakening of `v`
   that refutes nothing, then bound to `v`'s hash. What a publisher would
   write to pass off a machine the model check refutes."
  [v lax]
  (-> (cert/generate lax {:version version :mutants? false})
      (assoc :machine-hash (cert/machine-hash v))))

(defn- mutant-index
  [c verdict transition]
  (first (keep-indexed (fn [i m] (when (and (= verdict (:verdict m)) (= transition (:transition m))) i))
                       (:mutants c))))

(deftest each-soundness-guard-refuses-its-forgery
  (let [c @certificate]
    (testing "a parent may not be its own state (p < i): an unreachable state on a self-loop"
      (let [v (variant #(-> %
                            (assoc-in [:machines :c/counter :transitions :c/noop]
                                      {:id :c/noop :state :c/state :input :c/input
                                       :input-domain [:go] :guard true :updates {}})
                            (assoc-in [:machines :c/counter :invariants] [])))
            unreachable {:c/n 0 :c/done true}
            t (-> (cert/generate v {:version version :mutants? false})
                  (update :states conj unreachable)
                  (update :parents conj [5 :c/noop :go])
                  (update :ranks update-vals #(conj % 0)))]
        (is (not (contains? (explored v) unreachable)))
        (is (= {:property :exact-reachability :reason :bad-parent :index 5 :parent [5 :c/noop :go]}
               (:failure (cert/check v t {:version version}))))))
    (testing "a rank needs a successor of strictly lower rank: an equal-rank cycle"
      (is (= :no-lower-successor (failure (assoc-in c [:ranks :c/eventually-done] [1 1 1 1 0])))))
    (testing "a state listed twice"
      (is (= :duplicate-state
             (failure (-> c (update :states conj (peek (:states c)))
                          (update :parents conj [3 :c/finish :go])
                          (update :ranks update-vals #(conj % 0)))))))
    (testing "S starts at the initial state: a terminal state alone is not the reachable set"
      (let [v (variant #(-> %
                            (update-in [:machines :c/counter :transitions] dissoc :c/reset)
                            (assoc-in [:machines :c/counter :terminal] done)))
            t {:certificate/format cert/format-version :hive-domain/version version
               :machine :c/counter :machine-hash (cert/machine-hash v)
               :states [{:c/n 3 :c/done true}] :parents [nil] :ranks {:c/eventually-done [0]}}]
        (is (= {:property :membership :reason :initial-not-first}
               (:failure (cert/check v t {:version version}))))))
    (testing "an invariant broken in S"
      (let [v (variant #(assoc-in % [:machines :c/counter :transitions :c/finish :guard] [:not done]))]
        (is (= {:property :invariants :reason :violated :index 1 :invariant :c/done-at-three}
               (:failure (cert/check v (passed-off v (assoc v :invariants {})) {:version version}))))))
    (testing "an undeclared dead end in S"
      (let [v (variant #(update-in % [:machines :c/counter :transitions] dissoc :c/reset))]
        (is (= {:property :no-undeclared-dead-end :reason :dead-end :index 4}
               (:failure (cert/check v (passed-off v (assoc v :terminal true)) {:version version}))))))
    (testing "every goal ranked: an unreachable goal left out of :ranks"
      (let [v (variant #(assoc-in % [:laws :c/eventually-done :assert] [:= n 5]))]
        (is (= :goal-set-mismatch
               (get-in (cert/check v (passed-off v (assoc v :goals {})) {:version version})
                       [:failure :reason])))))
    (testing "a witness replay stops at a move that leaves the domain: a fault state is stuck"
      (let [v (assoc-in view [:transitions :c/bad]
                        {:guard [:= n 7] :input-domain [:go]
                         :updates (sorted-map :c/n [:var :undeclared])})
            g (cert/generate v {:version version})
            i (mutant-index g :killed :c/bad)
            t (assoc-in g [:mutants i :witness] {:kind :dead-end :trace [[:c/bad :go]]})]
        (is (= :domain-exit (get-in g [:mutants i :witness :kind])))
        (is (= :witness-does-not-replay (get-in (cert/check v t {:version version}) [:failure :reason])))))
    (testing "a trap must keep the goal false: a survivor relabelled killed with all of S as its trap"
      (let [i (mutant-index c :survived :c/inc)
            t (update-in c [:mutants i] merge
                         {:verdict :killed
                          :witness {:kind :goal-unreachable :goal :c/eventually-done
                                    :trace [] :trap (:states c)}})]
        (is (= :witness-does-not-replay (failure t)))))
    (testing "a :domain-exit witness must leave the domain"
      (let [i (mutant-index c :survived :c/inc)
            t (update-in c [:mutants i] merge
                         {:verdict :killed :witness {:kind :domain-exit :trace [] :exit [:c/inc :go]}})]
        (is (= :witness-does-not-replay (failure t)))))
    (testing "a survivor is bound to its mutant's hash"
      (let [i (mutant-index c :survived :c/reset)]
        (is (= :mutant-hash-mismatch (failure (assoc-in c [:mutants i :mutant-hash] "sha256:00"))))))
    (testing "a certificate of another format"
      (is (= :unknown-format (:reason (checked (assoc c :certificate/format 2))))))
    (testing "the initial state has no parent"
      (is (= :parents-shape (failure (assoc-in c [:parents 0] [0 :c/inc :go])))))
    (testing "a certificate naming another machine is stale"
      (let [result (checked (assoc c :machine :c/other))]
        (is (= :stale (:reason result)))
        (is (= :c/counter (get-in result [:expected :machine])))
        (is (= :c/other (get-in result [:found :machine])))))))

(deftest mutant-evidence-can-be-required-and-counted
  (let [c @certificate
        stripped (dissoc c :mutants)]
    (testing "by default a certificate without mutants checks the rest"
      (is (:ok? (checked stripped))))
    (testing "required, a certificate without mutants is refused"
      (is (= {:property :killed-mutants :reason :mutants-absent}
             (:failure (cert/check view stripped {:version version :require-mutants? true}))))
      (is (:ok? (cert/check view c {:version version :require-mutants? true}))))
    (testing "an expected count is compared, and requires the mutants"
      (is (:ok? (cert/check view c {:version version :expect {:killed 2 :survived 3}})))
      (is (:ok? (cert/check view c {:version version :expect {:killed 2}})))
      (is (= {:property :killed-mutants :reason :unexpected-mutant-count
              :expected {:killed 3 :survived 2} :found {:killed 2 :survived 3}}
             (:failure (cert/check view c {:version version :expect {:killed 3 :survived 2}}))))
      (is (= :mutants-absent
             (get-in (cert/check view stripped {:version version :expect {:killed 2}})
                     [:failure :reason]))))))

(deftest malformed-input-is-refused-by-name-not-thrown
  (let [c @certificate]
    (testing "a parent that is not a vector is a bad parent"
      (doseq [parent [{0 :c/inc} #{0} 0 :c/inc "0" '(0 :c/inc :go)]]
        (is (= {:property :exact-reachability :reason :bad-parent :index 1 :parent parent}
               (:failure (checked (assoc-in c [:parents 1] parent))))
            (pr-str parent))))
    (testing "an expected count must be a non-empty map of :killed and :survived to naturals"
      (doseq [expect [3 {} [:killed 2] {:killed -1} {:killed 2.0} {:killed 2N :survived "3"}
                      {:killed 2 :extra 1} {"killed" 2}]]
        (is (= {:ok? false :reason :bad-expect :expect expect}
               (select-keys (cert/check view c {:version version :expect expect})
                            [:ok? :reason :expect]))
            (pr-str expect)))
      (is (:ok? (cert/check view c {:version version :expect {:killed 2 :survived 3}})))
      (is (:ok? (cert/check view c {:version version :expect nil}))))))

(deftest a-refuted-machine-gets-no-certificate
  (let [broken (assoc-in counter-spec [:machines :c/counter :transitions :c/finish :guard]
                         [:not done])
        error (try (cert/generate (cert/machine-view broken :c/counter) {:version version})
                   (catch clojure.lang.ExceptionInfo e (ex-data e)))]
    (is (= ::cert/refuted (:error error)))
    (is (= :invariant (get-in error [:witness :kind])))))

(deftest a-certificate-round-trips-through-edn
  (let [dir (.toFile (Files/createTempDirectory "hive-domain-cert" (make-array FileAttribute 0)))
        file (io/file dir "counter.cert.edn")
        c (assoc @certificate :source {:spec 'hive-domain.certificate-test/counter-spec
                                       :machine :c/counter :out (str file)})]
    (cert/write! file c)
    (is (= c (cert/read-certificate file)))
    (is (:ok? (cert/check-file view file {:version version})))
    (is (= [] (cert/differences c (cert/read-certificate file))))
    (is (= [:ranks] (cert/differences c (assoc-in c [:ranks :c/eventually-done 0] 9))))
    (is (= :missing (:reason (cert/check-file view (io/file dir "none.edn") {:version version}))))))

(deftest the-gate-and-the-nightly-entry-points
  (let [dir (.toFile (Files/createTempDirectory "hive-domain-cert" (make-array FileAttribute 0)))
        file (str (io/file dir "counter.cert.edn"))
        opts {:spec 'hive-domain.certificate-test/counter-spec :machine :c/counter}
        pinned (assoc opts :expect {:killed 2 :survived 3})]
    (with-out-str (cert/regenerate! (assoc opts :out file)))
    (testing "the gate passes a current certificate"
      (is (:ok? (binding [*out* (java.io.StringWriter.)] (cert/check! (assoc pinned :file file))))))
    (testing "the nightly regenerates and finds it equal"
      (is (= [] (binding [*out* (java.io.StringWriter.)] (cert/compare! (assoc opts :file file))))))
    (testing "a tampered certificate fails both, never skips"
      (cert/write! file (assoc-in (cert/read-certificate file) [:ranks :c/eventually-done 1] 1))
      (is (thrown? clojure.lang.ExceptionInfo
                   (binding [*out* (java.io.StringWriter.)] (cert/check! (assoc pinned :file file)))))
      (is (thrown? clojure.lang.ExceptionInfo
                   (binding [*out* (java.io.StringWriter.)] (cert/compare! (assoc opts :file file))))))
    (testing "a missing certificate fails the gate with the regenerate pointer"
      (let [out (java.io.StringWriter.)]
        (is (thrown? clojure.lang.ExceptionInfo
                     (binding [*out* out]
                       (cert/check! (assoc opts :file (str (io/file dir "none.edn")))))))
        (is (re-find #"missing" (str out)))))))

(deftest the-gate-requires-mutant-evidence
  (let [dir (.toFile (Files/createTempDirectory "hive-domain-cert" (make-array FileAttribute 0)))
        file (str (io/file dir "counter.cert.edn"))
        opts {:spec 'hive-domain.certificate-test/counter-spec :machine :c/counter :file file}
        gate (fn [o] (let [out (java.io.StringWriter.)
                           result (try (binding [*out* out] (cert/check! o))
                                       (catch clojure.lang.ExceptionInfo e (ex-data e)))]
                       [result (str out)]))]
    (with-out-str (cert/regenerate! (assoc opts :out file)))
    (testing "a full certificate passes and says the survivors are attested, not re-derived"
      (let [[result out] (gate (assoc opts :expect {:killed 2 :survived 3}))]
        (is (:ok? result))
        (is (re-find #"2 killed mutants, 3 attested survivors \(attested, not re-derived; compare! re-derives\)" out))))
    (testing "an expected count is compared"
      (is (:ok? (first (gate (assoc opts :expect {:killed 2 :survived 3})))))
      (let [[result out] (gate (assoc opts :expect {:killed 2 :survived 0}))]
        (is (= ::cert/gate-failed (:error result)))
        (is (re-find #"unexpected-mutant-count" out))))
    (testing "a certificate stripped of its mutants fails the gate"
      (cert/write! file (dissoc (cert/read-certificate file) :mutants))
      (let [[result out] (gate opts)]
        (is (= ::cert/gate-failed (:error result)))
        (is (re-find #"mutants-absent" out)))
      (testing "unless the caller waives the mutants explicitly"
        (let [[result out] (gate (assoc opts :require-mutants? false))]
          (is (:ok? result))
          (is (re-find #"no mutant evidence \(waived\)" out)))))
    (testing "the version binding is vacuous at RELEASE, and the gate says so"
      (is (= "RELEASE" (:hive-domain/version (cert/read-certificate file))))
      (is (re-find #"warning: .*RELEASE" (second (gate (assoc opts :require-mutants? false))))))))

(deftest only-an-explicit-false-waives-the-gate-s-mutant-evidence
  (let [dir (.toFile (Files/createTempDirectory "hive-domain-cert" (make-array FileAttribute 0)))
        file (str (io/file dir "counter.cert.edn"))
        opts {:spec 'hive-domain.certificate-test/counter-spec :machine :c/counter :file file}
        gate (fn [o] (let [out (java.io.StringWriter.)
                           result (try (binding [*out* out] (cert/check! o))
                                       (catch clojure.lang.ExceptionInfo e (ex-data e)))]
                       [result (str out)]))]
    (with-out-str (cert/regenerate! (assoc opts :out file)))
    (cert/write! file (dissoc (cert/read-certificate file) :mutants))
    (doseq [waiver [nil "false" 0 :false]]
      (let [[result out] (gate (assoc opts :require-mutants? waiver))]
        (is (= ::cert/gate-failed (:error result)) (pr-str waiver))
        (is (re-find #"mutants-absent" out) (pr-str waiver))))
    (is (:ok? (first (gate (assoc opts :require-mutants? false)))))
    (testing "a malformed expected count fails the gate by name"
      (let [[result out] (gate (assoc opts :expect {}))]
        (is (= ::cert/gate-failed (:error result)))
        (is (re-find #"bad-expect" out))))))

(deftest the-gate-refuses-unpinned-mutant-counts
  (let [dir (.toFile (Files/createTempDirectory "hive-domain-cert" (make-array FileAttribute 0)))
        file (str (io/file dir "counter.cert.edn"))
        opts {:spec 'hive-domain.certificate-test/counter-spec :machine :c/counter :file file}
        gate (fn [o] (let [out (java.io.StringWriter.)
                           result (try (binding [*out* out] (cert/check! o))
                                       (catch clojure.lang.ExceptionInfo e (ex-data e)))]
                       [result (str out)]))]
    (with-out-str (cert/regenerate! (assoc opts :out file)))
    (testing "without :expect the gate fails and names the counts to pin"
      (let [[result out] (gate opts)]
        (is (= ::cert/gate-failed (:error result)))
        (is (re-find #"expect-absent" out) out)
        (is (re-find #"\{:killed 2 :survived 3\}" out) out)))
    (testing "a killed mutant relabelled as a survivor under its correct hash"
      (let [c (cert/read-certificate file)
            i (mutant-index c :killed :c/finish)
            mutant (some #(when (= [:c/finish [:= n 3]] [(:transition %) (:dropped %)]) %)
                         (mutate/guard-mutants view))]
        (cert/write! file (assoc-in c [:mutants i]
                                    {:transition :c/finish :dropped [:= n 3] :verdict :survived
                                     :mutant-hash (cert/machine-hash (:machine mutant))}))
        (testing "is not a pass without :expect"
          (let [[result out] (gate opts)]
            (is (= ::cert/gate-failed (:error result)) out)
            (is (re-find #"expect-absent" out) out)))
        (testing "nor with :expect nil"
          (is (= ::cert/gate-failed (:error (first (gate (assoc opts :expect nil)))))))
        (testing "and is refused by the pinned counts"
          (let [[result out] (gate (assoc opts :expect {:killed 2 :survived 3}))]
            (is (= ::cert/gate-failed (:error result)))
            (is (re-find #"unexpected-mutant-count" out) out)))))
    (testing "only the explicit mutant waiver passes without :expect, and says the counts are not pinned"
      (let [[result out] (gate (assoc opts :require-mutants? false))]
        (is (:ok? result) out)
        (is (re-find #"counts not pinned" out) out)))))

(deftest the-one-waiver-turns-off-two-checks-and-an-explicit-expect-overrides-it
  ;; :require-mutants? false waives BOTH the mutant evidence and the count pin.
  ;; An :expect passed beside it is still compared and still needs the mutants.
  (let [dir (.toFile (Files/createTempDirectory "hive-domain-cert" (make-array FileAttribute 0)))
        file (str (io/file dir "counter.cert.edn"))
        opts {:spec 'hive-domain.certificate-test/counter-spec :machine :c/counter :file file
              :require-mutants? false}
        gate (fn [o] (let [out (java.io.StringWriter.)
                           result (try (binding [*out* out] (cert/check! o))
                                       (catch clojure.lang.ExceptionInfo e (ex-data e)))]
                       [result (str out)]))]
    (with-out-str (cert/regenerate! (assoc opts :out file)))
    (testing "the waiver alone passes with mutants present, and says the counts are not pinned"
      (let [[result out] (gate opts)]
        (is (:ok? result) out)
        (is (re-find #"counts not pinned" out) out)))
    (testing "the waiver with a wrong :expect fails: the pin is compared"
      (is (= ::cert/gate-failed (:error (first (gate (assoc opts :expect {:killed 3})))))))
    (testing "the waiver with an :expect fails a certificate without mutants"
      (cert/write! file (dissoc (cert/read-certificate file) :mutants))
      (let [[result out] (gate (assoc opts :expect {:killed 2}))]
        (is (= ::cert/gate-failed (:error result)))
        (is (re-find #"mutants-absent" out) out))
      (is (:ok? (first (gate opts))) "and the waiver alone still passes it"))))

(deftest the-gate-compares-a-partial-expect-on-the-key-it-names
  (let [dir (.toFile (Files/createTempDirectory "hive-domain-cert" (make-array FileAttribute 0)))
        file (str (io/file dir "counter.cert.edn"))
        opts {:spec 'hive-domain.certificate-test/counter-spec :machine :c/counter :file file}
        gate (fn [o] (let [out (java.io.StringWriter.)
                           result (try (binding [*out* out] (cert/check! o))
                                       (catch clojure.lang.ExceptionInfo e (ex-data e)))]
                       [result (str out)]))]
    (with-out-str (cert/regenerate! (assoc opts :out file)))
    (testing "{:killed k} alone and {:survived s} alone pass on the honest certificate"
      (is (:ok? (first (gate (assoc opts :expect {:killed 2})))))
      (is (:ok? (first (gate (assoc opts :expect {:survived 3}))))))
    (testing "a partial :expect with the wrong count fails, naming only the key it pins"
      (let [[result out] (gate (assoc opts :expect {:killed 3}))]
        (is (= ::cert/gate-failed (:error result)) out)
        (is (re-find #"unexpected-mutant-count" out) out)
        (is (re-find #":expected \{:killed 3\}" out) out)))
    (testing "the relabelled killed mutant is refused by either key alone"
      (let [c (cert/read-certificate file)
            i (mutant-index c :killed :c/finish)
            mutant (some #(when (= [:c/finish [:= n 3]] [(:transition %) (:dropped %)]) %)
                         (mutate/guard-mutants view))]
        (cert/write! file (assoc-in c [:mutants i]
                                    {:transition :c/finish :dropped [:= n 3] :verdict :survived
                                     :mutant-hash (cert/machine-hash (:machine mutant))}))
        (doseq [expect [{:killed 2} {:survived 3}]]
          (let [[result out] (gate (assoc opts :expect expect))]
            (is (= ::cert/gate-failed (:error result)) (pr-str expect))
            (is (re-find #"unexpected-mutant-count" out) (pr-str expect))))))
    (testing "a certificate stripped of its mutants fails a partial :expect as mutants-absent"
      (cert/write! file (dissoc (cert/read-certificate file) :mutants))
      (let [[result out] (gate (assoc opts :expect {:killed 2}))]
        (is (= ::cert/gate-failed (:error result)))
        (is (re-find #"mutants-absent" out) out)))))
