(ns hive-domain.evidence-assurance-test
  "A declared `:assurance` is a requirement, and the gate compares it to what
   the evidence actually reaches: `:unproven`/`:failed` < `:tested` <
   `:model-checked` < `:proven`, with `:stale` failing outright.

   A subject that declares none is reported against the `:tested` default but is
   not gated, which is what keeps every spec written before `:assurance`
   existed behaving exactly as it did."
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.schema :as schema]
            [hive-domain.workspace :as workspace]
            [malli.core :as m]
            [malli.instrument :as mi]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private machine :tank/machine)
(def ^:private move :tank/move)

(defn- tank
  "The tank. `law` is the assurance of the invariant law, `step` that of the
   relation law checked on the move, `transition` the move's own and `operation`
   the operation's (each nil for none)."
  [{:keys [law step transition operation]}]
  (let [n [:get [:var :state] :n]]
    {:domain/id :tank/v1
     :domain/version "0.1.0"
     :types {:tank/state [:map {:closed true} [:n [:int {:min 0 :max 3}]]]
             :tank/input [:map {:closed true} [:by [:int {:min 1 :max 1}]]]}
     ;; it names the step law, which reads the input alone: a method has no state
     :operations (cond-> {:tank/op {:methods [{:signature [:tank/input]
                                               :output :tank/state
                                               :law :tank/step}]}}
                   operation (assoc-in [:tank/op :assurance] operation))
     :laws {:tank/low (cond-> {:kind :invariant
                               :params {:state :tank/state}
                               :assert [:<= n 2]
                               :targets #{:ansatz}}
                        law (assoc :assurance law))
            ;; A step property of the move, so the move has a law to reach by.
            :tank/step (cond-> {:kind :relation
                                :params {:state :tank/state}
                                :checked-on {:transition move}
                                :assert [:= [:get [:var :input] :by] 1]
                                :targets #{:ansatz}}
                         step (assoc :assurance step))}
     :machines {machine {:state :tank/state
                         :initial {:n 0}
                         :commands {}
                         :invariants [:tank/low]
                         :liveness []
                         ;; the move leaves n as it is, so no state has a move
                         ;; that changes it: every state is an accepted end
                         :terminal true
                         :transitions {move (cond-> {:id move
                                                     :state :tank/state
                                                     :input :tank/input
                                                     :input-domain [{:by 1}]
                                                     :guard [:> n -1]
                                                     :updates {:n n}}
                                            transition (assoc :assurance transition))}}}}))

(defn- bundle
  "The bundle of `domain` with `data` layered over it, built through a compiled
   artifact so the assurance report is the one production writes."
  [domain data]
  (evidence/bundle (domain/compile-domain domain) (merge {:module "tank"} data)))

(defn- model-checked
  "Bundle data that model-checks `law-id` on the machine."
  [law-id]
  {:model-checks {machine {:verdict :ok :distinct-states 4 :laws [law-id]}}})

(defn- backend [] {:verify (fn [_] true)})

(defn- rows-of
  "The rows of `domain` against `bundle`."
  [domain bundle]
  (:rows (evidence/assurance-report domain bundle)))

(defn- row-for
  [domain bundle kind]
  (first (filter #(= kind (:kind %)) (rows-of domain bundle))))

(defn- result-of
  "What `workspace/prove-module!` answers for `bundle` about `domain`, short of a
   module on disk: `:below` is the report's own failing rows and `:verdict` its
   `run-verdict`, so neither is restated here."
  [domain bundle]
  {:module "tank"
   :audit (evidence/audit bundle)
   :failures (:failures bundle [])
   :below (:below (evidence/assurance-report domain bundle))
   :verdict (evidence/run-verdict domain bundle)})

;; -----------------------------------------------------------------------------
;; Schema
;; -----------------------------------------------------------------------------

(deftest the-assurance-level-vocabulary-is-closed
  (is (true? (m/validate schema/AssuranceLevel :tested)))
  (is (true? (m/validate schema/AssuranceLevel :model-checked)))
  (is (true? (m/validate schema/AssuranceLevel :proven)))
  (is (false? (m/validate schema/AssuranceLevel :proven-ish)))
  (is (false? (m/validate schema/AssuranceLevel "proven"))))

(deftest assurance-is-optional-on-every-subject-a-level-may-be-required-of
  (let [plain (domain/normalize (tank {}))]
    (testing "omitted: the surface is unchanged and the spec still validates"
      (is (not (contains? (get-in plain [:laws :tank/low]) :assurance)))
      (is (not (contains? (get-in plain [:machines machine :transitions move]) :assurance)))
      (is (not (contains? (get-in plain [:operations :tank/op]) :assurance)))
      (is (true? (schema/valid? plain))))
    (testing "declared: kept on the law, the transition and the operation"
      (let [kept (domain/normalize (tank {:law :proven
                                          :transition :model-checked
                                          :operation :tested}))]
        (is (= :proven (get-in kept [:laws :tank/low :assurance])))
        (is (= :model-checked (get-in kept [:machines machine :transitions move :assurance])))
        (is (= :tested (get-in kept [:operations :tank/op :assurance])))
        (is (true? (schema/valid? kept)))))
    (testing "a level outside the vocabulary is refused"
      (is (false? (schema/valid? (domain/normalize (tank {:law :proven-ish})))))
      (is (false? (schema/valid? (domain/normalize (tank {:operation :certified})))))
      (is (false? (schema/valid? (assoc-in plain
                                           [:machines machine :transitions move :assurance]
                                           :maybe)))))))

(deftest an-operation-keeps-its-assurance-whether-written-flat-or-as-methods
  (let [flat {:operations {:tank/op {:input :tank/state
                                     :output :tank/state
                                     :assurance :proven}}}
        methods {:operations {:tank/op {:methods [{:signature [:tank/state]
                                                   :output :tank/state}]
                                        :assurance :proven}}}]
    (testing "flat"
      (is (= :proven (get-in (domain/normalize flat) [:operations :tank/op :assurance]))))
    (testing "as a method set"
      (is (= :proven (get-in (domain/normalize methods) [:operations :tank/op :assurance]))))
    (testing "and it is the operation's, not a method's"
      (is (not (contains? (first (get-in (domain/normalize flat)
                                         [:operations :tank/op :methods]))
                          :assurance))))))

;; -----------------------------------------------------------------------------
;; Report
;; -----------------------------------------------------------------------------

(defn- source [] (slurp (io/resource "hive_domain/evidence.clj")))

(defn- contract-count
  "How many times the source of `hive-domain.evidence` declares `name` under an
   `m/=>`. A silent re-registration overwrites the last one, so the map of
   function schemas cannot show a duplicate; the source can."
  [name]
  (count (re-seq (re-pattern (str "\\(m/=> " name " ")) (source))))

(deftest each-declared-contract-is-registered-once
  (doseq [name ["assurance-report" "assurance-failures" "verify" "fill-report"
                "run-verdict" "verdict-reason" "audit" "status"]]
    (is (= 1 (contract-count name)) name)))

(deftest a-declared-contract-catches-a-call-of-the-wrong-arity
  (mi/instrument! {:filters [(mi/-filter-ns 'hive-domain.evidence)]})
  (try
    (testing "run-verdict declares one and two arguments, so both are accepted"
      (is (= :nothing-established (evidence/run-verdict (bundle (tank {}) {}))))
      (is (= :below-assurance (evidence/run-verdict (tank {:law :proven})
                                                    (bundle (tank {:law :proven})
                                                            (model-checked :tank/low))))))
    (testing "and a call outside the declared arities is refused"
      (is (thrown? clojure.lang.ExceptionInfo (evidence/run-verdict)))
      (is (thrown? clojure.lang.ExceptionInfo (evidence/run-verdict nil {} nil))))
    (testing "verdict-reason declares the five arguments verify passes it"
      (is (thrown? clojure.lang.ExceptionInfo
                   (#'evidence/verdict-reason [] {} (bundle (tank {}) {}) []))))
    (finally (mi/unstrument! {:filters [(mi/-filter-ns 'hive-domain.evidence)]}))))

(deftest the-report-lists-required-reached-and-a-verdict-per-subject
  (let [domain (tank {:law :proven :step :model-checked :operation :model-checked})
        b (bundle domain {})
        rows (rows-of domain b)
        by-subject (into {} (map (juxt :subject identity)) rows)]
    (testing "a law, the invariant entry of a machine, a transition and an operation"
      (is (= #{:law :invariant :transition :operation} (set (map :kind rows))))
      (is (= #{:fail :pass} (set (map :verdict rows)))))
    (testing "each row states what was required and what was reached"
      (is (= {:required :proven :declared? true :reached :unproven :verdict :fail}
             (select-keys (get by-subject {:law :tank/low})
                          [:required :declared? :reached :verdict])))
      (is (= :model-checked (:required (get by-subject {:operation :tank/op})))))
    (testing "the lone passing row is the requirement the evidence meets"
      (is (= [:pass] (mapv :verdict (filter #(= :pass (:verdict %)) rows)))))))

(deftest the-default-requirement-is-tested-and-does-not-gate
  (let [domain (tank {})
        report (evidence/assurance-report domain (bundle domain {}))]
    (is (every? #(and (= :tested (:required %)) (false? (:declared? %))) (:rows report)))
    (is (= [] (:below report)))
    (is (true? (:ok? report)))
    (testing "no requirement can be missed, so the gate is open whatever is reached"
      (is (every? #(= :pass (:verdict %)) (:rows report))))))

(deftest a-law-that-requires-proven-and-is-only-model-checked-fails-and-is-named
  (let [domain (tank {:law :proven})
        b (bundle domain (model-checked :tank/low))
        report (evidence/assurance-report domain b)]
    (testing "the law is :model-checked, which is below what it requires"
      (is (= :model-checked (get-in b [:laws :tank/low :status])))
      (is (= [{:subject {:law :tank/low} :kind :law :required :proven
               :declared? true :reached :model-checked :verdict :fail}]
             (filterv #(= :law (:kind %)) (:below report)))))
    (testing "and the gate is shut on it, naming the subject"
      (is (false? (:ok? report)))
      (let [result (evidence/verify (domain/compile-domain domain) (backend) b)]
        (is (false? (:ok? result)))
        (is (= :below-assurance (:reason result)))
        (is (contains? (set (map :subject (:below result))) {:law :tank/low}))))
    (testing "the same law requiring only :model-checked passes"
      (let [met (tank {:law :model-checked})
            ok (bundle met (model-checked :tank/low))]
        (is (= :model-checked (get-in ok [:laws :tank/low :status])))
        (is (true? (:ok? (evidence/assurance-report met ok))))))))

(deftest a-requirement-is-met-by-the-level-it-names-and-by-anything-stronger
  (doseq [[required reached] [[:model-checked :model-checked] [:model-checked :proven]]]
    (let [proven? (= :proven reached)
          ;; a law no machine lists is proven by its own certificate alone
          domain (cond-> (tank {:law required})
                   proven? (assoc-in [:machines machine :invariants] []))
          b (if proven?
              (evidence/bundle (assoc (domain/compile-domain domain)
                                      :proofs {:tank/low {:law :tank/low
                                                          :status :proven
                                                          :verified? true
                                                          :certificate {:prop '(= Int 1 1)}}})
                               {:module "tank"})
              (bundle domain (model-checked :tank/low)))
          law-row (first (filter #(and (= :law (:kind %)) (= {:law :tank/low} (:subject %)))
                                 (rows-of domain b)))]
      (is (= reached (get-in b [:laws :tank/low :status])) (pr-str reached))
      (testing "the bundle conforms to its schema and is current, so no row is stale"
        (is (true? (evidence/valid? b)) (pr-str (evidence/explain b)))
        (is (= :current (evidence/status domain b)))
        (is (not-any? #(= :stale (:verdict %)) (rows-of domain b))))
      (testing "and the law's own row reaches the level and passes"
        (is (= reached (:reached law-row)) (pr-str required reached))
        (is (= :pass (:verdict law-row)) (pr-str required reached)))
      (testing "no law row fails; the machine's invariant row is reached by its own entry"
        (is (empty? (filterv #(and (= :law (:kind %)) (= :fail (:verdict %)))
                             (rows-of domain b)))
            (pr-str required reached))))))

(deftest run-verdict-of-a-bundle-alone-answers-a-recorded-stale-row
  (let [domain (tank {})
        b (bundle domain {})
        recorded-stale (assoc-in b [:assurance 0 :verdict] :stale)]
    (is (true? (evidence/valid? recorded-stale)))
    (testing "the one-argument form reads the recorded rows, so a stale row answers"
      (is (= :assurance-stale (evidence/run-verdict recorded-stale))))
    (testing "and its declared contract admits that answer"
      (mi/instrument! {:filters [(mi/-filter-ns 'hive-domain.evidence)]})
      (try
        (is (= :assurance-stale (evidence/run-verdict recorded-stale)))
        (finally (mi/unstrument! {:filters [(mi/-filter-ns 'hive-domain.evidence)]}))))))

(deftest a-transition-is-gated-through-the-laws-checked-on-it
  (let [domain (tank {:step :model-checked :transition :model-checked})
        b (bundle domain (model-checked :tank/step))]
    (testing "the law checked on the move is :model-checked, so the move is"
      (is (= :model-checked (get-in b [:laws :tank/step :status])))
      (is (= :model-checked (:reached (row-for domain b :transition)))))
    (testing "and it is named when it requires more than it reaches"
      (let [hard (tank {:step :tested :transition :proven})
            fails (:below (evidence/assurance-report hard
                                                    (bundle hard (model-checked :tank/step))))]
        (is (contains? (set (map :subject fails)) {:machine machine :transition move}))))))

(deftest a-transition-reaches-the-strongest-of-its-step-laws
  (let [domain (assoc-in (tank {:step :model-checked :transition :model-checked})
                         [:laws :tank/step2]
                         {:kind :relation
                          :params {:state :tank/state}
                          :checked-on {:transition move}
                          :assert [:= 1 1]
                          :targets #{:ansatz}})
        b (bundle domain (model-checked :tank/step))
        row (row-for domain b :transition)]
    (testing "one step law on the move is :model-checked, the other :unproven"
      (is (= :model-checked (get-in b [:laws :tank/step :status])))
      (is (= :unproven (get-in b [:laws :tank/step2 :status] :unproven))))
    (testing "and the move reaches :model-checked, so its requirement passes"
      (is (= :model-checked (:reached row)))
      (is (= :pass (:verdict row))))))

(deftest a-sample-law-model-checked-on-its-machine-reaches-its-invariant-row
  (doseq [targets [#{:sample} #{:ansatz}]]
    (let [domain (assoc-in (tank {:law :proven}) [:laws :tank/low :targets] targets)
          b (bundle domain (model-checked :tank/low))
          by-kind (into {} (map (juxt :kind identity))
                        (filter #(= :tank/low (get-in % [:subject :law]))
                                (rows-of domain b)))]
      (testing (str "targets " (pr-str targets) ": the law and the invariant row both reach :model-checked")
        (is (= :model-checked (:reached (:law by-kind))))
        (is (= :model-checked (:reached (:invariant by-kind))))
        (is (= :fail (:verdict (:invariant by-kind)))))))
  (testing "model-checked only on another machine's run, both rows stay :unproven"
    (let [domain (assoc-in (tank {:law :proven}) [:laws :tank/low :targets] #{:sample})
          b (bundle domain {:model-checks {:other/machine {:verdict :ok
                                                           :distinct-states 4
                                                           :laws [:tank/low]}}})
          by-kind (into {} (map (juxt :kind identity))
                        (filter #(= :tank/low (get-in % [:subject :law]))
                                (rows-of domain b)))]
      (is (= :unproven (:reached (:law by-kind))))
      (is (= :unproven (:reached (:invariant by-kind)))))))
(deftest a-surviving-guard-mutant-sinks-the-transition-whatever-its-laws
  (let [domain (tank {:step :proven :transition :tested})
        b (bundle domain (assoc (model-checked :tank/step)
                                :mutants {machine {:mutants 1
                                                   :unjustified [{:transition move
                                                                  :dropped [:> 0 0]}]}}))
        report (evidence/assurance-report domain b)
        row (row-for domain b :transition)]
    (testing "the mutant is :failed on the move even though its law is :model-checked"
      (is (= :model-checked (get-in b [:laws :tank/step :status])))
      (is (= :failed (:reached row)))
      (is (= :fail (:verdict row)))
      (is (contains? (set (map :subject (:below report)))
                     {:machine machine :transition move})))))

(deftest an-operation-is-gated-through-the-laws-its-methods-claim
  (testing "an operation requiring :proven over a :model-checked law fails"
    (let [hard (tank {:step :model-checked :operation :proven})
          b (bundle hard (model-checked :tank/step))
          report (evidence/assurance-report hard b)]
      (is (= :model-checked (:reached (row-for hard b :operation))))
      (is (contains? (set (map :subject (:below report))) {:operation :tank/op}))))
  (testing "met, it passes"
    (let [met (tank {:step :model-checked :operation :model-checked})
          b (bundle met (model-checked :tank/step))]
      (is (= :pass (:verdict (row-for met b :operation)))))))

;; -----------------------------------------------------------------------------
;; Stale
;; -----------------------------------------------------------------------------

(deftest a-stale-bundle-fails-every-row-and-exits-non-zero
  (let [domain (tank {:law :proven})
        stale (assoc (bundle domain (model-checked :tank/low))
                     :spec-hash (evidence/sha256 "another spec"))
        report (evidence/assurance-report domain stale)]
    (is (:stale? report))
    (is (every? #(= :stale (:verdict %)) (:rows report)))
    (testing "verify refuses it before any certificate, on the hash"
      (let [calls (atom 0)
            counting {:verify (fn [_] (swap! calls inc) true)}
            result (evidence/verify (domain/compile-domain domain) counting stale)]
        (is (= :stale (:reason result)))
        (is (zero? @calls))))
    (testing "and `prove` exits non-zero for the module, on the stale verdict"
      (let [result (result-of domain stale)]
        (is (= :assurance-stale (:verdict result)))
        (is (= 1 (#'workspace/prove-exit [result])))))))

(deftest run-verdict-answers-a-stale-record-as-assurance-stale
  (let [domain (tank {:law :proven})
        stale (assoc (bundle domain (model-checked :tank/low))
                     :spec-hash (evidence/sha256 "another spec"))]
    (testing "against a spec it is not current for, the recorded report says nothing"
      (is (= :assurance-stale (evidence/run-verdict domain stale))))
    (testing "and without the spec only the recorded row can say so"
      (is (= :below-assurance (evidence/run-verdict stale))))))

(deftest run-verdict-checks-currency-before-any-other-reason
  (let [domain (tank {:law :proven})
        b (bundle domain (model-checked :tank/low))
        ;; Stale for the spec, and a :proven status no certificate supports.
        stale (-> b
                  (assoc :spec-hash (evidence/sha256 "another spec"))
                  (assoc-in [:laws :tank/low :status] :proven))]
    (testing "the bundle carries an audit finding"
      (is (seq (evidence/audit stale))))
    (testing "and the stale verdict still comes first"
      (is (= :assurance-stale (evidence/run-verdict domain stale))))))

(deftest run-verdict-given-a-spec-ignores-the-recorded-rows
  (let [domain (tank {:law :proven})
        b (bundle domain (model-checked :tank/low))
        forged (update b :assurance
                       (fn [rows] (mapv #(assoc % :verdict :pass :reached :proven) rows)))]
    (testing "the forged record is current and clears every row"
      (is (= :current (evidence/status domain forged)))
      (is (every? #(= :pass (:verdict %)) (:assurance forged))))
    (testing "given the spec, the recomputed rows decide"
      (is (= :below-assurance (evidence/run-verdict domain forged))))))

(deftest prove-exits-non-zero-on-a-subject-below-its-requirement
  (let [domain (tank {:law :proven})
        b (bundle domain (model-checked :tank/low))
        result (result-of domain b)
        below (:below result)]
    (is (= :below-assurance (:verdict result)))
    (is (seq below))
    (is (= 1 (#'workspace/prove-exit [result])))
    (testing "the verdict line names the subject, its requirement and what it reached"
      (let [output (with-out-str (#'workspace/print-prove-verdict [result]))]
        (is (re-find #"BELOW ASSURANCE tank" output))
        (is (re-find #":law :tank/low" output))
        (is (re-find #"requires proven, reached model-checked" output))))))

(deftest a-met-requirement-exits-zero
  (let [domain (tank {:law :model-checked})
        b (bundle domain (model-checked :tank/low))
        result (result-of domain b)
        rows (:rows (evidence/assurance-report domain b))]
    (testing "the requirement is met, so the report the result carries clears it"
      (is (= [] (:below result)))
      (is (some #(and (= :law (:kind %)) (= :pass (:verdict %))) rows)))
    (is (= :verified (:verdict result)))
    (is (= 0 (#'workspace/prove-exit [result])))))

;; -----------------------------------------------------------------------------
;; A bundle alone
;; -----------------------------------------------------------------------------

(deftest a-bundle-alone-is-ruled-on-by-the-report-it-recorded
  (let [domain (tank {:law :proven})
        b (bundle domain (model-checked :tank/low))
        from-bundle (evidence/assurance-report nil b)]
    (is (= (:assurance b) (:rows from-bundle)))
    (is (false? (:ok? from-bundle)))
    (testing "the recorded rows name the duty the evidence missed"
      (is (contains? (set (map :subject (:below from-bundle))) {:law :tank/low})))
    (testing "a forged record never outranks the spec: verify recomputes"
      ;; The law's own row is forged clear while its machine entry still fails.
      (let [forged (assoc-in b [:assurance 0]
                             (assoc (first (:assurance b))
                                    :verdict :pass :reached :proven))]
        (is (empty? (filterv #(and (= :law (:kind %)) (= :fail (:verdict %)))
                             (:rows (evidence/assurance-report nil forged)))))
        (is (= :below-assurance
               (:reason (evidence/verify (domain/compile-domain domain) (backend)
                                         forged))))))))

(deftest assurance-failures-names-what-the-bundle-recorded
  (let [domain (tank {:law :proven})
        b (bundle domain (model-checked :tank/low))]
    (is (some #(= :below-assurance (:reason %)) (evidence/assurance-failures b)))
    (is (every? :subject (evidence/assurance-failures b)))
    (testing "a stale record is named as stale"
      (is (some #(= :assurance-stale (:reason %))
                (evidence/assurance-failures
                 (assoc-in b [:assurance 0 :verdict] :stale)))))))
