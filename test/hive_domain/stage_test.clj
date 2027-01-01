(ns hive-domain.stage-test
  "A stage past its bound ends as data: the run goes on, the obligation is open
   with reason `:timeout`, and nothing about it reads as a proof."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.examples.todo :as todo]
            [hive-domain.failure :as failure]
            [hive-domain.kernel-skip :as kernel-skip]
            [hive-domain.lower.ansatz :as lower]
            [hive-domain.proof :as proof]
            [hive-domain.prove :as prove]
            [hive-domain.resource :as resource]
            [hive-domain.stage :as stage]
            [hive-domain.tools :as tools]
            [hive-domain.workspace :as workspace]
            [hive-domain.module :as module]
            [clojure.string :as str]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- caught
  "What the thunk `f` throws, or nil."
  [f]
  (try (f) nil (catch Throwable t t)))

(defn- deaf
  "Runs until `release` is delivered, whatever interrupts it."
  [release]
  (loop []
    (when (= ::waiting (try (deref release 20 ::waiting)
                            (catch InterruptedException _ ::waiting)))
      (recur))))

(def ^:private short-limits
  (stage/limits {:prove 60 :lower 5000 :encode 60 :verify 60 :model-check 60
                 :mutants 60 :grace 2000}))

(deftest limits-refuse-what-would-bound-nothing
  (is (= 7 (:prove (stage/limits {:prove 7}))))
  (is (= stage/default-limits (stage/limits nil)))
  (doseq [bad [{:proof 7} {:prove 0} {:prove nil} {:prove "7"}]]
    (testing (pr-str bad)
      (is (= :hive-domain.stage/invalid-limits
             (:error (ex-data (caught #(stage/limits bad)))))))))

(deftest a-stage-inside-its-bound-is-the-call-itself
  (is (= 3 (stage/run {} :prove #(+ 1 2))))
  (is (nil? (stage/run {} :prove (constantly nil))))
  (testing "what the stage throws is thrown as itself"
    (let [error (OutOfMemoryError. "Java heap space")]
      (is (identical? error (caught #(stage/run {} :prove (fn [] (throw error)))))))))

(deftest a-stage-past-its-bound-is-a-named-timeout
  (let [seen (atom [])
        error (caught #(stage/run {:limits short-limits :subject {:machine :m/one}
                                   :on-overrun (partial swap! seen conj)}
                                  :prove (fn [] (Thread/sleep 60000))))
        report (stage/overrun-of error)]
    (is (= {:machine :m/one :stage :prove :limit-ms 60 :stopped? true}
           (dissoc report :elapsed-ms :heap-mb)))
    (is (<= 60 (:elapsed-ms report) 5000))
    (is (nat-int? (:heap-mb report)))
    (is (= [report] @seen))
    (testing "and the resource gate reads it as a timeout with its limit"
      (is (= {:cause :timeout :failure :timeout :limit "60 ms" :overrun report}
             (select-keys (resource/classify error) [:cause :failure :limit :overrun]))))))

(deftest a-stage-that-does-not-stop-says-so-and-holds-its-gate
  (let [release (promise)
        plan {:limits (stage/limits {:model-check 40 :grace 40}) :gate (stage/gate)}
        report #(stage/overrun-of (caught %))]
    (is (false? (:stopped? (report #(stage/run plan :model-check (fn [] (deaf release)))))))
    (testing "nothing of the same gate starts beside it"
      (let [ran (atom false)
            refused (report #(stage/run plan :model-check (fn [] (reset! ran true))))]
        (is (true? (:blocked? refused)))
        (is (false? @ran))))
    (deliver release true)
    (is (some #{:free} (repeatedly 100 #(do (Thread/sleep 20)
                                            (try (stage/run plan :model-check (constantly :free))
                                                 (catch clojure.lang.ExceptionInfo _ nil)))))
        "and the gate opens once it has ended")))

;; -----------------------------------------------------------------------------
;; The prove run
;; -----------------------------------------------------------------------------

(def ^:private artifact (delay (domain/compile-domain (todo/spec "stage-test"))))

(defn- ports
  "A kernel double that proves everything; `slow?` decides, by lowered theorem,
   which one hangs in the port `where`."
  [where slow?]
  (let [hang (fn [port theorem] (when (and (= where port) (slow? theorem)) (Thread/sleep 60000)))]
    {:prover (fn [theorem _ _ _] (hang :prover theorem) nil)
     :persist (fn [{:keys [theorem]}] (hang :persist theorem) (str "sha256:" (hash theorem)))
     :verify-artifact (fn [_ theorem _ _] (hang :verify-artifact theorem) true)}))

(defn- small
  "The todo artifact with the obligations of two invariants only."
  []
  (let [kept (->> (proof/machine-obligations @artifact) vals (map :invariant) distinct (take 2) set)]
    (fn [_ {:keys [invariant]}] (contains? kept invariant))))

(deftest one-hanging-obligation-leaves-the-others-proven
  (let [declared (proof/machine-obligations @artifact)
        keep? (small)
        [slow-id slow] (first (filter (fn [[id o]] (and (:transition o) (keep? id o)))
                                      declared))
        theorem (:theorem (lower/lower slow))]
    (doseq [[port stage] {:prover :prove :persist :encode :verify-artifact :verify}]
      (testing (name stage)
        (let [results (proof/discharge @artifact
                                       (proof/ansatz-backend (ports port #{theorem})
                                                             {:prove 60 :encode 60 :verify 60})
                                       keep?)
              late (get results slow-id)]
          (is (= {:status :error :reason :timeout :cause :timeout}
                 (select-keys late [:status :reason :cause])))
          (is (= {:stage stage :limit-ms 60 :stopped? true
                  :invariant (:invariant slow) :transition (:transition slow)}
                 (select-keys (:overrun late)
                              [:stage :limit-ms :stopped? :invariant :transition])))
          (is (= #{:proven} (set (map :status (vals (dissoc results slow-id))))))
          (is (= [(:overrun late)] (proof/overruns results)))
          (is (= {:id slow-id :status :error :reason :timeout}
                 (select-keys (first (proof/slowest results 1)) [:id :status :reason]))))))))

(deftest a-run-out-of-time-still-answers-every-obligation
  (let [keep? (small)
        calls (atom 0)
        backend (proof/ansatz-backend (assoc (ports nil nil)
                                             :prover (fn [& _] (swap! calls inc) (Thread/sleep 30) nil))
                                      {:run 100})
        results (proof/discharge @artifact backend keep?)
        late (filter #(= :timeout (:reason %)) (vals results))]
    (is (= (count (filter (fn [[id o]] (keep? id o)) (proof/machine-obligations @artifact)))
           (count results)))
    (is (seq late))
    (is (= #{:run} (set (map (comp :stage :overrun) late))))
    (is (= @calls (- (count results) (count late))) "the late ones never reach the kernel")))

(deftest a-declared-counterexample-is-answered-after-the-run-limit
  (let [[id {:keys [machine]}] (first (proof/machine-obligations @artifact))
        refuted (assoc-in @artifact [:machines machine :ansatz :obligations id :counterexample]
                          {:state {:next 1}})
        results (with-redefs [stage/elapsed-ms (constantly 5)]
                  (proof/discharge refuted (proof/ansatz-backend (ports nil nil) {:run 5}) (small)))]
    (is (= {:status :refuted :counterexample {:state {:next 1}}}
           (select-keys (get results id) [:status :counterexample])))
    (is (= #{:timeout} (set (map :reason (vals (dissoc results id))))))))

(deftest an-overrun-is-an-open-obligation-of-a-written-bundle
  (let [hung (->> (proof/machine-obligations @artifact) vals (filter :transition) first)
        theorem (:theorem (lower/lower hung))
        proven (proof/prove! @artifact (proof/ansatz-backend (ports :prover #{theorem}) {:prove 60}))
        bundle (evidence/bundle proven {:module "todo" :versions {}})
        invariants (get-in bundle [:machines (:machine hung) :invariants])]
    (is (= :unproven (:status (get invariants (:invariant hung)))))
    (is (some #(and (= :timeout (:reason %))
                    (= (:transition hung) (get-in % [:subject :transition])))
              (:failures bundle)))
    (is (empty? (evidence/audit bundle)))))

(deftest the-run-limit-holds-for-the-attempts-made-again
  (let [steps (filter :transition (vals (proof/machine-obligations @artifact)))
        failing (:invariant (first steps))
        refused (into #{} (comp (filter #(= failing (:invariant %)))
                                (map (comp :theorem lower/lower)))
                      steps)
        calls (atom 0)
        backend (proof/ansatz-backend
                 (assoc (ports nil nil) :prover (fn [theorem & _]
                                                  (swap! calls inc)
                                                  (when (refused theorem) "refused")))
                 {:run 5})
        run (fn [options elapsed]
              (reset! calls 0)
              (let [proved (with-redefs [stage/elapsed-ms elapsed]
                             (proof/prove! @artifact backend options))]
                {:calls @calls :overruns (proof/overruns (:proofs proved))}))
        first-round (:calls (run {:retry-limit 0} (constantly 0)))
        in-time (run {} (constantly 0))
        late (run {} (fn [_] (if (< @calls first-round) 0 5)))]
    (is (< first-round (:calls in-time)) "the others are attempted again")
    (is (= [] (:overruns in-time)))
    (is (= first-round (:calls late)) "past the limit nothing more reaches the kernel")
    (is (= #{:run} (set (map :stage (:overruns late)))))))

;; -----------------------------------------------------------------------------
;; The checkers fail closed
;; -----------------------------------------------------------------------------

(deftest a-checker-past-its-bound-is-never-a-pass
  (let [seen (atom [])
        stages {:limits short-limits :on-overrun (partial swap! seen conj)}
        hang (fn [& _] (Thread/sleep 60000))
        machine (first (keys (:machines @artifact)))
        gathered (prove/gather @artifact {:model-check hang :mutants hang :stages stages} {})]
    (is (empty? (:model-checks gathered)))
    (is (empty? (:mutants gathered)))
    (is (= #{:tlc-error :mutant-error} (set (map :reason (:failures gathered)))))
    (is (every? failure/reasons (map :reason (:failures gathered))))
    (is (= #{[:model-check machine] [:mutants machine]}
           (set (map (juxt :stage :machine) @seen))))))

(defn- proved-module
  "What `prove-module!` answers for the todo spec as a module with `limits`,
   its obligations refused at once and `ports` its checkers."
  [limits ports]
  (let [dir (.toFile (java.nio.file.Files/createTempDirectory
                      "hive-domain-stage" (make-array java.nio.file.attribute.FileAttribute 0)))
        module {:name "todo" :dir dir :config {:output-dir "out" :limits limits}}
        refusing {:prove (fn [_] {:status :refused :reason :kernel-refused}) :verify (constantly false)}]
    (with-redefs [module/read-spec (fn [_] (todo/spec "stage-module"))]
      (workspace/prove-module! module refusing ports {:versions {}}))))

(deftest the-limits-of-a-module-bound-its-prove-run
  (let [hang (fn [& _] @(promise))
        printed #(with-out-str (#'workspace/print-prove-result %))]
    (testing "a checker past its bound: the bundle is written, the run is not verified"
      (let [{:keys [file verdict overruns] :as result}
            (proved-module {:model-check 60} {:model-check hang})]
        (is (= [[:model-check 60]] (map (juxt :stage :limit-ms) overruns)))
        (is (some #(= :tlc-error (:reason %)) (:failures (evidence/read file))))
        (is (not= :verified verdict))
        (is (str/includes? (printed result) "TIMED OUT: 1 at stage model-check, limit 60 ms"))))
    (testing "a compile past its bound leaves nothing to write"
      (with-redefs [domain/compile-domain hang]
        (let [{:keys [file verdict overruns] :as result} (proved-module {:compile 60} {})]
          (is (= [nil :timeout [:compile]] [file verdict (map :stage overruns)]))
          (is (str/includes? (printed result) "no bundle written"))
          (is (= 1 (#'workspace/prove-exit [result]))))))
    (testing "a limit nobody runs under is refused"
      (is (= :hive-domain.stage/invalid-limits
             (:error (ex-data (caught #(proved-module {:modelcheck 60} {})))))))))

;; -----------------------------------------------------------------------------
;; The live kernel
;; -----------------------------------------------------------------------------

(defn- work-count
  "Hard for omega: a chain of `n` two-way choices over as many variables."
  [n]
  (let [variable #(symbol (str "x" %))]
    {:params (into [] (mapcat #(vector (variable %) :- 'Int)) (range (inc n)))
     :prop (reduce (fn [goal i]
                     (list '=> (list 'Or (list '= 'Int (variable (inc i)) (list '+ (variable i) 1))
                                     (list '= 'Int (variable (inc i)) (list '- (variable i) 1)))
                           goal))
                   (list '=> (list '= 'Int (variable 0) 0)
                         (list '<= 'Int (variable n) (inc n)))
                   (range n))
     :tactics (conj (mapv #(list 'intro (symbol (str "h" %))) (range (inc n))) '(omega))}))

(deftest ^:kernel omega-stops-at-the-bound
  (if-let [{:keys [prover]} (tools/ansatz-ports (java.io.File. "target/stage-test"))]
    (let [{:keys [params prop tactics]} (work-count 16)
          prove (stage/bounded {:limits (stage/limits {:prove 400 :grace 1500})} :prove prover)]
      (is (nil? (prover 'stage_warm '[x :- Int] '(=> (>= Int x 1) (>= Int x 0))
                        '[(intro h0) (omega)])))
      (testing "left alone it runs to the end of its own budget, far past the bound"
        (is (re-find #"omega work budget exhausted \(1000000\)"
                     (str (prover 'stage_alone params prop tactics)))))
      (testing "under the bound its thread has ended within the grace"
        (is (= {:stage :prove :limit-ms 400 :stopped? true}
               (select-keys (stage/overrun-of (caught #(prove 'stage_bound params prop tactics)))
                            [:stage :limit-ms :stopped?])))))
    (kernel-skip/skip! "stage-test")))
