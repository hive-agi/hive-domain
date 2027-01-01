(ns hive-domain.checker-test
  "The checker port itself: an unknown checker, the two declared strengths, and
   a checker that cannot run.

   The strength tests are the registration gate: a checker answers only under a
   DECLARED strength, so `(strength :nope)` throws rather than returning an
   assumed meaning.

   `the-ansatz-checker-is-unavailable-without-the-kernel` asserts `:unavailable`
   only when hive-ansatz and the kernel really are absent (they are on the CI
   classpath, which has no :test-kernel alias); with them present it says it
   measured nothing, so this namespace never passes a present kernel off as an
   absent one."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.checker :as checker]
            [hive-domain.checker.ansatz]
            [hive-domain.checker.tlc]
            [hive-domain.core :as domain]
            [hive-domain.examples.todo :as todo]
            [hive-domain.proof :as proof]
            [hive-domain.lower.inductive :as inductive]
            [hive-domain.recife-port :as recife-port]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private ansatz
  {:bounded? false
   :liveness? false
   :trace? false
   :certificate? true
   :fragment (str "linear integer fragment, kernel-checked with a stored certificate;"
                  " inductive steps quantify only over the enumerated input domain,"
                  " every step assumes the next state stays inside the state type,"
                  " and every step assumes the machine's other invariants, so a step"
                  " says nothing while one of them is under :assumes-unproven")})

(def ^:private tlc
  {:bounded? true
   :liveness? true
   :trace? true
   :certificate? false
   :fragment (str "one finite instance, every state its declared domains enumerate;"
                  " no claim past that instance, and none of the integers a law quantifies over")})

(deftest an-unknown-checker-is-an-error-and-never-a-pass
  (let [verdict (checker/check-machine-with {:checker :nope :machine {} :properties [:x]})]
    (testing "the verdict is :error with :ok? false, and names the checker"
      (is (= :error (:verdict verdict)))
      (is (false? (:ok? verdict)))
      (is (re-find #"unknown checker" (:detail verdict))))
    (testing "it carries the one verdict shape"
      (is (= #{:checker :ok? :verdict :strength :results :detail} (set (keys verdict)))))))

(deftest the-two-checkers-declare-their-strength-as-data
  (is (= ansatz (checker/strength :ansatz)))
  (is (= tlc (checker/strength :tlc)))
  (testing "an undeclared strength throws instead of answering under a guess"
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"declares no strength"
                          (checker/strength :nope)))))

(deftest a-verdict-is-ok-only-when-every-property-holds
  (let [answer checker/answer
        holds (checker/result :a :holds)]
    (is (true? (:ok? (answer :x tlc [holds holds] "d"))))
    (is (false? (:ok? (answer :x tlc [holds (checker/result :b :not-proven)] "d"))))
    (is (false? (:ok? (answer :x tlc [holds (checker/result :b :violated)] "d"))))
    (testing "no requested property is no pass"
      (is (false? (:ok? (answer :x tlc [] "d")))))
    (testing "a violation outranks a gap, and a gap outranks holding"
      (is (= :violated (:verdict (answer :x tlc [holds (checker/result :b :not-proven)
                                                     (checker/result :c :violated)] "d"))))
      (is (= :not-proven (:verdict (answer :x tlc [holds (checker/result :b :not-proven)] "d")))))
    (testing "an unavailable verdict and an error are both not ok"
      (is (false? (:ok? (checker/unavailable :x tlc "no tool"))))
      (is (false? (:ok? (checker/failure :x tlc :error "no verdict")))))))

(defn- kernel-present?
  []
  (boolean (some? (try (requiring-resolve 'hive-ansatz.ports/prove!)
                       (catch Throwable _ nil)))))

(deftest the-ansatz-checker-is-unavailable-without-the-kernel
  (if (kernel-present?)
    (println "SKIP: hive-ansatz and the Ansatz kernel are on this classpath;"
             "the absent-kernel verdict was measured in a JVM started without :test-kernel")
    (let [verdict (checker/check-machine-with {:checker :ansatz :machine {}})]
      (testing "no kernel is :unavailable with :ok? false, never a pass"
        (is (= :unavailable (:verdict verdict)))
        (is (false? (:ok? verdict)))
        (is (= ansatz (:strength verdict))))
      (testing "the reason names what is missing"
        (is (re-find #"hive-ansatz" (:detail verdict)))))))

(defn- counting-ports
  "Kernel ports that accept every theorem and count each one they are asked
   to prove, so a test reads how many obligations reached the prover."
  [calls]
  {:prover (fn [theorem _params _prop _tactics] (swap! calls conj theorem) nil)
   :persist (fn [_lowered] "sha256:00")
   :verify-artifact (fn [_address _theorem _params _prop] true)})

(def ^:private over-limit-twin
  "The compiled todo `:over-limit` twin of `run`, compiled once per run."
  (memoize (fn [run] (domain/compile-domain (todo/twin-spec :over-limit run)))))

(deftest a-one-law-request-discharges-only-that-law
  (let [run "filter"
        artifact (over-limit-twin run)
        machine (keyword run "list")
        step (inductive/obligation-id machine (keyword run "live-bounded") ["step" (keyword run "add-3") 1])
        calls (atom [])
        answer (checker/check-machine-with {:checker :ansatz :machine artifact
                                            :machine-id machine
                                            :properties [step]
                                            :ports (counting-ports calls)})]
    (testing "the artifact has hundreds of obligations, the request names one"
      (is (< 400 (count (proof/machine-obligations artifact))))
      (is (contains? (proof/machine-obligations artifact) step)))
    (testing "exactly one obligation reaches the prover"
      (is (= 1 (count @calls))))
    (testing "and it is the one asked for"
      (is (= [{:id step :verdict :holds}] (map #(dissoc % :detail) (:results answer)))))))

(deftest a-machine-request-discharges-only-that-machines-obligations
  (let [run "filter"
        artifact (over-limit-twin run)
        machine (keyword run "list")
        calls (atom [])
        answer (checker/check-machine-with {:checker :ansatz :machine artifact
                                            :machine-id machine
                                            :ports (counting-ports calls)})
        inductive (proof/machine-obligations artifact)]
    (testing "no plain law of the artifact reaches the prover"
      (is (= (count inductive) (count @calls)))
      (is (= (count inductive) (count (:results answer))))
      (is (= (set (keys inductive)) (set (map :id (:results answer))))))))

(deftest a-law-id-outside-the-machine-is-no-such-obligation-and-costs-nothing
  (let [run "filter"
        law (keyword run "live-bounded")
        calls (atom [])
        answer (checker/check-machine-with {:checker :ansatz :machine (over-limit-twin run)
                                            :machine-id (keyword run "list")
                                            :properties [law]
                                            :ports (counting-ports calls)})]
    (is (= 0 (count @calls)))
    (is (= [{:id law :verdict :not-proven :detail "no such obligation"}] (:results answer)))))

(deftest the-tlc-checker-passes-no-law-that-tlc-was-not-given
  (let [run "filter"
        artifact (over-limit-twin run)
        [bounded settled step] (map #(keyword run %) ["live-bounded" "open-eventually-settled-1"
                                                      "frame-1.add-2.1"])
        asked (fn [result & laws]
                (with-redefs [recife-port/load-model-spec! (constantly {:init-state {} :components []})]
                  (checker/check-machine-with
                   {:checker :tlc :machine artifact :machine-id (keyword run "list")
                    :properties laws :class-dir "src"
                    :ports {:check (fn [spec run-model] (run-model spec))
                            :run-model (constantly result)}})))
        passed {:status :ok :details {:distinct-states 3}}
        unknown (fn [id] {:id id :verdict :not-proven :detail "no such law in the plan of the machine"})
        verdicts (juxt :ok? :verdict :results)]
    (testing "a misspelt law, on a machine that passes"
      (is (= [false :not-proven [(unknown :todo/typo)]] (verdicts (asked passed :todo/typo)))))
    (testing "a step law, which is a law of the domain that TLC does not get"
      (is (= :relation (get-in artifact [:laws step :kind])))
      (is (= [false :not-proven [(unknown step)]] (verdicts (asked passed step)))))
    (testing "beside laws that TLC did check"
      (is (= [true :holds [{:id bounded :verdict :holds} {:id settled :verdict :holds}]]
             (verdicts (asked passed bounded settled))))
      (is (= [false :not-proven [{:id bounded :verdict :holds} (unknown :todo/typo)]]
             (verdicts (asked passed bounded :todo/typo)))))
    (testing "on a run that refutes something, the law is not one TLC did not reach"
      (is (= [(unknown :todo/typo)] (:results (asked {:status :fail} :todo/typo)))))))

(deftest a-whole-artifact-request-answers-what-the-proving-path-answers
  (let [run "filter"
        artifact (over-limit-twin run)
        direct-calls (atom [])
        direct (proof/discharge artifact (proof/ansatz-backend (counting-ports direct-calls)))
        calls (atom [])
        answer (checker/check-machine-with {:checker :ansatz :machine artifact
                                            :ports (counting-ports calls)})
        by-port (into {} (map (juxt :id :verdict)) (:results answer))]
    (testing "every obligation is still discharged once"
      (is (= (count @direct-calls) (count @calls)))
      (is (= (count direct) (count (:results answer)))))
    (testing "and the verdict per obligation follows the proving path's status"
      (is (= (into {} (map (fn [[id {:keys [status]}]]
                             [id (if (= :proven status) :holds :not-proven)]))
                   direct)
             by-port)))))
