(ns hive-domain.resource-test
  "`hive-domain.resource`: a resource stop (heap, stack, timeout, solver budget)
   is named with the resource, the limit hit and what to raise, and is never a
   refusal of the theorem."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.failure :as failure]
            [hive-domain.resource :as resource]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(deftest every-resource-cause-names-the-resource-its-limit-and-what-to-raise
  (doseq [[label t cause failure-reason resource-text]
          [["the heap" (OutOfMemoryError. "Java heap space")
            :out-of-memory :kernel-error "JVM heap"]
           ["the stack" (StackOverflowError.)
            :stack-overflow :kernel-error "JVM thread stack"]
           ["wall-clock time"
            (java.util.concurrent.TimeoutException. "timed out after 30000 ms")
            :timeout :timeout "wall-clock time"]
           ["the solver's work budget"
            (ex-info "Tactic error: omega work budget exhausted (1000000)"
                     {:kind :tactic-error :tactic :omega :limit :work :value 1000000})
            :solver-budget :solver-budget "the solver's work budget"]]]
    (testing label
      (let [named (resource/classify t)]
        (is (= cause (:cause named)))
        (is (= failure-reason (:failure named)) (pr-str named))
        (is (= resource-text (:resource named)))
        (is (string? (:limit named)))
        (is (not (empty? (:limit named))))
        (is (re-find #"raise" (:raise named)) (:raise named))
        (is (re-find #"raise" (:message named)))
        (is (contains? failure/reasons (:failure named))
            "the reason the bundle records is of the closed set"))
      (let [named (resource/classify t)
            v (resource/verdict named)]
        (is (= :artifact-resource-exhausted (:reason v)) "still a refusal")
        (is (= (:cause named) (:cause v)))))))

(deftest a-genuine-refusal-is-no-resource-failure
  (testing "an ill-typed proof, an unknown constant, a failed tactic"
    (doseq [m ["ill-typed proof" "unknown constant Nat" "omega failed"
               "proof rejected — type mismatch"]]
      (is (nil? (resource/classify-message m)) m)))
  (testing "a plain exception carries no resource cause"
    (is (nil? (resource/classify (ex-info "kernel died" {}))))))

(deftest a-message-naming-a-resource-limit-is-an-error-not-a-refusal
  (testing "a budget stop a prover answers as a message"
    (is (= :solver-budget
           (:cause (resource/classify-message
                    "Tactic error: omega work budget exhausted (1000000)"))))
    (is (= :solver-budget
           (:cause (resource/classify-message
                    "Tactic error: grind fact budget exhausted (100)"))))
    (is (= :solver-budget
           (:cause (resource/classify-message
                    "Tactic error: grind_v2: splits budget exhausted (9)"))))
    (is (= :solver-budget
           (:cause (resource/classify-message "WHNF reduction fuel exhausted")))))
  (testing "an exhausted heap and a timeout in the prover's own phrasing"
    (is (= :out-of-memory
           (:cause (resource/classify-message
                    "java.lang.OutOfMemoryError: Java heap space"))))
    (is (= :timeout
           (:cause (resource/classify-message
                    "Declaration timed out after 30000ms"))))
    (testing "and the limit the timeout phrasing carries is the limit reported"
      (is (= "30000 ms"
             (:limit (resource/classify-message "Declaration timed out after 30000ms"))))))
  (testing "the closed-set reason a resource failure is recorded under"
    (is (= :kernel-error (resource/reason-of {:failure :kernel-error})))
    (is (= :timeout (resource/reason-of {:failure :timeout})))
    (is (= :kernel-error (resource/reason-of {:failure :not-in-the-set})))
    (is (= :kernel-error (resource/reason-of nil)))))

(deftest the-words-alone-are-not-a-resource-stop
  ;; The text patterns matched
  ;; ANYWHERE in a message, so a genuine refusal that merely named a timeout,
  ;; a heap or a budget was misread as a resource stop. Verified before the
  ;; fix: classify-message on the first message below answered
  ;; {:cause :timeout :limit "unknown"}, and the obligation then answered
  ;; :status :error :reason :timeout for what is a refusal of the proof.
  (testing "a refusal of a law whose name holds 'timeout' is a refusal"
    (let [m "type mismatch in theorem order_timeout_law: expected Nat"]
      (is (nil? (resource/classify-message m))
          (str "misread as " (pr-str (resource/classify-message m))))))
  (testing "and one whose name holds 'heap' or 'budget' or 'depth'"
    (doseq [m ["unknown constant heap_space_lemma"
               "type mismatch in theorem balance_work_budget_lemma: expected Int"
               "cannot unify depth_limit_law with Int"
               "omega could not derive: session_timeout_pending"
               "assumption stack_overflow_guard is not discharged"]]
      (is (nil? (resource/classify-message m)) m)))
  (testing "a refusal that mentions a timeout in passing is still a refusal"
    (is (nil? (resource/classify-message
               "omega failed: the goal mentions a timeout and a budget exhausted lemma"))))
  (testing "while the prover's own phrasing is still a stop"
    (is (= :timeout
           (:cause (resource/classify-message "Declaration timed out after 30000ms"))))
    (is (= :solver-budget
           (:cause (resource/classify-message
                    "Tactic error: omega work budget exhausted (1000000)"))))))
