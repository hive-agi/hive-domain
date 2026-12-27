(ns hive-domain.checker-ansatz-live-test
  "The `:ansatz` checker over the REAL hive-ansatz ports and Ansatz kernel.

   The equivalence test is the point of the slice: the port must report exactly
   what the existing proving path reports, so it is run against
   `proof/discharge` on the same artifact and both answers are compared per
   obligation. A port that quietly answered differently would still pass a test
   that only looked at its own output.

   `the-false-law-is-not-proven` uses the `live-bounded` invariant of the todo
   `:over-limit` twin, whose `add-3` step no longer guards the limit and which
   `examples-todo-live-test` already proves/refutes. `check` passes that twin
   (its headroom keeps the bad step inside the type), so it compiles.

   Without hive-ansatz and the kernel on the classpath every test says it
   measured nothing; see `proof-ansatz-live-test` for the aliases that put them
   there."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.checker :as checker]
            [hive-domain.checker.ansatz]
            [hive-domain.core :as domain]
            [hive-domain.examples.parcela :as parcela]
            [hive-domain.examples.todo :as todo]
            [hive-domain.proof :as proof]
            [hive-domain.workspace :as workspace]
            [hive-domain.kernel-skip :as kernel])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- temp-dir ^java.io.File [prefix]
  (.toFile (Files/createTempDirectory prefix (make-array FileAttribute 0))))

(defn- ports []
  (workspace/ansatz-ports (temp-dir "hive-domain-checker-ansatz")))

(defn- skip [what]
  (kernel/skip! what "was not measured"))

(defn- verdicts
  "Obligation id -> the checker's verdict, from one `:ansatz` answer."
  [answer]
  (into {} (map (juxt :id :verdict)) (:results answer)))

(deftest ^:kernel the-port-reports-what-the-proving-path-reports
  (if-let [kernel-ports (ports)]
    (let [run (str "checker" (System/nanoTime))
          artifact (domain/compile-domain (parcela/spec run))
          direct (proof/discharge artifact (proof/ansatz-backend kernel-ports))
          port (checker/check-machine-with {:checker :ansatz :machine artifact
                                            :ports kernel-ports})
          proven (into #{} (keep (fn [[id found]] (when (= :proven (:status found)) id)) direct))
          not-proven (into #{} (comp (remove (comp #{:proven} :status val)) (map key)) direct)
          by-port (verdicts port)]
      (testing "every obligation the kernel proves is :holds through the port"
        (is (seq proven))
        (is (= proven (into #{} (keep (fn [[id v]] (when (= :holds v) id)) by-port)))))
      (testing "every obligation it does not prove is :not-proven through the port"
        (is (seq not-proven))
        (is (= not-proven (into #{} (keep (fn [[id v]] (when (= :not-proven v) id)))
                                by-port))))
      (testing "the port has a row per obligation and is not a pass"
        (is (= (count direct) (count (:results port))))
        (is (false? (:ok? port)))
        (is (= :not-proven (:verdict port)))))
    (skip "the parcela equivalence")))

(deftest ^:kernel the-false-law-is-not-proven
  (if-let [kernel-ports (ports)]
    (let [run (str "checker" (System/nanoTime))
          artifact (domain/compile-domain (todo/twin-spec :over-limit run))
          machine (keyword run "list")
          law (keyword run "live-bounded")
          answer (checker/check-machine-with {:checker :ansatz :machine artifact
                                              :machine-id machine
                                              :properties [law]
                                              :ports kernel-ports})]
      (testing "the over-limit twin's live-bounded is not proven, and is never :holds"
        (is (= [{:id law :verdict :not-proven}]
               (map #(dissoc % :detail) (:results answer))))
        (is (= :not-proven (:verdict answer)))
        (is (false? (:ok? answer)))))
    (skip "the false law under :ansatz")))
