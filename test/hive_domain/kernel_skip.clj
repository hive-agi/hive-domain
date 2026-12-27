(ns hive-domain.kernel-skip
  "How a ^:kernel test says it measured nothing, in a form CI cannot miss.

   A kernel test that finds no kernel calls `skip!` instead of printing. When
   the kernel is REQUIRED, `skip!` reports a test failure, so the runner exits
   non-zero whatever the output looks like (an indented SKIP, or one glued to
   earlier output without a newline, used to pass a `grep '^SKIP'` guard).
   The kernel is required when

   - hive-ansatz or the Ansatz kernel is on the classpath (alias :test-kernel):
     a SKIP then means the kernel failed to load, never that it was left out;
   - or the JVM property `hive.domain.kernel` is \"required\" (the CI kernel
     steps pass `-Dhive.domain.kernel=required`, so a step that lost the
     alias fails instead of skipping).

   Otherwise it prints `SKIP: <reason>` on a line of its own and counts it;
   `skipped` answers the count, which the CI step does not need but a REPL
   run can read.

   A skip for a tool that is not the kernel (recife, quint, a JVM property)
   stays a plain print: only the kernel's absence is a failure."
  (:require [clojure.java.io :as io]
            [clojure.test :as t]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def kernel-resources
  "Classpath resources whose presence means the kernel jars are there."
  ["hive_ansatz/ports.clj" "ansatz/kernel/env.clj"])

(defn kernel-on-classpath?
  "True when hive-ansatz or the Ansatz kernel is on the classpath."
  []
  (boolean (some io/resource kernel-resources)))

(defn required?
  "True when a kernel test may not skip: the kernel jars are on the classpath,
   or the JVM property `hive.domain.kernel` is \"required\"."
  []
  (or (= "required" (System/getProperty "hive.domain.kernel"))
      (kernel-on-classpath?)))

(defonce ^:private skips (atom 0))

(defn skipped
  "How many kernel tests have skipped in this JVM."
  []
  @skips)

(defn skip!
  "The kernel is absent and the test measured nothing: `reason` says what.
   A failure when the kernel is `required?`, a counted SKIP line otherwise."
  [& reason]
  (let [text (apply str (interpose " " (cons "hive-ansatz and the Ansatz kernel are not on the classpath;"
                                             reason)))]
    (if (required?)
      (t/do-report {:type :fail
                    :message (str "KERNEL REQUIRED but absent: " text
                                  (if (kernel-on-classpath?)
                                    " (the kernel jars are on the classpath; it failed to load)"
                                    " (-Dhive.domain.kernel=required)"))
                    :expected 'kernel :actual nil})
      (do (swap! skips inc)
          (println)
          (println (str "SKIP: " text))))))
