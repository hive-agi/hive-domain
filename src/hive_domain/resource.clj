(ns hive-domain.resource
  "A resource failure, named: the JVM or the solver ran out of something and
   therefore reached no verdict.

   A gate that catches `Throwable` fails closed, and that is right. What it
   must not do is report a resource stop as a judgment: an exhausted heap is
   not a false theorem, and an engineer chasing a \"wrong proof\" that was
   really an OutOfMemoryError wastes hours, so
   every refusal is named. This namespace turns a throw or a rejection message
   into `{:cause :failure :resource :limit :raise :message}`:

     :cause    :out-of-memory | :stack-overflow | :timeout | :solver-budget
     :failure  the `hive-domain.failure/reasons` keyword the bundle records
               for it (:kernel-error, :timeout, :solver-budget)
     :resource the resource that ran out
     :limit    the limit it hit
     :raise    what a caller raises to give the check room
     :message  all three, in one line
     :overrun  the report of the stage that ran past its bound, when that is
               what stopped it (`hive-domain.stage/overrun`)

   Nothing here decides a verdict: a resource failure is always a refusal, it
   never turns into a pass, and it is never a refutation of the model.

   Should an OOM be rethrown rather than swallowed? SWALLOW IT NAMED, DO NOT
   RETHROW. After
   an OutOfMemoryError the JVM state is unreliable, and a gate that lets it
   escape turns one exhausted check into a dead run that says nothing at all
   about the other artifacts; a named refusal is the smaller, more useful
   failure. What must not happen is that the OOM be READ as a verdict, and the
   named `:artifact-resource-exhausted` is what stops that. The size of the
   check that ran out is the signal that the JVM is short: it names the -Xmx
   it hit and says to raise it, so the caller runs again with room instead of
   chasing a wrong proof. If a caller ever needs the JVM torn down after OOM,
   the place is the process that owns the run, not this pure gate."
  (:require [hive-domain.failure :as failure]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def causes
  "The resources a check may run out of."
  #{:out-of-memory :stack-overflow :timeout :solver-budget})

(def failure-reasons
  "The reason of the closed set (`hive-domain.failure/reasons`) each cause is
   recorded under."
  {:out-of-memory :kernel-error
   :stack-overflow :kernel-error
   :timeout :timeout
   :solver-budget :solver-budget})

(def ^:private budget-amount
  "The number a budget-exhaustion message carries: ansatz names it in
   parentheses, `omega work budget exhausted (1000000)`."
  #"\(([^)]+)\)")

(def ^:private time-pattern
  "The prover's OWN timeout phrasing, `Declaration timed out after 30000ms`
   (ansatz.export.storage). Anchored to it: a message that merely names a
   timeout elsewhere (a law called `order_timeout_law`, a refusal that mentions
   one) is not a resource stop."
  #"timed out after \d+ ?ms")

(def ^:private time-limit-amount
  "The milliseconds the timeout phrasing carries."
  #"timed out after (\d+) ?ms")

(def ^:private text-causes
  "The resource a kernel message NAMES, in the order the patterns are tried.
   Every pattern is anchored to the prover's own phrasing (measured against
   ansatz 0.2.715): a pattern that matched the bare words matched ANY message
   that happened to contain them, so a genuine refusal about a law called
   `order_timeout_law` was read as a timeout stop and the obligation answered
   an error instead of a refusal. What the
   prover actually says:

     ansatz.tactic.omega.omega-m/limit!   Tactic error: omega work budget exhausted (1000000)
     ansatz.tactic.grind.egraph            Tactic error: grind fact budget exhausted (100)
     ansatz.tactic.grind.action/fail!      Tactic error: grind_v2: splits budget exhausted (9)
     ansatz.kernel.reduce                  WHNF reduction fuel exhausted
                                           WHNF depth limit exceeded
     ansatz.export.storage                 Declaration timed out after 30000ms
     ansatz.tactic.grind.action            maximum recursion depth exceeded (maxRecDepth = 512)

   A JVM class or ex-data (`:kind :tactic-error`) names its cause directly and
   never goes through this table."
  [[time-pattern :timeout]
   [#"(?:java\.lang\.)?OutOfMemoryError: Java heap space|Java heap space" :out-of-memory]
   [#"(?:java\.lang\.)?StackOverflowError" :stack-overflow]
   [#"Tactic error: [^()\n]*budget exhausted \(\d+\)|WHNF reduction fuel exhausted|WHNF depth limit exceeded|maximum recursion depth exceeded \(maxRecDepth = \d+\)"
    :solver-budget]])

(defn- exception-cause
  "The cause the JVM class of `t` is, or nil when the class alone names none."
  [^Throwable t]
  (cond
    (instance? OutOfMemoryError t) :out-of-memory
    (instance? StackOverflowError t) :stack-overflow
    (instance? java.util.concurrent.TimeoutException t) :timeout))

(defn- cause-of
  "The cause `t` (with its ex-data `data` and its `message`) is, or nil when it
   is no resource failure: a kernel that refuses a proof is a verdict.

   A tactic error is a solver stop (`:tactic-error` is the prover's own ex-data,
   which is a resource limit or not; it is never a refusal of the theorem). A
   timeout is named by the JVM class or by the prover's own `timed out after`
   phrasing, never by the word `timeout` alone."
  [^Throwable t data message]
  (or (exception-cause t)
      (when (= :tactic-error (:kind data)) :solver-budget)
      (some (fn [[pattern cause]] (when (re-find pattern message) cause))
            text-causes)))

(defn- amount-of
  "The limit a message or ex-data names, as text: the ex-data's own `:limit`/
   `:value`, the number a budget-exhaustion message carries in parentheses, the
   milliseconds of the prover's `timed out after Nms`, or `:timeout-ms`."
  [data message]
  (or (when (contains? data :value)
        (str (some-> (:limit data) name (str "=")) (:value data)))
      (some-> (re-find budget-amount message) second)
      (some-> (re-find time-limit-amount message) second (str " ms"))
      (some-> (:timeout-ms data) str)
      "unknown"))

(defn- describe
  "The resource that ran out, the limit hit and what to raise, for `cause`."
  [cause data message]
  (case cause
    :out-of-memory
    {:resource "JVM heap"
     :limit (str "-Xmx " (quot (.maxMemory (Runtime/getRuntime)) 1048576) " MiB")
     :raise "raise -Xmx (this JVM is shared with other runs, so free heap too)"}

    :stack-overflow
    {:resource "JVM thread stack" :limit "-Xss of the checking thread"
     :raise "raise -Xss for this JVM"}

    :timeout
    {:resource "wall-clock time" :limit (amount-of data message)
     :raise "raise the timeout budget of this check"}

    :solver-budget
    {:resource "the solver's work budget" :limit (amount-of data message)
     :raise "raise the solver's work budget, or split the obligation"}))

(defn classify
  "The named resource failure `t` is, or nil when it is no resource failure:
   `{:cause :failure :resource :limit :raise :message}`. A throw that is a
   genuine kernel refusal (ill-typed proof, unknown constant) answers nil and
   is the verdict it is."
  [^Throwable t]
  (let [data (ex-data t)
        message (or (ex-message t) (str t))]
    (when-let [cause (cause-of t data message)]
      (let [{:keys [resource limit raise]} (describe cause data message)]
        (cond-> {:cause cause
                 :failure (failure-reasons cause)
                 :resource resource
                 :limit (str limit)
                 :raise raise
                 :message (str (name cause) ": " resource " exhausted at its limit ("
                               limit "); what to raise: " raise
                               "; the check did not judge the theorem")}
          (:overrun data) (assoc :overrun (:overrun data)))))))

(defn classify-message
  "The resource failure a kernel's rejection `message` names, or nil when the
   message reports no resource limit: a rejection that names a budget stop, an
   exhausted heap or a timeout IN THE PROVER'S OWN PHRASING is an error, not a
   refusal of the proof."
  [message]
  (when (string? message)
    (classify (ex-info message {}))))

(defn reason-of
  "The closed-set reason a resource failure is recorded under: the `:failure`
   it names (`:kernel-error`, `:solver-budget`, `:timeout`), or `:kernel-error`
   when it names none of the closed set."
  [failure]
  (let [r (:failure failure)]
    (if (contains? failure/reasons r) r :kernel-error)))

(defn verdict
  "The refusal value a gate answers for the resource failure `failure`:
   `:reason :artifact-resource-exhausted` with its cause, the resource, the
   limit hit and what to raise beside it. Still a refusal, never a pass."
  [failure]
  (assoc failure :reason :artifact-resource-exhausted))

(m/=> classify [:=> [:cat :any] [:maybe :map]])
(m/=> classify-message [:=> [:cat :any] [:maybe :map]])
(m/=> reason-of [:=> [:cat [:maybe :map]] :keyword])
(m/=> verdict [:=> [:cat :map] :map])
