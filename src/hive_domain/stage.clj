(ns hive-domain.stage
  "The stages of a prove run, each under a wall-clock bound.

   A stage past its bound neither hangs the run nor disappears from it: `run`
   throws an OVERRUN, an error that names, as data, the stage, its limit, how
   long it ran and the heap in use. `hive-domain.resource` reads that error as
   the resource stop `:timeout`, so an obligation whose stage overran is open,
   never proven and never refuted.

   The bound is hive-weave's: the stage runs on its own thread, and at the
   limit its cancel token flips and the thread is interrupted. Neither stops
   work that looks at neither, so `run` then waits up to `:grace` for the
   thread to end, and the overrun says in `:stopped?` whether it did. Work that
   loops for long polls `check-cancelled!`."
  (:require [hive-dsl.result :as r]
            [hive-weave.guarded :as guarded]
            [hive-weave.safe :as safe]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def default-limits
  "Milliseconds per stage.

     :compile      the DomainSpec into its artifact, obligations included
     :lower        one obligation into theorem arguments
     :prove        one theorem through the kernel
     :encode       one proven theorem into its stored artifact
     :verify       one stored artifact re-checked by the kernel
     :model-check  one model-checker run of one machine
     :mutants      the guard mutants of one machine
     :bundle       the evidence bundle's assembly
     :run          all obligations of one artifact together: past it the
                   obligations not yet attempted are answered as overruns
     :grace        the wait for a cancelled stage to end"
  {:compile 300000
   :lower 60000
   :prove 120000
   :encode 60000
   :verify 120000
   :model-check 900000
   :mutants 600000
   :bundle 300000
   :run 3600000
   :grace 5000})

(def Limits
  "Overrides of `default-limits`: any of its keys, in milliseconds."
  (into [:map {:closed true}]
        (map (fn [stage] [stage {:optional true} pos-int?]))
        (sort (keys default-limits))))

(defn limits
  "`default-limits` with `overrides`. Throws on a stage nobody runs and on a
   limit that is no positive integer: a misspelled bound would bound nothing."
  [overrides]
  (when-not (m/validate Limits (or overrides {}))
    (throw (ex-info "Unusable stage limits"
                    {:error :hive-domain.stage/invalid-limits
                     :limits overrides
                     :stages (vec (sort (keys default-limits)))})))
  (merge default-limits overrides))

(defn now
  "A reading of the monotonic clock, for `elapsed-ms`."
  []
  (System/nanoTime))

(defn elapsed-ms
  "Whole milliseconds since the `now` reading `started`."
  [started]
  (quot (- (System/nanoTime) started) 1000000))

(defn- heap-mb
  []
  (let [runtime (Runtime/getRuntime)]
    (quot (- (.totalMemory runtime) (.freeMemory runtime)) 1048576)))

(defn overrun
  "The error of a stage past its bound. `report` is
   `{:stage :limit-ms :elapsed-ms}` and whatever else names the stop; the heap
   in use is added. The message is phrased as `hive-domain.resource` reads a
   timeout."
  [{:keys [stage limit-ms] :as report}]
  (ex-info (format "stage %s timed out after %d ms" (name stage) limit-ms)
           {:overrun (assoc report :heap-mb (heap-mb))}))

(defn overrun-of
  "The report `overrun` was given, when `error` is one; else nil."
  [error]
  (:overrun (ex-data error)))

(defn check-cancelled!
  "Throws inside a stage whose bound has passed: what a long loop polls."
  []
  (safe/check-cancel!))

(defn gate
  "State shared by stages that must not overlap, for `run`'s `:gate`. A checker
   that keeps process-wide state cannot run while an earlier run of it, past
   its bound, is still going."
  []
  (atom nil))

(defn- refuse-while-running
  "Throws an overrun when the stage last abandoned through `gate` still runs."
  [gate report]
  (when-let [abandoned (some-> gate deref)]
    (when-not (realized? abandoned)
      (throw (overrun (assoc report :elapsed-ms 0 :stopped? false :blocked? true))))))

(defn- stop-report
  "`report` with how a cancelled stage ended, `stopped` waited for `:grace`."
  [{:keys [gate limits]} report started stopped]
  (let [stopped? (deref stopped (:grace limits) false)]
    (when (and gate (not stopped?)) (reset! gate stopped))
    (assoc report :elapsed-ms (elapsed-ms started) :stopped? stopped?)))

(defn- within
  "The value of `f` within the bound `report` names, else an `overrun` thrown."
  [{:keys [gate] :as plan} {:keys [stage limit-ms] :as report} f]
  (refuse-while-running gate report)
  (let [started (now)
        stopped (promise)
        answer (guarded/guarded-future-call
                {:timeout-ms limit-ms :name (str "stage " (name stage))}
                (fn []
                  (try {:value (f)}
                       (catch Throwable t {:thrown t})
                       (finally (deliver stopped true)))))]
    (when-not (r/ok? answer)
      (throw (overrun (stop-report plan report started stopped))))
    (let [{:keys [value thrown]} (:ok answer)]
      (if thrown (throw thrown) value))))

(defn run
  "The value of the thunk `f`, run as `stage` for at most its limit. What `f`
   throws is thrown as itself; past the limit an `overrun` is thrown.

   `plan` is what the stages of one run share:

     :limits      a whole `limits` map (default `default-limits`)
     :subject     what the stage is about, merged into the overrun's report
     :on-overrun  called with the report of an overrun before it is thrown
     :gate        see `gate`: refuses to start while an abandoned stage of the
                  same gate still runs; that overrun says `:blocked? true`"
  [{:keys [limits subject on-overrun] :as plan} stage f]
  (let [limits (or limits default-limits)]
    (try
      (within (assoc plan :limits limits)
              (assoc subject :stage stage :limit-ms (stage limits))
              f)
      (catch clojure.lang.ExceptionInfo error
        (when on-overrun (some-> (overrun-of error) on-overrun))
        (throw error)))))

(defn bounded
  "`f` as a function whose every call runs as `stage` of `plan` (see `run`)."
  [plan stage f]
  (fn [& args] (run plan stage #(apply f args))))

(m/=> limits [:=> [:cat [:maybe :map]] :map])
(m/=> elapsed-ms [:=> [:cat :int] :int])
(m/=> overrun-of [:=> [:cat :any] [:maybe :map]])
