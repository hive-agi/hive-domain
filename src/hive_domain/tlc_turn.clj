(ns hive-domain.tlc-turn
  "One TLC run at a time in this process.

   TLC keeps its state in static fields, and recife keeps the error of a run in
   one file. A run that is interrupted answers while its worker threads still
   go on: they do not look at the interrupt. The next run then shares both with
   them and can lose its verdict. So a run has ended when no thread executes
   TLC code any more, and until then no other one starts. A run of our own is
   told to end. One that the application started itself before it is not: it is
   waited for, and when it goes on, our run does not start. One that it starts
   while ours runs cannot be told from ours: TLC knows one checker, the last one.
   So it is told to end with ours."
  (:require [clojure.string :as str]
            [malli.core :as m])
  (:import [java.util.concurrent Semaphore TimeUnit]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private waits
  "Milliseconds: `:turn` for another run to give way, `:end` for the threads of
   a run to end once they are told to. `:end` is below the default `:grace` of
   `hive-domain.stage`, so a stage knows whether its run has ended."
  {:turn 60000 :end 4000})

(def busy
  "The answer of a check that could not start: no verdict, never a pass."
  {:status :skip :details {:reason :tlc-busy}})

(defn- in-tlc?
  [stack]
  (some (fn [^StackTraceElement frame] (str/starts-with? (.getClassName frame) "tlc2."))
        stack))

(defn- tlc-threads
  "The threads other than the current one that execute TLC code, as a set."
  []
  (into #{}
        (keep (fn [[thread stack]]
                (when (and (not (identical? thread (Thread/currentThread))) (in-tlc? stack))
                  thread)))
        (Thread/getAllStackTraces)))

(defn running?
  "True when a thread other than the current one executes TLC code."
  []
  (boolean (seq (tlc-threads))))

(defn- stop-checker!
  "Tell the workers of TLC's current checker to take no further state. Found by
   name, because TLC is no dependency. A checker that cannot be told is left to
   end by itself."
  []
  (try
    (let [globals (Class/forName "tlc2.TLCGlobals" false (clojure.lang.RT/baseLoader))
          checker (.get (.getField globals "mainChecker") nil)]
      (when checker
        (.invoke (.getMethod (class checker) "stop" (make-array Class 0))
                 checker (object-array 0))))
    (catch java.lang.ReflectiveOperationException _ nil)))

(defn- going-on
  "The TLC threads that go on after a wait of `wait-ms` at most for all to end,
   empty when all have. They are told to end while one of them is `ours?`. An
   interrupt does not cut the wait short; it is kept for the caller."
  [{:keys [threads stop!]} wait-ms ours?]
  (let [deadline (+ (System/nanoTime) (* 1000000 wait-ms))]
    (loop [interrupted? false]
      (let [found (threads)]
        (if (and (seq found) (neg? (- (System/nanoTime) deadline)))
          (do (when (some ours? found) (stop!))
              (recur (or (try (Thread/sleep 20) false
                              (catch InterruptedException _ true))
                         interrupted?)))
          (do (when interrupted? (.interrupt (Thread/currentThread)))
              found))))))

(defonce ^:private turn (Semaphore. 1 true))

(defonce ^{:private true
           :doc "The threads of the last run that had not ended when it answered."}
  left-over (atom #{}))

(defn alone
  "The value of the thunk `run`, a TLC run, while no other one goes on in this
   process; else `busy`, without calling it. It returns, or throws what `run`
   throws, after the threads of the run have ended or had their time to. A run
   that goes on before it and did not start here, such as one of the application,
   is waited for but not told to stop."
  ([run] (alone {} run))
  ([{:keys [threads stop!] waiting :waits} run]
   (let [{turn-ms :turn end-ms :end} (merge waits waiting)
         tlc {:threads (or threads tlc-threads) :stop! (or stop! stop-checker!)}]
     (if (.tryAcquire ^Semaphore turn turn-ms TimeUnit/MILLISECONDS)
       (try
         (if (empty? (going-on tlc end-ms @left-over))
           (try (run)
                (finally (reset! left-over (going-on tlc end-ms (constantly true)))))
           busy)
         (finally (.release ^Semaphore turn)))
       busy))))

(m/=> running? [:=> [:cat] :boolean])
(m/=> alone [:function
             [:=> [:cat fn?] :any]
             [:=> [:cat :map fn?] :any]])
