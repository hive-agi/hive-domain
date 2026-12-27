(ns hive-domain.behaviour-quint-live-test
  "The Quint checker against the real tool.

   Skipped, with one `SKIP:` line, when no quint is found: a machine without
   the tool proves nothing either way, and an unavailable tool is never
   reported as a pass."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.behaviour :as behaviour]
            [hive-domain.behaviour.quint :as quint]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private fixture-dir "test/fixtures/quint")

(def ^:private entry
  {:notation :quint
   :file "counter_behaviour.qnt"
   :main "counter"
   :checks [{:id :bounded :kind :invariant :name "bounded" :expect :holds}
            {:id :too-low :kind :invariant :name "tooLow" :expect :violated}
            {:id :settles :kind :temporal :name "settles" :expect :holds}]})

(deftest ^:integration a-real-run-agrees-with-the-recorded-answers
  (if-let [quint-binary (quint/resolve-quint)]
    (let [outcome (behaviour/check-behaviour entry
                                             {:runner quint/run-process!
                                              :quint quint-binary
                                              :module-dir fixture-dir})]
      (is (:ok? (:typecheck outcome)))
      (is (= [:holds :violated :holds] (mapv :verdict (:results outcome))))
      (is (every? :ok? (:results outcome)))
      (is (:ok? outcome))
      (testing "a check really is a sub-process, so a wall time was measured"
        (is (every? pos? (map :wall-ms (:results outcome))))))
    (println "SKIP: no quint on PATH and HIVE_QUINT unset — the live checker test did not run")))

(deftest ^:integration the-known-gap-a-deadlocking-model-still-comes-out-holding
  ;; Measured on quint 0.35.0: `verify deadlock.qnt --backend tlc --main deadlock
  ;; --invariant bounded` exits 0 with "[ok] No violation found", although the
  ;; only action is disabled at the reachable state value = 3. The behaviour task
  ;; therefore does not check deadlock; this test pins today's answer so a later
  ;; fix has to change it deliberately.
  (if-let [quint-binary (quint/resolve-quint)]
    (let [outcome (quint/check-entry quint/run-process! quint-binary fixture-dir
                                     {:file "deadlock.qnt" :main "deadlock"
                                      :checks [{:id :bounded :kind :invariant
                                                :name "bounded" :expect :holds}]})]
      (is (:ok? outcome))
      (is (= [:holds] (mapv :verdict (:results outcome))))
      (testing "and the output reports no deadlock (only the module name says so)"
        (is (not (str/includes? (:detail (first (:results outcome))) "Deadlock")))))
    (println "SKIP: no quint on PATH; the deadlock limit was not measured")))

(deftest ^:integration a-real-run-refuses-a-kind-that-disagrees
  (if-let [quint-binary (quint/resolve-quint)]
    (let [outcome (quint/check-entry quint/run-process! quint-binary fixture-dir
                                     {:file "counter_behaviour.qnt" :main "counter"
                                      :checks [{:id :wrong :kind :temporal
                                                :name "tooLow" :expect :holds}]})]
      (is (= :error (:verdict (first (:results outcome)))))
      (is (str/includes? (:detail (first (:results outcome))) "not a temporal property")))
    (println "SKIP: no quint on PATH; the mismatch case was not measured")))

(deftest ^:integration a-real-run-catches-a-type-error-before-any-check
  (if-let [quint-binary (quint/resolve-quint)]
    (let [outcome (behaviour/check-behaviour
                   (assoc entry :file "type_error.qnt")
                   {:runner quint/run-process!
                    :quint quint-binary
                    :module-dir fixture-dir})]
      (is (= :error (get-in outcome [:typecheck :verdict])))
      (is (empty? (:results outcome)))
      (is (false? (:ok? outcome))))
    (println "SKIP: no quint on PATH and HIVE_QUINT unset — the live typecheck test did not run")))

(defn- read-proc
  "Text of `/proc/<pid>/stat`, or nil when the process is gone. Read as bytes:
   `slurp` of a procfs file can fail with \"Invalid argument\"."
  [pid]
  (try (String. (java.nio.file.Files/readAllBytes
                 (java.nio.file.Paths/get (str "/proc/" pid "/stat")
                                          (make-array String 0))))
       (catch java.io.IOException _ nil)))

(defn- zombie?
  "True when `pid` has exited and only waits to be reaped."
  [pid]
  (boolean
   (when-let [text (read-proc pid)]
     (= "Z" (second (re-find #"\) (\S)" text))))))

(defn- alive?
  [pid]
  (let [optional (java.lang.ProcessHandle/of pid)
        ^java.lang.ProcessHandle handle (when (.isPresent optional) (.get optional))]
    (and handle (.isAlive handle) (not (zombie? pid)))))

(deftest ^:integration run-process-enforces-its-timeout-and-kills-the-descendants
  (let [{:keys [exit timeout?]} (quint/run-process! ["sleep" "30"] {:timeout-ms 400})]
    (is (nil? exit))
    (is (true? timeout?)))
  (testing "a grandchild holding the pipes is killed too, so the call returns
            with the partial output instead of blocking on the open pipe"
    (let [{:keys [timeout? out]} (quint/run-process!
                                  ["sh" "-c"
                                   "echo started; sh -c 'sleep 30' & child=$!; echo $child; wait $child"]
                                  {:timeout-ms 700})
          child (some->> (str/split-lines out)
                         (some #(when (re-matches #"\d+" %) (Long/parseLong %))))]
      (is (true? timeout?))
      (is (str/includes? out "started"))
      (is (some? child))
      (testing "and nothing is left running afterwards"
        (is (not (alive? child))))))
  (when-not (quint/resolve-quint)
    (println "SKIP: no quint on PATH; run-process! itself needs none")))

(defn- stat-fields
  "The fields of `/proc/<pid>/stat` after the command name, or nil when the
   process is gone: [state ppid pgrp ...]."
  [pid]
  (when-let [text (read-proc pid)]
    (some-> (re-find #"\) (.*)$" (str/trim text)) second (str/split #" "))))

(defn- live-members
  "Pids of the processes of group `pgid` that still run (zombies excluded)."
  [pgid]
  (->> (.listFiles (java.io.File. "/proc"))
       (keep #(when (re-matches #"\d+" (.getName ^java.io.File %))
                (Long/parseLong (.getName ^java.io.File %))))
       (filter (fn [pid]
                 (let [[state _ pgrp] (stat-fields pid)]
                   (and pgrp (= (str pgid) pgrp) (not= "Z" state)))))
       vec))

(defn- group-file
  "A fresh path the test script writes `<pid> <pgrp>` of itself into."
  []
  (doto (java.io.File/createTempFile "run-process-group-" ".txt") (.delete)))

(defn- own-group
  "The process group the script reported, but only when it is a group of its
   own (pgrp = its pid): the run's group, never the test JVM's."
  [^java.io.File file]
  (when (.exists file)
    (let [[pid pgrp] (str/split (str/trim (slurp file)) #"\s+")]
      (when (and (seq pid) (= pid pgrp)) (Long/parseLong pid)))))

(defn- stop-own-group!
  "Teardown of what the test started: SIGKILL to the run's own process group,
   by group id, and only when that group is the run's own."
  [^java.io.File file]
  (when-let [pgid (own-group file)]
    (when (seq (live-members pgid))
      (-> (ProcessBuilder. ["kill" "-9" "--" (str "-" pgid)]) (.start) (.waitFor))))
  (.delete file))

(defn- await-empty
  "Members of group `pgid` still running after waiting up to `ms` for them."
  [pgid ms]
  (let [deadline (+ (System/currentTimeMillis) ms)]
    (loop []
      (let [members (live-members pgid)]
        (if (or (empty? members) (> (System/currentTimeMillis) deadline))
          members
          (do (Thread/sleep 50) (recur)))))))

(defn- group-script
  "sh text that writes `<pid> <pgrp>` of itself to `file`, starts a child that
   sleeps (its streams redirected by `child-io`), then runs `tail`."
  [^java.io.File file child-io tail]
  (str "echo $$ $(cut -d' ' -f5 /proc/$$/stat) > " (.getPath file) "; "
       "sleep 30 " child-io " & echo child $!; " tail))

(deftest ^:integration run-process-leaves-no-member-of-its-group-on-a-normal-exit
  (testing "a child that let go of the pipes outlives its parent's exit unless
            the group is stopped, on a zero and on a non-zero exit alike"
    (doseq [[label tail exit-code] [["exit 0" "exit 0" 0] ["exit 3" "exit 3" 3]]]
      (let [file (group-file)]
        (try
          (let [{:keys [exit timeout?]}
                (quint/run-process! ["sh" "-c" (group-script file "</dev/null >/dev/null 2>&1" tail)]
                                    {:timeout-ms 20000})
                pgid (own-group file)]
            (is (false? timeout?) label)
            (is (= exit-code exit) label)
            (is (some? pgid) (str label ": the run is a process group of its own"))
            (is (empty? (some-> pgid (await-empty 2000)))
                (str label ": no member of the run's group is alive afterwards")))
          (finally (stop-own-group! file)))))))

(deftest ^:integration run-process-returns-with-the-output-when-a-child-holds-the-pipes
  (testing "a child still holding stdout after its parent exited neither keeps
            the call waiting on the drain nor costs the output"
    (let [file (group-file)]
      (try
        (let [{:keys [exit out wall-ms]}
              (quint/run-process! ["sh" "-c" (group-script file "" "echo done; exit 0")]
                                  {:timeout-ms 20000})
              pgid (own-group file)]
          (is (zero? exit))
          (is (str/includes? out "done"))
          (is (re-find #"child \d+" out))
          (is (< wall-ms 5000) "the call did not wait out the drain")
          (is (some? pgid))
          (is (empty? (some-> pgid (await-empty 2000)))))
        (finally (stop-own-group! file))))))

(deftest ^:integration run-process-stops-its-group-when-the-caller-is-interrupted
  (let [file (group-file)]
    (try
      (let [call (future (quint/run-process! ["sh" "-c" (group-script file "</dev/null >/dev/null 2>&1" "sleep 30")]
                                             {:timeout-ms 20000}))
            deadline (+ (System/currentTimeMillis) 5000)]
        (while (and (nil? (own-group file)) (< (System/currentTimeMillis) deadline))
          (Thread/sleep 20))
        (let [pgid (own-group file)]
          (is (some? pgid))
          (future-cancel call)
          (is (empty? (some-> pgid (await-empty 3000)))
              "the exception path stops the group too")))
      (finally (stop-own-group! file)))))

(deftest ^:integration run-process-captures-a-large-stream-without-deadlocking
  (let [{:keys [exit out]} (quint/run-process! ["sh" "-c" "seq 1 20000"] {:timeout-ms 30000})]
    (is (zero? exit))
    (is (re-find #"20000" out)))
  (when-not (quint/resolve-quint)
    (println "SKIP: no quint on PATH; run-process! itself needs none")))
