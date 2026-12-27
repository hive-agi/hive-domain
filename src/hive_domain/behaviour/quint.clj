(ns hive-domain.behaviour.quint
  "Run the Quint tool over a behaviour file and judge what it answered.

   The functions are pure until `run-process!`, which is the single effect and
   is passed in as an argument, so the parsing and the judging are tested
   against recorded output with no tool on the machine.

   Only the TLC backend is used. TLC is the one checker that answers liveness
   under fairness; Apalache cannot, so a temporal check must never be sent to
   it (it stops to ask on stdin as well, which an unattended run cannot answer).

   Quint 0.35.0 refuses a module-level `next` (a builtin), so a composed action
   is named something else in the fixtures.

   A check's `:kind` is verified against the file before it runs. `parse` gives
   the JSON form, whose declarations are `{:kind \"def\" :name n :qualifier q}`
   with q one of `action`, `temporal`, `puredef`, `pureval`, `val` or `def`; a
   state predicate and a liveness property are both `kind \"def\"` and only the
   qualifier tells them apart. Passing a state predicate as `--temporal` is
   answered green by TLC (temporal semantics over the initial state), which is
   a green with no evidence behind it, so the qualifier has to agree with the
   kind.

   NOT checked: deadlock. quint verify on the TLC path reports a clean run for a
   model whose only action is disabled at some reachable state (fixture
   deadlock.qnt), so a deadlocking model comes out holding."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [hive-domain.behaviour :as behaviour]
            [jsonista.core :as json])
  (:import [java.lang ProcessBuilder$Redirect]
           [java.util.concurrent TimeUnit]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private backend "tlc")

(def ^:private typecheck-check
  "The pseudo-check a typecheck is judged by: it must come out clean."
  {:id :typecheck :kind :typecheck :expect :holds})

(def ^:private invariant-violation "Invariant q_inv is violated")

(def ^:private counterexample "found a counterexample")

(def ^:private stutter "Stuttering")

(def ^:private no-violation "No violation found")

(defn typecheck-command
  "argv for a typecheck of `file`."
  [quint file]
  [quint "typecheck" file])

(defn parse-command
  "argv for the JSON form of `file`, written to `out`.

   `parse` is the stage before any checking and needs no backend, so it is the
   cheap way to learn what a name really is before paying for a run."
  [quint file out]
  [quint "parse" file "--out" out])

(defn qualifier-of
  "The `qualifier` of the definition called `name` in module `main` of a parsed
   JSON document, or nil when the module or the name is not there.

   Quint 0.35.0's JSON carries a declaration as `{:kind \"def\" :name ... 
   :qualifier ...}`, where the qualifier is `action`, `temporal`, `puredef`,
   `pureval`, `val` or `def`: a state predicate and a liveness property are both
   `kind \"def\"` and only the qualifier tells them apart."
  [parsed main name]
  (let [modules (:modules parsed)
        module (some #(when (= main (:name %)) %) modules)]
    (some (fn [declaration]
            (when (and (= "def" (:kind declaration)) (= name (:name declaration)))
              (:qualifier declaration)))
          (:declarations module))))

(defn kind-problem
  "Why `check` cannot be run as its `:kind` claims, or nil when it can.

   TLC checks `--temporal` on the initial state through the temporal
   semantics, so a plain state predicate passed that way comes out green
   without ever looking at the reachable states. The kind therefore has to
   agree with what the name really is: `:temporal` needs a `temporal`
   definition, `:invariant` needs one that is neither `temporal` nor an action."
  [parsed main check]
  (let [found (or (some-> parsed (qualifier-of main (:name check))) ::missing)]
    (cond
      (= ::missing found)
      (str "module " main " declares no definition " (pr-str (:name check)))
      (and (= :temporal (:kind check)) (not= "temporal" found))
      (str (pr-str (:name check)) " is a " found ", not a temporal property")
      (and (= :invariant (:kind check))
           (or (= "temporal" found) (= "action" found)))
      (str (pr-str (:name check)) " is a " found ", not a state predicate")
      :else nil)))

(defn verify-command
  "argv for one check of `file`.

   An invariant selects `--invariant <name>`; a temporal property needs
   `--no-invariant --temporal <name>`, because the backend checks one or the
   other and a run that names neither is not a check."
  [quint file main check]
  (into [quint "verify" file "--backend" backend "--main" main]
        (case (:kind check)
          :invariant ["--invariant" (:name check)]
          :temporal ["--no-invariant" "--temporal" (:name check)]
          (throw (ex-info (str "unknown check kind " (pr-str (:kind check)))
                          {:error :hive-domain.behaviour.quint/unknown-kind
                           :kind (:kind check)})))))

(defn- exit-zero?
  [process-result]
  (zero? (or (:exit process-result) -1)))

(defn parse-verdict
  "Read one process result as a verdict on `check`.

   The exit status alone cannot decide: a refused flag name exits 1 exactly as
   a found violation does. So a violation is claimed only when the output says
   so; everything else non-zero, and a run that never finished, is an error."
  [check {:keys [exit out err wall-ms] :as process-result}]
  (let [out (or out "")
        err (or err "")
        violated? (and (= 1 exit)
                       (or (str/includes? out invariant-violation)
                           (str/includes? out stutter)
                           (str/includes? err counterexample)))
        verdict (cond
                  (nil? exit) :error
                  (:timeout? process-result) :error
                  (and (exit-zero? process-result)
                       (or (= :typecheck (:kind check))
                           (str/includes? out no-violation))) :holds
                  violated? :violated
                  :else :error)]
    {:id (:id check)
     :verdict verdict
     :wall-ms wall-ms
     :detail (str/trim (if (= verdict :error) (str err "\n" out) out))}))

(defn judge
  "`verdict` carrying `:ok?`, true only when the tool gave what `check` expects.

   An expected violation that was found is green; one that was NOT found is red,
   so a model that stops violating a property fails until the expectation is
   updated. `:error` is never green: a check that did not run is no evidence."
  [check verdict]
  (assoc verdict :ok? (and (not= :error (:verdict verdict))
                           (= (:verdict verdict) (:expect check)))))

(defn resolve-quint
  "Path of the Quint tool, searched in `env`: `HIVE_QUINT` when set, else `quint`
   on `PATH`, else nil.

   `env` is a map of environment names to values, so a caller (and a test) hands
   in the environment instead of the function reading `System/getenv` itself. A
   nil answer is reported as unavailable, never as a pass."
  ([] (resolve-quint (System/getenv)))
  ([env]
   (or (let [from-env (get env "HIVE_QUINT")]
         (when-not (str/blank? from-env) from-env))
       (let [path (get env "PATH")]
         (when-not (str/blank? path)
           (some (fn [dir]
                   (let [candidate (io/file dir "quint")]
                     (when (and (.isFile candidate) (.canExecute candidate))
                       (.getPath candidate))))
                 (str/split path (re-pattern
                                  (java.util.regex.Pattern/quote
                                   (System/getProperty "path.separator"))))))))))

(def ^:private reap-wait-ms
  "How long a killed descendant is waited for. A killed process whose parent
   never reaps it stays a zombie, and its exit is never observed."
  5000)

(defn- setsid-path
  "`setsid` on PATH, or nil. A run started under it is a process group of its
   own, so every process it starts can be killed with one signal to the group."
  []
  (some (fn [dir]
          (let [candidate (io/file dir "setsid")]
            (when (and (.isFile candidate) (.canExecute candidate))
              (.getPath candidate))))
        (str/split (or (System/getenv "PATH") "")
                   (re-pattern (java.util.regex.Pattern/quote
                                (System/getProperty "path.separator"))))))

(defn- signal-group!
  "SIGKILL to process group `pgid`, by group id, through the shell's kill.
   A group that is already empty is no error."
  [pgid]
  (try (-> (ProcessBuilder. ["/bin/sh" "-c" (str "kill -9 -" pgid " 2>/dev/null")])
           (.redirectErrorStream true)
           (.start)
           (.waitFor))
       (catch Exception _ nil)))

(defn run-process!
  "Run `argv` in `dir`, stdin closed, stdout and stderr captured, timeout enforced.

   The streams are drained on their own threads: TLC writes far more than a
   pipe buffer, so reading after the wait would deadlock the child at its
   buffer limit.

   The run is started under `setsid`, as a process group of its own whose id
   is the started process's pid, and that group is killed (kill -9 -<pgid>)
   on EVERY way out: a normal exit, a non-zero exit, a timeout and an
   exception (an interrupted caller included). quint starts TLC, Apalache or
   its evaluator as children that inherited the pipes; one that outlives
   quint keeps running and keeps the drains from reaching EOF, so the output
   would be lost and the process left behind. The signal goes to that group
   id only, never to a name, so nothing outside the run is touched.

   Where `setsid` is absent there is no group of the run's own to signal; the
   descendants are swept on a timeout instead, best effort. The timeout is
   reported by `:timeout?` and whatever was written is kept."
  [argv {:keys [dir timeout-ms] :or {dir "." timeout-ms 60000}}]
  (let [setsid (setsid-path)
        argv (if setsid (into [setsid] argv) argv)
        builder (doto (ProcessBuilder. ^java.util.List (vec argv))
                  (.directory (io/file dir))
                  (.redirectInput (ProcessBuilder$Redirect/from (io/file "/dev/null"))))
        started (System/nanoTime)
        process (.start builder)
        ;; setsid execs the command in place (the JVM's child is never a group
        ;; leader), so the group's id is the started process's pid.
        pgid (when setsid (.pid process))
        group-stopped? (volatile! false)
        stop-group! (fn []
                      (when (and pgid (not @group-stopped?))
                        (vreset! group-stopped? true)
                        (signal-group! pgid)))
        drain (fn [stream]
                (future (try (slurp stream) (catch Exception _ ""))))
        out (drain (.getInputStream process))
        err (drain (.getErrorStream process))
        descendants (fn []
                      ;; Read before anything is killed: a dead parent's handle
                      ;; reports no children.
                      (try (vec (.toArray (.descendants (.toHandle process))))
                           (catch Exception _ [])))]
    (try
      (let [finished? (.waitFor process timeout-ms TimeUnit/MILLISECONDS)]
        (if finished?
          (stop-group!)
          (let [tree (descendants)]
            (stop-group!)
            (run! #(.destroyForcibly ^java.lang.ProcessHandle %) tree)
            (.destroyForcibly process)
            (run! #(try (.get ^java.util.concurrent.CompletableFuture
                              (.onExit ^java.lang.ProcessHandle %)
                              reap-wait-ms TimeUnit/MILLISECONDS)
                        (catch java.util.concurrent.TimeoutException _ nil))
                  tree)))
        {:exit (when finished? (.exitValue process))
         :timeout? (not finished?)
         :out (deref out 10000 "")
         :err (deref err 10000 "")
         :wall-ms (long (/ (- (System/nanoTime) started) 1000000))})
      (finally
        (stop-group!)
        (when (.isAlive process) (.destroyForcibly process))))))

(def ^:private busy-port "Address already in use")

(defn- run-verify
  "Run one verify, retrying once when the checker's server port was busy.

   quint starts an Apalache server on a fixed port (8822); two JVMs racing to
   start it make the loser fail on the bind, not on the model. One bounded retry
   finds the server the winner left running instead of reporting a spurious
   error."
  [runner argv options]
  (let [result (runner argv options)]
    (if (str/includes? (str (:out result) (:err result)) busy-port)
      (runner argv options)
      result)))

(defn- check-problem
  "Why `check` cannot be run or judged, or nil when it is well formed.

   A malformed check is answered on its own — one `:error` verdict naming what
   is wrong — so it cannot throw the task out and the entry's other checks
   still run."
  [check]
  (cond
    (nil? (:id check)) "check has no :id"
    (nil? (:name check)) "check has no :name"
    (nil? (:kind check)) "check has no :kind"
    (not (contains? #{:invariant :temporal} (:kind check)))
    (str "unknown check kind " (pr-str (:kind check)))
    (nil? (:expect check)) "check has no :expect"
    :else nil))

(defn- run-check
  "Run one check through `runner` and judge it, or answer a malformed one.

   `parsed` is the JSON form of the file, or nil when it could not be read; a
   kind that disagrees with the definition is answered without running."
  [runner quint module-dir file main check parsed timeout-ms]
  (if-let [problem (or (check-problem check) (kind-problem parsed main check))]
    (judge check {:id (:id check) :verdict :error :wall-ms 0 :detail problem})
    (let [result (run-verify runner (verify-command quint file main check)
                             {:dir module-dir :timeout-ms timeout-ms})]
      (judge check (parse-verdict check result)))))

(defn read-json
  "Read JSON text as data: object keys as keywords, arrays as vectors, null as
   nil. Throws an Exception on text that is not JSON, or on a document nested
   past the parser's depth bound."
  [text]
  (json/read-value text json/keyword-keys-object-mapper))

(defn- read-parse
  "The parsed JSON form of `file`, or nil when parse refused it.

   One parse per entry, not per check: it is the cheap stage the qualifier gate
   reads. A nil here runs no check: `kind-problem` finds no definition in a nil
   document, so every check of the entry is answered as an error naming the
   missing definition (fail closed)."
  [runner quint module-dir file timeout-ms]
  (let [out (io/file (System/getProperty "java.io.tmpdir")
                     (str "quint-parse-" (System/nanoTime) ".json"))
        result (runner (parse-command quint file (.getPath out))
                       {:dir module-dir :timeout-ms timeout-ms})]
    (try
      (let [parsed (read-json (slurp out))]
        (when (zero? (or (:exit result) 1)) parsed))
      (catch Exception _ nil)
      (finally (.delete out)))))

(defn check-entry
  "Typecheck `entry`'s file, then run its checks, and sum the verdicts.

   `runner` has the signature of `run-process!`. A file that does not typecheck
   has no verdicts to give: the results are empty and the entry is not ok,
   which is different from an entry whose checks ran and disagreed.

   An entry that declares no check is also not ok: a typecheck alone says the
   file parses and types, not that the behaviour holds, and `every?` over no
   results would otherwise call it evidence."
  ([runner quint module-dir entry] (check-entry runner quint module-dir entry {}))
  ([runner quint module-dir entry {:keys [timeout-ms] :or {timeout-ms 60000}}]
   (let [file (:file entry)
         main (:main entry)
         missing (cond (nil? file) :file (nil? main) :main)
         typecheck (if missing
                     (judge typecheck-check
                            {:id :typecheck :verdict :error :wall-ms 0
                             :detail (str "entry has no " missing)})
                     (judge typecheck-check
                            (parse-verdict typecheck-check
                                           (runner (typecheck-command quint file)
                                                   {:dir module-dir :timeout-ms timeout-ms}))))
         checks (:checks entry)
         typecheck-ok? (true? (:ok? typecheck))
         parsed (when (and typecheck-ok? (seq checks))
                  (read-parse runner quint module-dir file timeout-ms))
         results (if typecheck-ok?
                   (mapv #(run-check runner quint module-dir file main % parsed timeout-ms)
                         checks)
                   [])]
     {:file file
      :main main
      :typecheck typecheck
      :results results
      :ok? (boolean
            (and typecheck-ok?
                 (seq results)
                 (every? :ok? results)))
      :detail (cond
                (not typecheck-ok?) (:detail typecheck)
                (empty? results) "no checks are declared"
                :else nil)})))

(defmethod behaviour/check-behaviour :quint
  [entry context]
  (if-let [binary (or (:quint context) (resolve-quint (or (:env context) (System/getenv))))]
    (check-entry (:runner context) binary (:module-dir context) entry)
    {:ok? false
     :verdict :unavailable
     :detail "no quint on PATH and HIVE_QUINT unset"}))
