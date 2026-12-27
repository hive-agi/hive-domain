(ns hive-domain.emit.web.host
  "Where the gate of a language runs its tools: a directory of its own for each
   run, programs looked up before they are started, and a bound on every process.

   One place, so that every gate answers the same way. A program that is not there
   is `gate-unavailable` and a run past `*timeout-ms*` is `gate-timeout`, both in
   the language of the emitter that asked. What a program printed is for the gate
   to judge."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [hive-domain.behaviour.quint :as quint]
            [hive-domain.emit.web.port :as port]
            [hive-domain.fs :as fs])
  (:import [java.io File IOException]
           [java.nio.file Files Path]
           [java.nio.file.attribute FileAttribute]
           [java.util StringTokenizer]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:dynamic *programs*
  "`{program path}` for the programs not to be taken from PATH."
  {})

(def ^:dynamic *timeout-ms*
  "The bound of each process, in milliseconds."
  120000)

(def ^:dynamic *root*
  "The directory each run makes its own directory in: a path, or nil for the
   temporary directory of the JVM."
  nil)

(defn- on-path
  "The files called `program` in the directories of PATH, in order."
  [program]
  (map #(io/file % program)
       (enumeration-seq (StringTokenizer. (or (System/getenv "PATH") "") File/pathSeparator))))

(defn program-path
  "The path of `program`, or nil. Looked up here because a process runs under
   setsid, which reports a missing program as an exit code."
  [program]
  (some (fn [^File candidate]
          (when (and (.isFile candidate) (.canExecute candidate))
            (.getAbsolutePath candidate)))
        (if-let [chosen (get *programs* program)]
          [(io/file chosen)]
          (on-path program))))

(defn program!
  "The path of `program`, or the refusal `gate-unavailable` that names it."
  [emitter-id program]
  (or (program-path program)
      (port/refuse! emitter-id (port/reason emitter-id "gate-unavailable") {:program program})))

(defn- new-directory!
  "A directory no other run has. Its path is absolute: a program started inside it
   would read a relative one from there."
  []
  (let [prefix "hive-domain-gate"
        attributes (make-array FileAttribute 0)
        ^Path created (if *root*
                        (Files/createTempDirectory (.toPath (io/file *root*)) prefix attributes)
                        (Files/createTempDirectory prefix attributes))]
    (.toFile (.toAbsolutePath created))))

(defn with-directory
  "Call `f` with a new directory that holds `files`, `{path text}`, and answer what
   `f` answers. The directory is gone when this returns or throws."
  [files f]
  (let [dir (new-directory!)]
    (try
      (doseq [[path text] files] (fs/write-text! (io/file dir path) text))
      (f dir)
      (finally (run! #(io/delete-file % true) (reverse (file-seq dir)))))))

(defn output-lines
  "The lines a program printed that are not blank, what went to its error stream
   last."
  [{:keys [out err]}]
  (into [] (comp (mapcat str/split-lines) (remove str/blank?)) [(str out) (str err)]))

(defn run-program!
  "Run `argv` in `dir` and answer `{:exit n :out text :err text}`. Refuses as
   `gate-timeout`, the process group killed, or as `gate-unavailable`, each with
   `context`."
  [emitter-id argv dir context]
  (let [{:keys [timeout?] :as answer}
        (try (quint/run-process! argv {:dir (str dir) :timeout-ms *timeout-ms*})
             (catch IOException e
               (port/refuse! emitter-id (port/reason emitter-id "gate-unavailable")
                             (assoc context :message (ex-message e)))))]
    (if timeout?
      (port/refuse! emitter-id (port/reason emitter-id "gate-timeout")
                    (assoc context :timeout-ms *timeout-ms*))
      answer)))
