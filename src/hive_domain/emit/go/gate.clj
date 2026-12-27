(ns hive-domain.emit.go.gate
  "The Go gate, two steps over the rendered files before `emit!` writes them:
   1. `:gate` parse, gofmt-check and type-check with the Go toolchain's own
      standard library (resource hive_domain/emit/go/gate/main.go);
   2. `:test` run the generated test (`go test -count=1`) in a module of its
      own, so a package whose replay disagrees with the model is refused.

   A separate stratum because it is an effect (temporary directories and `go`
   subprocesses); `render` stays pure. It ANSWERS, never passes silently and
   never blocks: no `go` is :go/gate-unavailable, a step that fails is
   :go/gate-refused with its `:step` and lines, and a step past
   `*timeout-ms*` is :go/gate-timeout, its process group killed (the repo's
   `hive-domain.behaviour.quint/run-process!`)."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [hive-domain.behaviour.quint :as quint]
            [hive-domain.emit.go.types :refer [refuse!]]
            [hive-domain.emit.go.names :as names]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def gate-resource "hive_domain/emit/go/gate/main.go")

(defn- temp-dir [prefix]
  (.toFile (java.nio.file.Files/createTempDirectory
            prefix (make-array java.nio.file.attribute.FileAttribute 0))))

(defn- delete-tree! [dir]
  (doseq [f (reverse (file-seq dir))] (io/delete-file f true)))

(defn- write-files! [dir files]
  (doseq [[file-name text] files] (spit (io/file dir file-name) text))
  dir)

(def ^:dynamic *go*
  "The `go` executable the gate runs: a path, or nil to take `go` on PATH."
  nil)

(def ^:dynamic *timeout-ms*
  "The bound of each gate step, in milliseconds: the gate ANSWERS within it
   (past it, :go/gate-timeout and the step's process group is killed), so a
   hung toolchain never blocks `emit!`."
  120000)

(defn- go-binary
  "`*go*`, else `go` on PATH, else nil."
  []
  (or *go*
      (some (fn [dir]
              (let [candidate (io/file dir "go")]
                (when (and (.isFile candidate) (.canExecute candidate))
                  (.getPath candidate))))
            (str/split (or (System/getenv "PATH") "")
                       (re-pattern (java.util.regex.Pattern/quote java.io.File/pathSeparator))))))

(defn- run-step!
  "`{:exit :out :err :timeout?}` of `go` with `args` in `dir`, bounded by
   `*timeout-ms*`; refuses :go/gate-unavailable when there is no `go`."
  [step package args dir]
  (let [go (go-binary)]
    (when-not go (refuse! :go/gate-unavailable {:package package :step step}))
    (try (quint/run-process! (into [go] args) {:dir (str dir) :timeout-ms *timeout-ms*})
         (catch java.io.IOException e
           (refuse! :go/gate-unavailable {:package package :step step :message (ex-message e)})))))

(defn- answer!
  "The trimmed output of a passed `step`, or its refusal."
  [step package {:keys [exit out err timeout?]}]
  (cond
    timeout? (refuse! :go/gate-timeout {:package package :step step :timeout-ms *timeout-ms*})
    (zero? exit) (str/trim out)
    :else (refuse! :go/gate-refused
                   {:package package :step step
                    :lines (vec (remove str/blank? (str/split-lines (str out err))))})))

(defn- gate-step!
  "Step 1: parse, gofmt and type-check the package in `package-dir`."
  [package package-dir]
  (let [gate-dir (temp-dir "hive-domain-go-gate")]
    (try
      (spit (io/file gate-dir "main.go") (slurp (io/resource gate-resource)))
      (answer! :gate package (run-step! :gate package ["run" "main.go" (str package-dir)] gate-dir))
      (finally (delete-tree! gate-dir)))))

(defn module-path
  "The module path the test step gives `package`: under a dotted first
   element, so it can never equal a standard-library import path (a bare
   `sync` or `fmt` module is \"ambiguous import\" with the standard library).
   `.invalid` is a reserved top-level domain: nothing real lives there."
  [package]
  (str "hive-domain.gate.invalid/" package))

(defn- test-step!
  "Step 2: run the generated test of the package in `package-dir`, as a
   module of its own (go 1.21: the builtin min and max). No network: the
   package imports the standard library only."
  [package package-dir]
  (spit (io/file package-dir "go.mod") (str "module " (module-path package) "\n\ngo 1.21\n"))
  (answer! :test package (run-step! :test package ["test" "-count=1" "."] package-dir))
  "go test ok")

(defn check!
  "Gate the rendered `files` `{name text}` of Go package `package`: the gate
   step, then the test step. Answers `\"<gate OK line>; go test ok\"`, or
   refuses :go/gate-refused (with `:step` and `:lines`), :go/gate-timeout or
   :go/gate-unavailable. Package `main` is refused by name, :go/package-main,
   before any directory is made or any process runs."
  [package files]
  (when (names/command-package? package)
    (refuse! :go/package-main {:package package}))
  (let [dir (temp-dir "hive-domain-go-package")]
    (try
      (let [ok (gate-step! package (write-files! dir files))]
        (str ok "; " (test-step! package dir)))
      (finally (delete-tree! dir)))))
