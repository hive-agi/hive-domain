(ns hive-domain.emit.protocols.protoc
  "Stratum 4 -- the real `IProtocRunner`: protoc with the protoc-gen-clojure
   plugin (Protojure's code generator), as a subprocess.

   The plugin is OPTIONAL and external: hive-domain never depends on it, and
   the `:protojure` backend renders its ports without it. What the plugin adds
   is the wire half Protojure owns -- message records with `pb->X` / `new-X`
   serdes, and the per-service server and client namespaces -- which a
   repository that speaks gRPC needs and hive-domain does not generate.

   Strata (CPPB): `command` is pure (an invocation map to an argv), `diagnose`
   is pure (a failed run to the named gaps behind it), and `ShellRunner` is the
   only thing that starts a process. The gaps are named because the upstream
   plugin is behind protoc: a failure that is the plugin's known limit must
   not read as a defect of the proto."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [hive-domain.emit.protocols.port :as port]
            [malli.core :as m])
  (:import [java.io File]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def default-plugin
  "The plugin a run uses when none is named, found on PATH by protoc."
  "protoc-gen-clojure")

(def default-modes
  "What the plugin is asked to generate beside the messages."
  ["grpc-client" "grpc-server"])

(def known-gaps
  "Gap id -> the stderr fragment that identifies it and what it means.

   A CLOSED table: each row is a limit of the upstream generator that was
   measured, not guessed. `:proto3-optional` is protoc-gen-clojure 2.1.2
   refusing any proto3 file that declares an `optional` field, because the
   plugin does not announce FEATURE_PROTO3_OPTIONAL."
  {:proto3-optional
   {:match "hasn't been updated to support optional fields in proto3"
    :doc "the plugin does not support proto3 `optional` fields"}
   :plugin-missing
   {:match "program not found or is not executable"
    :doc "the plugin is not installed or not on PATH"}})

(defn diagnose
  "The set of `known-gaps` ids the stderr text `err` shows, empty when none."
  [err]
  (into (sorted-set)
        (keep (fn [[gap {:keys [match]}]]
                (when (str/includes? (str err) match) gap)))
        known-gaps))

(defn command
  "The protoc argv for the invocation map `opts`. Pure.

   `opts`: `:proto-paths` and `:files` (REQUIRED), `:out` (the directory the
   plugin writes into, default `.`), `:plugin` (a bare name protoc finds on
   PATH, or a path, which is passed as `--plugin`), `:modes` (default
   `default-modes`) and `:protoc` (default `protoc`)."
  [{:keys [proto-paths files out plugin modes protoc]}]
  (let [plugin (or plugin default-plugin)
        modes (or modes default-modes)]
    (when (empty? proto-paths)
      (throw (ex-info "At least one :proto-paths entry is required"
                      {:error :hive-domain.emit.protocols/no-proto-path})))
    (when (empty? files)
      (throw (ex-info "At least one :files entry is required"
                      {:error :hive-domain.emit.protocols/no-files})))
    (vec (concat [(or protoc "protoc")]
                 (when (str/includes? plugin "/")
                   [(str "--plugin=protoc-gen-clojure=" plugin)])
                 (map #(str "--proto_path=" %) proto-paths)
                 [(str "--clojure_out="
                       (when (seq modes) (str (str/join "," modes) ":"))
                       (or out "."))]
                 files))))

(defn- generated-files
  "Every file under `out`, as sorted paths relative to it."
  [^File out]
  (let [root (.toPath (.getCanonicalFile out))]
    (->> (file-seq out)
         (filter #(.isFile ^File %))
         (map #(str (.relativize root (.toPath (.getCanonicalFile ^File %)))))
         sort
         vec)))

(defn- drain
  [stream]
  (with-open [reader (io/reader stream)]
    (slurp reader)))

(defn- warning-line?
  "True for the JVM warnings the plugin's launcher prints on a modern JDK,
   which are noise about the plugin's runtime and not about the run."
  [line]
  (str/starts-with? line "WARNING:"))

(defn- quiet
  [text]
  (->> (str/split-lines (str text))
       (remove warning-line?)
       (str/join "\n")))

(defrecord ShellRunner [dir]
  port/IProtocRunner
  (run-protoc [_ opts]
    (let [argv (command opts)
          target (io/file (or (:out opts) "."))
          out (if (.isAbsolute target) target (io/file (or dir ".") (str target)))
          _ (.mkdirs out)
          builder (doto (ProcessBuilder. ^java.util.List argv)
                    (.directory (io/file (or dir "."))))
          process (.start builder)
          ;; stderr is drained on its own thread: the plugin writes enough
          ;; to it to fill the pipe before stdout closes.
          err (future (drain (.getErrorStream process)))
          stdout (drain (.getInputStream process))
          exit (.waitFor process)
          stderr (quiet @err)]
      {:exit exit
       :out stdout
       :err stderr
       :command argv
       :gaps (if (zero? exit) (sorted-set) (diagnose stderr))
       :files (if (zero? exit) (generated-files out) [])})))

(defn shell-runner
  "The runner that starts protoc in `dir` (default the current directory),
   against which `:proto-paths`, `:files` and `:out` are resolved."
  ([] (shell-runner nil))
  ([dir] (->ShellRunner dir)))

(defn explain
  "One line a person can act on for a failed run `result`, else nil."
  [{:keys [exit gaps err]}]
  (when-not (zero? exit)
    (if (seq gaps)
      (str/join "; " (map #(get-in known-gaps [% :doc]) gaps))
      (or (first (remove str/blank? (str/split-lines (str err))))
          (str "protoc exited " exit)))))

(m/=> diagnose [:=> [:cat :any] [:set :keyword]])
(m/=> command [:=> [:cat :map] [:vector :string]])
(m/=> explain [:=> [:cat :map] [:maybe :string]])
