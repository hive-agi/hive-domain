(ns hive-domain.module
  "Locate a repository's DomainSpec modules and read the specs they emit.

   A module is any directory holding a `domain-gen.edn`, so a single-module
   repository and a `modules/*` workspace are the same shape and need no
   configuration to tell apart.

   The emitted spec is READ from its source file rather than required as a
   namespace. That keeps every workspace task classpath-free: one JVM at the
   repository root sees every module without a per-module alias, and a module
   that has never been generated fails loudly instead of resolving stale."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [hive-domain.fs :as fs])
  (:import [java.io File PushbackReader]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def config-file-name "domain-gen.edn")

(def ^:private ignored-directories
  #{".git" ".cpcache" ".clj-kondo" ".lsp" "target" "node_modules" "proto"
    "src-generated" "resources"})

(defn- child-directories
  [^File dir]
  (->> (or (.listFiles dir) (make-array File 0))
       (filter #(.isDirectory ^File %))
       (remove #(str/starts-with? (.getName ^File %) "."))
       (remove #(contains? ignored-directories (.getName ^File %)))
       (sort-by #(.getName ^File %))))

(defn- collect
  [^File dir depth found]
  (let [found (cond-> found
                (.isFile (io/file dir config-file-name)) (conj dir))]
    (if (pos? depth)
      (reduce (fn [acc child] (collect child (dec depth) acc))
              found
              (child-directories dir))
      found)))

(defn describe
  "Module descriptor for a directory holding a domain-gen.edn."
  [dir]
  (let [dir (.getCanonicalFile (io/file dir))
        config (fs/read-edn-file (io/file dir config-file-name))]
    {:name (.getName dir)
     :dir dir
     :config config
     :namespace (:namespace config)}))

(defn discover
  "Every module at or under `root`, ordered by name.

   Descends at most `max-depth` directories (default 3), which covers both a
   single-module repository and a `modules/<name>` workspace without walking
   generated or vendored trees."
  ([root] (discover root 3))
  ([root max-depth]
   (->> (collect (.getCanonicalFile (io/file root)) max-depth [])
        (mapv describe)
        (sort-by :name)
        vec)))

(defn select
  "The module named `module-name`, or every module when it is nil."
  [modules module-name]
  (if module-name
    (if-let [module (first (filter #(= module-name (:name %)) modules))]
      [module]
      (throw (ex-info "Unknown module"
                      {:error :hive-domain.module/unknown
                       :module module-name
                       :known (mapv :name modules)})))
    modules))

(defn version
  "Released version from the module's VERSION file, else its :domain-version."
  [{:keys [dir config]}]
  (let [file (io/file dir "VERSION")]
    (if (.isFile file)
      (str/trim (slurp file))
      (:domain-version config))))

(defn sync-domain-version!
  "Mirror VERSION into domain-gen.edn's :domain-version and return the version.

   VERSION is the single source of truth, and the emitted spec has to carry the
   number the artifact ships under — a bump that skips this leaves
   `:domain/version` inside the spec pointing at the previous release."
  [{:keys [dir] :as module}]
  (let [target (version module)
        file (io/file dir config-file-name)
        source (slurp file)
        updated (str/replace source
                             #":domain-version\s+\"[^\"]*\""
                             (fn [_] (str ":domain-version \"" target "\"")))]
    (when (not= source updated)
      (spit file updated))
    target))

(defn output-dir
  ^File [{:keys [dir config]}]
  (io/file dir (or (:output-dir config) "src-generated")))

(defn- named-spec-file
  "The file `named`, the `:spec-file` of the module at `dir`; throws unless it is
   a relative path in a string. It may lead out of `dir`."
  ^File [dir named]
  (when-not (and (string? named) (not (.isAbsolute (io/file named))))
    (throw (ex-info (str "The :spec-file of domain-gen.edn must be a string with a path"
                         " relative to its directory, not " (pr-str named))
                    {:error :hive-domain.module/invalid-spec-file
                     :spec-file named})))
  (io/file dir named))

(defn spec-file
  "Path of the file the module's spec is read from: `:spec-file` of its
   domain-gen.edn, relative to the module's directory, for a spec written by
   hand; else the generated namespace under the output directory, where `gen`
   always writes."
  ^File [{:keys [dir config] :as module}]
  (if-let [named (:spec-file config)]
    (named-spec-file dir named)
    (io/file (output-dir module)
             (str (fs/namespace-path (:namespace config)) ".cljc"))))

(defn- missing-spec!
  "Throw that `file`, where the spec of `module` should be, is not there."
  [{:keys [config] :as module} ^File file]
  (throw (ex-info (if-let [named (:spec-file config)]
                    (str "The :spec-file of domain-gen.edn is not there: " named)
                    "Module has not been generated yet")
                  {:error :hive-domain.module/missing-spec
                   :module (:name module)
                   :file (.getPath file)})))

(defn read-spec
  "The `spec` value from a module's spec file (`spec-file`).

   Read as data, never loaded: the file holds `(def spec <edn>)`, so a spec
   written by hand is a literal map there, not a call that builds one.
   `*read-eval*` stays off: this reads data."
  [module]
  (let [^File file (spec-file module)]
    (when-not (.isFile file)
      (missing-spec! module file))
    (binding [*read-eval* false]
      (with-open [reader (PushbackReader. (io/reader file))]
        (loop []
          (let [form (read {:eof ::eof} reader)]
            (cond
              (= ::eof form)
              (throw (ex-info "Emitted module has no (def spec ..) form"
                              {:error :hive-domain.module/no-spec
                               :module (:name module)
                               :file (.getPath file)}))

              (and (seq? form) (= 'def (first form)) (= 'spec (second form)))
              (last form)

              :else (recur))))))))

(defn generated-paths
  "Every path a regeneration of `module` may write.

   `(output-dir module)` is listed whole, which already covers every generated
   namespace inside it — the spec, the ADT sibling, and the typed/recife
   siblings alike. Naming a file under it explicitly would be unreachable dead
   weight for the drift gate, so none is named here."
  [{:keys [dir config] :as module}]
  (into [(io/file dir config-file-name)
         (output-dir module)]
        (when-let [resources (get-in config [:kondo-export :resources-dir])]
          [(io/file dir resources)])))

(defn compile-options
  "Compile options `module` declares — the `:facets` it selects, when it names any."
  [{:keys [config]}]
  (select-keys config [:facets]))

(defn prove-options
  "The options of `hive-domain.proof/prove!` that `module` declares: its
   `:retry-limit`, when it names one. Throws unless that is a whole number of 0
   or more."
  [{:keys [config]}]
  (let [{:keys [retry-limit] :as options} (select-keys config [:retry-limit])]
    (when-not (or (nil? retry-limit) (nat-int? retry-limit))
      (throw (ex-info (str "The :retry-limit of domain-gen.edn must be a whole number"
                           " of 0 or more, not " (pr-str retry-limit))
                      {:error :hive-domain.module/invalid-retry-limit
                       :retry-limit retry-limit})))
    options))
