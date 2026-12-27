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

(defn spec-file
  "Path the module's generated DomainSpec namespace is written to."
  ^File [{:keys [config] :as module}]
  (io/file (output-dir module)
           (str (fs/namespace-path (:namespace config)) ".cljc")))

(defn read-spec
  "The `spec` value from a module's emitted namespace file.

   Read as data, never loaded — the emitted file is `(ns X)` followed by
   `(def spec <edn>)`. `*read-eval*` stays off: this reads generated data."
  [module]
  (let [^File file (spec-file module)]
    (when-not (.isFile file)
      (throw (ex-info "Module has not been generated yet"
                      {:error :hive-domain.module/missing-spec
                       :module (:name module)
                       :file (.getPath file)})))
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
