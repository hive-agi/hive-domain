(ns hive-domain.core-only
  "The proof that the core loads with no Malli on the classpath.

   Run as `clojure -M:core-only`, an alias that REPLACES the classpath: the
   only dependency is Clojure itself, so Malli, hive-spi and every other
   library are absent unless something pulls them in transitively.

   It fails rather than passes when the proof would be vacuous: Malli is
   reachable anyway, or there was nothing to load. Every namespace under
   `src/hive_domain/core/` is loaded — a `hive-domain.core.*` namespace may not
   be left out — and so is `hive-domain.adapter.malli`, the lowering half of the
   adapter, which must stay library-free. `hive-domain.adapter.malli.check`
   requires Malli by design and is what the alias excludes.

   No test library: the run is a script, and its exit code is the verdict."
  (:require [clojure.java.io :as io]
            [clojure.string :as str])
  (:import [java.io File]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private root "src/hive_domain/core")

(def ^:private sources
  "Extensions of the files the run loads."
  #{".clj" ".cljc"})

(def ^:private explicit
  "Namespaces named here rather than by a file under `root`."
  ["hive-domain.adapter.malli"])

(defn- source-file?
  [^File file]
  (and (.isFile file)
       (some #(str/ends-with? (.getName file) %) sources)))

(defn- namespace-of
  "The namespace the source path `path` (relative to the classpath root)
   declares."
  [path]
  (-> path
      (str/replace #"^src/" "")
      (str/replace #"\.cljc?$" "")
      (str/replace #"/" ".")
      (str/replace #"_" "-")))

(defn- core-namespaces
  "Every namespace declared under `root`, sorted, in path order."
  []
  (->> (file-seq (io/file root))
       (filter source-file?)
       (map #(.getPath ^File %))
       (map namespace-of)
       (into (sorted-set))))

(defn- namespaces
  "The namespaces the run loads: the core ones and the explicit ones."
  []
  (into (vec (core-namespaces)) explicit))

(defn- malli-present?
  []
  (some? (io/resource "malli/core.cljc")))

(defn- load-one
  "`[:ok ns]` when `ns` loads, else `[:fail ns message]`."
  [ns]
  (try
    (require (symbol ns))
    [:ok ns]
    (catch Throwable e
      [:fail ns (or (ex-message e) (str (class e)))])))

(defn- report
  [[status ns message]]
  (if (= :ok status)
    (println (str "OK " ns))
    (println (str "FAIL " ns " " message)))
  (= :ok status))

(defn -main
  "Exit 0 only when the classpath has no Malli and every namespace loaded."
  [& _]
  (cond
    (malli-present?)
    (do (println "FAIL malli is on the classpath") (System/exit 2))

    (empty? (namespaces))
    (do (println "FAIL nothing to load") (System/exit 2))

    :else
    (let [results (mapv load-one (namespaces))
          loaded (every? report results)]
      (println (str (count (filter #(= :ok (first %)) results)) " of "
                    (count results) " namespaces loaded"))
      (System/exit (if loaded 0 1)))))
