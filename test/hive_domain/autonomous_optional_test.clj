(ns hive-domain.autonomous-optional-test
  "The autonomous library is optional. The main suite runs without it, so its
   passing shows that hive-domain works without it. The namespaces that do need
   the library are tested by scripts/autonomous-tests.sh."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]])
  (:import [java.io File PushbackReader]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private library 'io.github.hive-agi/autonomous)

(defn- ns-form
  "The first form of source `file`, read for the JVM."
  [file]
  (with-open [reader (PushbackReader. (io/reader file))]
    (binding [*read-eval* false]
      (read {:read-cond :allow :features #{:clj}} reader))))

(defn- required
  "The namespaces that `form`, an `ns` form, requires."
  [form]
  (for [clause form
        :when (and (seq? clause) (= :require (first clause)))
        spec (rest clause)]
    (if (symbol? spec) spec (first spec))))

(defn- sources
  "Namespace -> what it requires, for every JVM source under src."
  []
  (into (sorted-map)
        (comp (filter #(re-find #"\.cljc?$" (.getName ^File %)))
              (map ns-form)
              (map (juxt second required)))
        (file-seq (io/file "src"))))

(defn- needing
  "The namespaces of `requires` that need the library, directly or through
   another of them."
  [requires]
  (loop [found #{}]
    (let [needs? #(or (contains? found %) (str/starts-with? (str %) "autonomous."))
          more (into #{} (keep (fn [[lib libs]] (when (some needs? libs) lib))) requires)]
      (if (= found more) found (recur more)))))

(deftest neither-the-library-nor-this-suite-brings-autonomous
  (let [{:keys [deps aliases]} (edn/read-string (slurp "deps.edn"))]
    (is (not (contains? deps library)))
    (is (not (contains? (get-in aliases [:test :extra-deps]) library))
        "with it there, this suite would not show that it is optional")
    (is (= [:mvn/version] (keys (get-in aliases [:test-autonomous :extra-deps library])))
        "its own tests run against a released version")))

(deftest the-release-build-compiles-every-namespace-that-does-not-need-it
  (is (= (set (:aot/source-namespaces (edn/read-string (slurp "version.edn"))))
         (needing (sources)))))

(deftest every-other-namespace-loads
  (let [requires (sources)
        others (remove (needing requires) (keys requires))]
    (is (< 100 (count others)))
    (doseq [lib others]
      (testing lib
        (is (nil? (require lib)))))))
