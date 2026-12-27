(ns hive-domain.version
  "The version of hive-domain that is running, read from the one place the
   release writes it.

   The release run (.gitea/workflows/release.yml) treats the VERSION file as a
   FLOOR and mints patch versions on its own: it resolves the version from
   VERSION and the tags, then builds the jar, and the jar's
   `META-INF/maven/io.github.hive-agi/hive-domain/pom.properties` is the only
   file that carries the version actually published. A hand-written copy of the
   number drifts (case-export's header said 0.4.0 through v0.4.10), so every
   caller reads it here.

   - JVM: read from the classpath when this namespace loads.
   - ClojureScript: read from the classpath of the compiling JVM by the macro
     `compiled-version`, so the version is baked in from the hive-domain jar the
     build depends on.
   - No pom.properties (a :local/root or source checkout): \"RELEASE\", the same
     marker `hive-domain.certificate` reads as an unpinned dependency."
  (:require #?(:clj [clojure.java.io :as io])
            [clojure.string :as str])
  #?(:cljs (:require-macros [hive-domain.version :refer [compiled-version]])))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def pom-properties
  "Classpath resource the release jar carries its own version in."
  "META-INF/maven/io.github.hive-agi/hive-domain/pom.properties")

(def unpublished
  "The version answered when no published jar is on the classpath."
  "RELEASE")

(defn parse-pom-properties
  "The `version=` value of a pom.properties `text`, trimmed, or nil."
  [text]
  (some-> (re-find #"(?m)^version=(.*)$" (or text "")) second str/trim not-empty))

#?(:clj
   (defn from-classpath
     "The version in the pom.properties of the jar THIS namespace was loaded
      from, or `unpublished`. Read beside `hive_domain/version.cljc`, not by a
      bare resource lookup: a dependency may carry another hive-domain jar onto
      a source checkout's classpath (measured: a transitive 0.4.0 under
      -M:test), and its pom.properties is not this code's version. Loaded from
      a directory (a :local/root or source checkout): `unpublished`. Loaded
      from an AOT jar without sources: the classpath's pom.properties."
     []
     (let [own (io/resource "hive_domain/version.cljc")
           text (cond
                  (nil? own) (some-> (io/resource pom-properties) slurp)
                  (= "jar" (.getProtocol own))
                  (let [u (str own)
                        root (subs u 0 (+ 2 (str/index-of u "!/")))]
                    (try (slurp (java.net.URL. (str root pom-properties)))
                         (catch java.io.IOException _ nil)))
                  :else nil)]
       (or (parse-pom-properties text) unpublished))))

#?(:clj
   (defmacro compiled-version
     "The version of the hive-domain jar on the compiling JVM's classpath, as
      a literal."
     []
     (from-classpath)))

(def version
  "The hive-domain version that is running: the published jar's own number,
   or \"RELEASE\" from a source checkout."
  #?(:clj (from-classpath) :cljs (compiled-version)))
