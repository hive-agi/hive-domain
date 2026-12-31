(ns hive-domain.version
  "The version of hive-domain that is running, read from the one place the
   release writes it.

   The release run (.github/workflows/release.yml) treats the VERSION file as a
   FLOOR and mints patch versions on its own: it resolves the version from
   VERSION and the tags, then builds the jar, and the jar's
   `META-INF/maven/io.github.hive-agi/hive-domain/pom.properties` is the only
   file that carries the version actually published. A hand-written copy of the
   number drifts (case-export's header said 0.4.0 through v0.4.10), so every
   caller reads it here.

   - JVM: read from the jar this namespace was loaded from, when it loads.
   - ClojureScript: read from the classpath of the compiling JVM by the macro
     `compiled-version`, so the version is baked in from the hive-domain jar the
     build depends on.
   - No pom.properties (a :local/root or source checkout): \"RELEASE\", the same
     marker `hive-domain.certificate` reads as an unpinned dependency."
  (:require #?(:clj [clojure.java.io :as io])
            [clojure.string :as str]
            #?(:clj [malli.core :as m]))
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
   (defn jar-of
     "The URL `jar:<file>!/` of the jar that class `c` was loaded from; nil for
      a class of a directory, and for one the REPL or `require` compiled from
      source."
     [^Class c]
     (when-let [^java.net.URL location (some-> c .getProtectionDomain .getCodeSource .getLocation)]
       (case (.getProtocol location)
         "jar" location
         "file" (when (.isFile (io/as-file location)) (java.net.URL. (str "jar:" location "!/")))
         nil))))

#?(:clj
   (defn running-code
     "The URL that says which hive-domain is running: its jar when the running
      classes come out of one, else its source file at the resource `path`, or nil.
      A jar can hold classes alone, and another jar on the classpath can bring the
      sources of another version, so the classes are asked first."
     [path]
     (or (jar-of (class (fn []))) (io/resource path))))

#?(:clj
   (defn jar-version
     "The version in the pom.properties of the jar that the `jar:` URL `url` is
      in, or nil."
     [url]
     (let [text (str url)
           root (subs text 0 (+ 2 (str/index-of text "!/")))]
       (parse-pom-properties (try (slurp (java.net.URL. (str root pom-properties)))
                                  (catch java.io.IOException _ nil))))))

#?(:clj
   (defn from-classpath
     "The version in the pom.properties of the jar THIS namespace was loaded
      from, or `unpublished`. Read from that jar, not by a bare resource lookup: a
      dependency may carry another hive-domain jar onto a source checkout's
      classpath (measured: a transitive 0.4.0 under -M:test), and its
      pom.properties is not this code's version. Loaded from a directory (a
      :local/root or source checkout): `unpublished`. Loaded from a directory of
      classes without sources: the classpath's pom.properties."
     []
     (let [^java.net.URL own (running-code "hive_domain/version.cljc")]
       (or (cond
             (nil? own) (some-> (io/resource pom-properties) slurp parse-pom-properties)
             (= "jar" (.getProtocol own)) (jar-version own))
           unpublished))))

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

#?(:clj (def ^:private Url [:fn #(instance? java.net.URL %)]))
#?(:clj (m/=> jar-of [:=> [:cat [:fn class?]] [:maybe Url]]))
#?(:clj (m/=> running-code [:=> [:cat :string] [:maybe Url]]))
#?(:clj (m/=> jar-version [:=> [:cat Url] [:maybe :string]]))
