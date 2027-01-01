(ns hive-domain.running-version-test
  "Which version hive-domain says it is when it runs from compiled classes, as it
   does out of a released jar that holds no sources. Each case is a Clojure of its
   own on a classpath of its own, in this JVM."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing use-fixtures]]
            [hive-domain.version :as version])
  (:import [java.io File]
           [java.net URL URLClassLoader]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]
           [java.util.jar JarEntry JarOutputStream]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- url [file] (.toURL (.toURI (.getAbsoluteFile (io/file file)))))

(def ^:private libraries
  "The jars this JVM runs with."
  (into [] (comp (filter #(str/ends-with? % ".jar")) (map url))
        (str/split (System/getProperty "java.class.path") (re-pattern File/pathSeparator))))

(defn- elsewhere
  "The value of `code`, a string, in a new Clojure on the classpath `urls`."
  [urls code]
  (with-open [loader (URLClassLoader. (into-array URL urls) (ClassLoader/getPlatformClassLoader))]
    (let [answer (promise)
          ask (fn []
                (let [api (.loadClass loader "clojure.java.api.Clojure")
                      function (.loadClass loader "clojure.lang.IFn")
                      load-string (.invoke (.getMethod api "var" (into-array Class [Object Object]))
                                           nil (object-array ["clojure.core" "load-string"]))]
                  (.invoke (.getMethod function "invoke" (into-array Class [Object]))
                           load-string (object-array [(str "(pr-str " code ")")]))))]
      (doto (Thread. #(deliver answer (try (ask) (catch Throwable t t))))
        (.setContextClassLoader loader)
        (.start))
      (let [given (deref answer 120000 :late)]
        (if (string? given)
          (edn/read-string given)
          (throw (ex-info "no answer from the other Clojure" {:given given}
                          (when (instance? Throwable given) given))))))))

(defn- jar!
  "The URL of a new jar `file` with `entries`, path -> text or file, all dated
   `year`: Clojure loads the newer of a class and its source."
  [file year entries]
  (with-open [out (JarOutputStream. (io/output-stream file))]
    (doseq [[path content] entries]
      (.putNextEntry out (doto (JarEntry. ^String path)
                           (.setTime (.getTime (java.util.Date. (- year 1900) 0 1)))))
      (io/copy (if (string? content) (.getBytes ^String content "UTF-8") content) out)
      (.closeEntry out)))
  (url file))

(defn- pom [v] {version/pom-properties (str "groupId=io.github.hive-agi\nversion=" v "\n")})

(defn- files-under [^File dir]
  (into {} (comp (filter #(.isFile ^File %)) (map (juxt #(str (.relativize (.toPath dir) (.toPath ^File %))) identity)))
        (file-seq dir)))

(def ^:private asked
  "The coordinate, the version a bundle records and the one a case file names."
  (str "[((requiring-resolve 'hive-domain.tools/hive-domain-coordinate))"
       " ((requiring-resolve 'hive-domain.tools/hive-domain-version))"
       " @(requiring-resolve 'hive-domain.version/version)]"))

(def ^:private ^:dynamic *dir* "A new directory, deleted after the tests." nil)

(use-fixtures :once
  (fn [run]
    (let [dir (.toFile (Files/createTempDirectory "hive-domain-version" (make-array FileAttribute 0)))]
      (try (binding [*dir* dir] (run))
           (finally (run! io/delete-file (reverse (file-seq dir))))))))

(deftest compiled-code-says-the-version-of-its-own-jar
  (let [dir *dir*
        classes (doto (io/file dir "classes") .mkdirs)
        _ (elsewhere (into [(url classes) (url "src")] libraries)
                     (str "(binding [*compile-path* " (pr-str (str classes)) "] (compile 'hive-domain.tools))"))
        {compiled true more false} (update-vals (group-by #(str/starts-with? (key %) "hive_domain/")
                                                          (files-under classes))
                                                #(into {} %))
        ;; The libraries are compiled with it. Taken from there they load at once.
        ;; 2099 is later than the sources in any of their jars.
        others (into [(jar! (io/file dir "libraries.jar") 2099 more)] libraries)
        released (jar! (io/file dir "released.jar") 2099 (merge (pom "1.2.3") compiled))
        older (jar! (io/file dir "older.jar") 2020 (merge (pom "0.0.1") (files-under (io/file "src"))))
        nameless (jar! (io/file dir "nameless.jar") 2099 compiled)
        says #(elsewhere (into (vec %) others) asked)]
    (is (contains? compiled "hive_domain/tools__init.class"))
    (testing "a jar with classes and no sources"
      (is (= [{:mvn/version "1.2.3"} "1.2.3" "1.2.3"] (says [released]))))
    (testing "an older jar with sources, before it on the classpath, is not what runs"
      (is (= [{:mvn/version "1.2.3"} "1.2.3" "1.2.3"] (says [older released]))))
    (testing "classes in a directory: the jar their sources are in"
      (is (= [{:mvn/version "0.0.1"} "0.0.1" "0.0.1"] (says [older (url classes)]))))
    (testing "a jar that does not say its version: nobody else's is taken"
      (is (= [nil "RELEASE" "RELEASE"] (says [nameless older]))))))

(deftest a-class-says-the-jar-it-came-from
  (is (re-find #"^jar:file:.*/clojure-[^/]+\.jar!/$" (str (version/jar-of clojure.lang.RT))))
  (is (nil? (version/jar-of (class (fn [])))) "compiled from source")
  (is (nil? (version/jar-of String)) "of the JVM itself"))
