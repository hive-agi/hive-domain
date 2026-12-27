(ns hive-domain.core.type-isolation-test
  "`hive-domain.core.type` loads without Malli and without hive-spi.

   Whether Malli is loaded in the JVM that runs this suite says nothing: the
   suite loads it for a hundred other reasons. Two measures do not depend on
   that:

   * the namespace is LOADED in a second Clojure runtime, behind a class
     loader whose classpath is this one's with the Malli and hive-spi entries
     taken out. There it must load and answer, and `malli.core` must not be
     loadable at all, which shows the entries really are gone;
   * its SOURCE is read: the libs its `ns` form requires, followed through
     every namespace whose source is on the classpath, on the JVM and on
     ClojureScript, name no Malli and no hive-spi namespace."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]])
  (:import [java.io File PushbackReader]
           [java.net URL URLClassLoader]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- foreign?
  "True for the name of a Malli or hive-spi namespace."
  [lib]
  (boolean (re-find #"^(malli|hive-spi)(\.|$)" (str lib))))

;; --- a second runtime, without the jars ----------------------------------------

(def ^:private foreign-entry
  "A classpath entry that holds Malli or hive-spi: a jar of either, or a
   checkout of either on a local root."
  #"/(malli|hive-spi)[/-]")

(defn- classpath-without
  "This JVM's classpath as URLs, the entries matching `pattern` left out."
  [pattern]
  (->> (str/split (System/getProperty "java.class.path")
                  (re-pattern File/pathSeparator))
       (remove #(re-find pattern %))
       (map #(.toURL (.toURI (io/file %))))
       (into-array URL)))

(defn- eval-apart
  "What `code`, the text of one form answering a string, evaluates to in a
   fresh Clojure runtime that sees `urls` and the JDK only."
  [urls code]
  (let [loader (URLClassLoader. urls (ClassLoader/getPlatformClassLoader))
        thread (Thread/currentThread)
        prior (.getContextClassLoader thread)]
    (.setContextClassLoader thread loader)
    (try
      (Class/forName "clojure.java.api.Clojure" true loader)
      (let [rt (.loadClass loader "clojure.lang.RT")
            compiler (.loadClass loader "clojure.lang.Compiler")
            form (.invoke (.getMethod rt "readString" (into-array Class [String]))
                          nil (object-array [code]))]
        (.invoke (.getMethod compiler "eval" (into-array Class [Object]))
                 nil (object-array [form])))
      (finally
        (.setContextClassLoader thread prior)
        (.close loader)))))

(def ^:private probe
  "Load the namespace, use it, list what got loaded, then try Malli."
  "(do (require 'hive-domain.core.type)
       (let [answers ((resolve 'hive-domain.core.type/type?)
                      ((resolve 'hive-domain.core.type/int)))
             loaded (mapv (comp str ns-name) (all-ns))
             malli (try (require 'malli.core)
                        :loaded
                        (catch java.io.FileNotFoundException _
                          :not-on-the-classpath))]
         (pr-str {:answers answers :loaded loaded :malli malli})))")

(deftest loads-in-a-runtime-that-has-no-malli
  (let [{:keys [answers loaded malli]}
        (edn/read-string (eval-apart (classpath-without foreign-entry) probe))]
    (is (true? answers) "the namespace loaded there and answers")
    (is (some #{"hive-domain.core.type"} loaded))
    (is (= [] (filterv foreign? loaded)))
    (is (= :not-on-the-classpath malli)
        "Malli cannot be loaded there, so nothing loaded it unseen")))

;; --- the requires, read from source -------------------------------------------

(defn- source
  "The source of the namespace `lib` on the classpath, or nil."
  [lib]
  (let [path (-> (str lib) (str/replace "-" "_") (str/replace "." "/"))]
    (some #(io/resource (str path %)) [".cljc" ".clj" ".cljs"])))

(defn- first-form
  "The first form of `resource`, its `ns` form, read for `platform`."
  [resource platform]
  (with-open [reader (PushbackReader. (io/reader resource))]
    (binding [*read-eval* false]
      (read {:read-cond :allow :features #{platform} :eof nil} reader))))

(defn- libs
  "The namespaces one libspec names: a symbol, a vector, or a prefix list."
  [spec]
  (cond
    (symbol? spec) [spec]
    (vector? spec) [(first spec)]
    (seq? spec) (for [nested (rest spec) lib (libs nested)]
                  (symbol (str (first spec) "." lib)))
    :else []))

(defn- required
  "The namespaces an `ns` form requires."
  [form]
  (when (seq? form)
    (for [clause form
          :when (and (seq? clause)
                     (contains? #{:require :require-macros :use} (first clause)))
          spec (rest clause)
          lib (libs spec)]
      lib)))

(defn- closure
  "Every namespace `lib` requires on `platform` (:clj or :cljs), itself
   included, followed through each one whose source is on the classpath."
  [lib platform]
  (loop [pending [lib] seen #{}]
    (if-let [lib (first pending)]
      (if (contains? seen lib)
        (recur (rest pending) seen)
        (recur (concat (rest pending)
                       (some-> (source lib) (first-form platform) required))
               (conj seen lib)))
      seen)))

(deftest requires-no-malli-on-either-platform
  (doseq [platform [:clj :cljs]]
    (testing (name platform)
      (is (= [] (filterv foreign? (closure 'hive-domain.core.type platform))))))
  (testing "the same reading finds Malli where it is required"
    (is (some foreign? (closure 'hive-domain.values :clj)))
    (is (some foreign? (closure 'hive-domain.values :cljs)))))

(deftest the-proto-mapping-stands-apart-from-the-rest
  (testing "the adapter requires the algebra, its port and the oneof tables, nothing else"
    (is (= '#{hive-domain.adapter.malli hive-domain.core.port
              hive-domain.core.type hive-domain.proto.oneof}
           (closure 'hive-domain.adapter.malli :clj))))
  (testing "the protovalidate reader requires nothing at all, Proto classes aside"
    (is (= '#{hive-domain.proto.validate}
           (closure 'hive-domain.proto.validate :clj))))
  (testing "the Proto mapping adds itself and that reader to those, nothing else"
    (is (= '#{hive-domain.proto.type hive-domain.adapter.malli
              hive-domain.core.port hive-domain.core.type hive-domain.proto.oneof
              hive-domain.proto.validate}
           (closure 'hive-domain.proto.type :clj))))
  (testing "and loads in the runtime that has no Malli and no hive-spi"
    (is (= "loaded"
           (eval-apart (classpath-without foreign-entry)
                       "(do (require 'hive-domain.proto.type) \"loaded\")")))))
