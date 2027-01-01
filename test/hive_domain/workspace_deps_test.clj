(ns hive-domain.workspace-deps-test
  "The versions `new` writes are the ones this repository tests with."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.tools :as tools]
            [hive-domain.workspace :as workspace]
            [hive-domain.workspace.deps :as deps])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private generator 'io.github.hive-agi/hive-domain)

(defn- pins
  "Library -> the set of coordinates the deps.edn map `config` gives it."
  [config]
  (reduce (fn [found [lib coordinate]] (update found lib (fnil conj #{}) coordinate))
          {}
          (mapcat identity
                  (cons (:deps config)
                        (mapcat (juxt :deps :extra-deps :replace-deps)
                                (vals (:aliases config)))))))

(deftest every-version-is-the-one-of-this-repository
  (let [own (pins (edn/read-string (slurp "deps.edn")))]
    (doseq [[lib coordinate] (dissoc deps/versions 'org.clojure/test.check)]
      (is (= #{coordinate} (get own lib)) (str lib))))
  (testing "test.check comes with hive-test, so the classpath says its version"
    (is (= (get-in deps/versions ['org.clojure/test.check :mvn/version])
           (tools/artifact-version "org.clojure" "test.check")))))

(deftest the-written-files-pin-those-versions-and-the-generator
  (doseq [coordinate [{:mvn/version "9.8.7"}
                      {:git/sha (apply str (repeat 40 "a")) :git/url "https://example.org/d.git"}
                      {:local/root "/somewhere/hive-domain"}]
          write [deps/root-deps deps/module-deps]
          :let [written (pins (edn/read-string (write coordinate)))]]
    (is (= #{coordinate} (get written generator)))
    (is (= (select-keys (update-vals deps/versions hash-set) (keys written))
           (dissoc written generator)))))

(defn- new-directory []
  (.toFile (Files/createTempDirectory "hive-domain-deps" (make-array FileAttribute 0))))

(deftest a-generator-that-does-not-know-its-version-writes-nothing
  (let [root (new-directory)]
    (with-redefs [tools/hive-domain-coordinate (constantly nil)]
      (let [thrown (try (workspace/scaffold! root "acme" ["billing"]) nil
                        (catch clojure.lang.ExceptionInfo e e))]
        (is (= :hive-domain.workspace/unknown-version (:error (ex-data thrown))))
        (is (re-find #"does not say which version it is" (str (ex-message thrown))))
        (is (= [] (vec (.list root))))))))

(deftest a-checkout-scaffolds-a-local-root
  (let [root (new-directory)
        _ (workspace/scaffold! root "acme" ["billing"])
        here {:local/root (.getCanonicalPath (io/file "."))}]
    (doseq [path ["deps.edn" "modules/billing/deps.edn"]
            :let [text (slurp (io/file root path))]]
      (is (= #{here} (get (pins (edn/read-string text)) generator)) path)
      (is (not (str/includes? text "RELEASE")) path))))
