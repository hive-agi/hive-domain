(ns hive-domain.kernel-skip-test
  "A kernel test that skips is a failure whenever the kernel is required, so
   no output format can hide it from CI."
  (:require [clojure.string :as str]
            [clojure.test :as t :refer [deftest is testing]]
            [hive-domain.kernel-skip :as kernel]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- skip-under
  "Run `skip!` with `required` as the answer of `required?` and `property` as
   the hive.domain.kernel property: the reports it made and what it printed."
  [{:keys [on-classpath property]}]
  (let [reports (atom [])
        previous (System/getProperty "hive.domain.kernel")]
    (try
      (if property
        (System/setProperty "hive.domain.kernel" property)
        (System/clearProperty "hive.domain.kernel"))
      (let [out (with-redefs [kernel/kernel-on-classpath? (constantly on-classpath)]
                  (binding [t/report #(swap! reports conj %)]
                    (with-out-str (print "glued output") (kernel/skip! "the thing was not measured"))))]
        {:reports @reports :out out})
      (finally
        (if previous
          (System/setProperty "hive.domain.kernel" previous)
          (System/clearProperty "hive.domain.kernel"))))))

(deftest a-skip-with-the-kernel-jars-on-the-classpath-fails
  (let [{:keys [reports out]} (skip-under {:on-classpath true})]
    (is (= [:fail] (map :type reports)))
    (is (re-find #"KERNEL REQUIRED but absent: .*the thing was not measured" (:message (first reports))))
    (is (re-find #"failed to load" (:message (first reports))))
    (is (not (str/includes? out "SKIP")))))

(deftest a-skip-under-the-required-property-fails
  (let [{:keys [reports]} (skip-under {:on-classpath false :property "required"})]
    (is (= [:fail] (map :type reports)))
    (is (re-find #"-Dhive.domain.kernel=required" (:message (first reports))))))

(deftest any-other-property-value-does-not-require-the-kernel
  (doseq [property [nil "true" "REQUIRED" ""]]
    (let [{:keys [reports]} (skip-under {:on-classpath false :property property})]
      (is (= [] reports) (pr-str property)))))

(deftest without-the-kernel-a-skip-is-a-counted-line-of-its-own
  (let [before (kernel/skipped)
        {:keys [reports out]} (skip-under {:on-classpath false})]
    (is (= [] reports))
    (is (= (inc before) (kernel/skipped)))
    (testing "the SKIP line starts at column 0 even after output without a newline"
      (is (some #(str/starts-with? % "SKIP: hive-ansatz and the Ansatz kernel are not on the classpath;")
                (str/split-lines out))
          out))))

(deftest this-jvm-agrees-with-its-classpath
  (is (= (kernel/kernel-on-classpath?)
         (boolean (some #(clojure.java.io/resource %) kernel/kernel-resources)))))
