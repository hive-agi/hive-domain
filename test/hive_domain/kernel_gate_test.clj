(ns hive-domain.kernel-gate-test
  "Every test namespace with a kernel test is run against the real kernel by a
   gate: it is in the list of scripts/kernel-tests.sh or in the :kernel-slow
   alias, or it is named here with the reason why it is in neither. Without the
   kernel such a test only prints SKIP, so a namespace in no list looks tested
   and is not."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.set :as set]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private in-no-gate
  "Test namespace -> why no gate runs it with the kernel."
  '{hive-domain.evidence-prove-live-test "needs :recife-test (TLC) as well"})

(def ^:private kernel-mark
  "What only a kernel test has: the metadata, or a call that skips without the
   kernel. Written in two parts, so that this file does not match itself."
  (re-pattern (str "\\^" ":kernel\\b|\\^\\{[^}]*" ":kernel\\b|/" "skip!")))

(defn- ns-name-of [text]
  (some-> (re-find #"(?m)^\(ns\s+(?:\^\S+\s+)*([^\s()]+)" text) second symbol))

(defn- kernel-namespaces
  "The namespaces of `texts`, sources of test files, that have a kernel test."
  [texts]
  (into (sorted-set) (comp (filter #(re-find kernel-mark %)) (keep ns-name-of)) texts))

(defn- ungated
  "The kernel namespaces of `texts` that are neither `gated` nor `exempt`."
  [texts gated exempt]
  (set/difference (kernel-namespaces texts) gated (set (keys exempt))))

(defn- listed-in-script [text]
  (let [[_ body] (re-find #"(?s)namespaces=\((.*?)\)" text)]
    (into (sorted-set) (map symbol) (remove str/blank? (str/split (or body "") #"\s+")))))

(defn- listed-in-alias [deps alias]
  (->> (get-in deps [:aliases alias :main-opts])
       (partition 2 1)
       (keep (fn [[flag value]] (when (= "-n" flag) (symbol value))))
       (into (sorted-set))))

(defn- test-texts
  "The sources the test runner reads: files of namespaces named *-test."
  []
  (->> (file-seq (io/file "test"))
       (filter #(re-find #"_test\.cljc?$" (.getName ^java.io.File %)))
       (mapv slurp)))

(deftest every-kernel-test-is-run-by-a-gate
  (let [script (listed-in-script (slurp "scripts/kernel-tests.sh"))
        slow (listed-in-alias (edn/read-string (slurp "deps.edn")) :kernel-slow)
        gated (into script slow)
        texts (test-texts)
        kernel (kernel-namespaces texts)]
    (is (seq script))
    (is (seq slow))
    (is (= #{} (ungated texts gated in-no-gate))
        "add these to scripts/kernel-tests.sh, or to :kernel-slow and :kernel-fast in deps.edn")
    (testing "an exemption names a kernel test that no gate runs"
      (is (= #{} (set/difference (set (keys in-no-gate)) kernel)))
      (is (= #{} (set/intersection (set (keys in-no-gate)) gated))))))

(deftest the-check-sees-a-namespace-that-is-missing
  (let [marked (str "(ns a.marked-test)\n(deftest ^" ":kernel x)")
        mapped (str "(ns a.mapped-test \"doc\")\n(deftest ^" "{:slow true :kernel true} x)")
        skipping (str "(ns a.skipping-test)\n(deftest x (kernel/" "skip! \"y\"))")
        plain "(ns a.plain-test)\n(deftest x)"
        texts [marked mapped skipping plain]]
    (is (= '#{a.marked-test a.mapped-test a.skipping-test} (ungated texts #{} {})))
    (is (= '#{a.skipping-test} (ungated texts '#{a.marked-test} '{a.mapped-test "why"})))
    (is (= '#{a.b c.d} (listed-in-script "x\nnamespaces=(\n  a.b\n  c.d\n)\nargs=()")))))
