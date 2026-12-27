(ns hive-domain.adapter.quint-proto-test
  "Every Proto fixture the front end reads, lowered to a Quint module and handed
   to `quint typecheck`.

   For each fixture, under the two oneof policies that carry arms as sums: build
   the neutral types the front end builds, lower them with
   `hive-domain.adapter.quint/module-text`, write the module out and check it.
   A module Quint rejects fails the test.

   The tool is `HIVE_QUINT` when set, else `quint` on `PATH`. Without either the
   test prints one `SKIP:` line and passes. It reports how many types were
   lowered and how many refused, by kind."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.adapter.malli :as malli]
            [hive-domain.adapter.quint :as quint]
            [hive-domain.core.type :as t]
            [hive-domain.proto :as proto])
  (:import [java.io File]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private fixture-root (io/file "test/fixtures/proto"))

(def ^:private policies [:at-most-one :exactly-one])

(defn- executable?
  [^File file]
  (and (.isFile file) (.canExecute file)))

(defn- quint-binary
  "The quint executable: `HIVE_QUINT`, else `quint` on `PATH`, else nil."
  []
  (or (some-> (System/getenv "HIVE_QUINT") (str/trim) (not-empty) (io/file)
              (as-> file (when (executable? file) (.getAbsolutePath file))))
      (some (fn [dir]
              (let [file (io/file dir "quint")]
                (when (executable? file) (.getAbsolutePath file))))
            (str/split (or (System/getenv "PATH") "") (re-pattern
                                                       (File/pathSeparator))))))

(def ^:private fixtures
  "Every Proto fixture the front end reads: all of them, the `refused/` ones
   included, since they are refused by the machine front end and not by this
   one."
  (->> (file-seq fixture-root)
       (filter #(str/ends-with? (.getName ^File %) ".proto"))
       (map #(str (.relativize (.toPath ^File fixture-root) (.toPath ^File %))))
       sort
       vec))

(defn- temp-dir
  []
  (.toFile (Files/createTempDirectory "hive-domain-quint-proto-test"
                                      (make-array FileAttribute 0))))

(def ^:private spec-of
  "The DomainSpec of one fixture under one oneof policy. Throws when the front
   end refuses the fixture, so the caller judges that instead of being told nil."
  (memoize
   (fn [file policy]
     (:domain
      (proto/transpile!
       {:project-dir (.getAbsolutePath (temp-dir))
        :proto-paths [(.getCanonicalPath ^File fixture-root)
                      (.getCanonicalPath (io/file "proto"))]
        :files [file]
        :namespace 'hive-domain.generated.quint
        :output-dir "generated"
        :tooling? false
        :oneof-policy policy})))))

(defn- module-name
  "A Quint module identifier from the fixture path and policy."
  [file policy]
  (str "proto_" (str/replace (str file "_" (name policy)) #"[^A-Za-z0-9]" "_")))

(defn- check!
  "Write `text` as a Quint module and run `quint typecheck` on it. Answers the
   exit code and the tool's output."
  [binary text]
  (let [dir (temp-dir)
        file (io/file dir "module.qnt")]
    (spit file text)
    (let [process (-> (ProcessBuilder. [binary "typecheck" (.getAbsolutePath file)])
                      (.redirectErrorStream true)
                      (.directory dir)
                      (.start))
          output (slurp (.getInputStream process))
          code (.waitFor process)]
      [code output])))

(defn- refused?
  "True when `lower-type` refuses `type`."
  [type]
  (try (quint/lower-type type) false
       (catch clojure.lang.ExceptionInfo e
         (= :cannot-lower (:reason (ex-data e))))))

(defn- tally
  "`{:lowered {kind n} :refused {kind n}}` over `types`."
  [types]
  (reduce (fn [counts [_ type]]
            (let [where (if (refused? type) :refused :lowered)]
              (update-in counts [where (:kind type)] (fnil inc 0))))
          {:lowered {} :refused {}}
          types))

(defn- by-kind
  "`kind n; kind n`, or `none`."
  [counts]
  (if (seq counts)
    (str/join ", " (map (fn [[kind n]] (str (name kind) " " n))
                        (sort-by (comp str key) counts)))
    "none"))

(defn- drops
  "The constraints `types` drop, counted by constraint."
  [types]
  (frequencies (mapcat (comp #(map :constraint %) quint/dropped) (vals types))))

(defn- report
  [label tally dropped]
  (println (format "  %s: lowered %s; refused %s; dropped %s"
                   label (by-kind (:lowered tally)) (by-kind (:refused tally))
                   (by-kind dropped))))

(def ^:private expected-skips
  "The fixtures that do not transpile, by name, with the reason. Anything else
   that fails to transpile fails the test."
  {"refused/inexpressible_guard.proto" :inexpressible-guard
   "refused/invariant_states_unknown_field.proto" :unknown-field
   "refused/orphan_guard.proto" :orphan-guard
   "refused/streaming_bidi_transition.proto" :streaming
   "refused/streaming_client_transition.proto" :streaming
   "refused/streaming_transition.proto" :streaming
   "refused/terminates_removed.proto" :terminates-removed
   "refused/unbound_update.proto" :unbound-update})

(deftest every-proto-fixture-lowers-to-a-module-quint-accepts
  (if-let [binary (quint-binary)]
    (let [checked (atom 0)
          skipped (atom [])]
      (println (str "quint: " binary))
      (println (str "fixtures: " (count fixtures) ", policies: " (mapv name policies)))
      (doseq [file fixtures
              policy policies]
        (let [spec (try (spec-of file policy)
                        (catch clojure.lang.ExceptionInfo e e))]
          (if (instance? Throwable spec)
            (do (swap! skipped conj file)
                (println (format "  %s %s: transpile refused, %s"
                                 file (name policy) (ex-message spec)))
                (testing (str file " " (name policy) " transpiles")
                  (is (contains? expected-skips file)
                      (str file " refused to transpile and is not in expected-skips: "
                           (ex-message spec)))))
            (let [types (malli/types-of spec)
                  tally (tally types)]
              (swap! checked inc)
              (report (str file " " (name policy)) tally (drops types))
              (testing (str file " " (name policy))
                (let [text (quint/module-text (module-name file policy) types)
                      [code output] (check! binary text)]
                  (is (zero? code)
                      (str "quint typecheck exited " code ":\n" output))))))))
      (println (str "modules typechecked: " @checked
                    ", fixtures skipped: " (count (set @skipped))))
      (testing "the counts the test reports are the ones it asserts"
        (is (= 28 @checked) "22 fixtures less the 8 refused, under 2 policies")
        (is (<= 8 (count (set @skipped))))
        (is (every? expected-skips (set @skipped))
            "only a fixture in expected-skips is skipped")))
    (do (println (str "SKIP: no quint binary, set HIVE_QUINT or put quint on PATH, "
                      (count fixtures) " fixtures not checked"))
        (is true))))
