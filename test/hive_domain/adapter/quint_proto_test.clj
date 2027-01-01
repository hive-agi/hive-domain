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

(def ^:private accepted-in-refused
  "The fixtures under `refused/` that transpile, with the policies they do so
   under: what is refused there is an override or a policy of another test."
  {"refused/pv_r1_const_bound.proto" policies
   "refused/pv_r1_override_required.proto" policies
   "refused/pv_r1_override_rule.proto" policies
   "refused/pv_r1_required_every_shape.proto" [:at-most-one]
   "refused/pv_r2_empty_right_family.proto" policies
   "refused/pv_r2_proto2_required.proto" policies
   "refused/pv_r2_required_override.proto" policies
   "refused/pv_r3_lone_arm.proto" [:at-most-one]
   "refused/pv_r3_wrapper_empty.proto" policies
   "refused/pv_r4_lengths_kept.proto" policies})

(def ^:private runs
  "`[file policy]` of every fixture under every policy."
  (vec (for [file fixtures policy policies] [file policy])))

(defn- expected?
  "True when the fixture of a run is one that transpiles."
  [[file policy]]
  (or (not (str/starts-with? file "refused/"))
      (contains? (set (accepted-in-refused file)) policy)))

(defn- transpiles?
  "False when the front end refuses the fixture of a run. A fixture protoc
   itself rejects is broken, not refused, and throws."
  [[file policy]]
  (try (some? (spec-of file policy))
       (catch clojure.lang.ExceptionInfo e
         (if (= :hive-domain.proto/protoc (:error (ex-data e))) (throw e) false))))

(def ^:private accepted
  "The runs that transpile."
  (delay (filterv transpiles? runs)))

(deftest a-fixture-is-refused-exactly-when-it-is-filed-as-refused
  (is (= [] (remove (set fixtures) (keys accepted-in-refused))))
  (is (= [] (remove expected? @accepted)) "accepted, and filed as refused")
  (is (= [] (remove (set @accepted) (filter expected? runs)))
      "refused, and not filed as refused"))

(deftest every-proto-fixture-lowers-to-a-module-quint-accepts
  (if-let [binary (quint-binary)]
    (do
      (println (str "quint: " binary))
      (is (seq @accepted))
      (doseq [[file policy] @accepted]
        (testing (str file " " (name policy))
          (let [types (malli/types-of (spec-of file policy))
                [code output] (check! binary (quint/module-text (module-name file policy) types))]
            (report (str file " " (name policy)) (tally types) (drops types))
            (is (zero? code) (str "quint typecheck exited " code ":\n" output)))))
      (println (str "modules typechecked: " (count @accepted) " of " (count runs) " runs")))
    (println (str "SKIP: no quint binary, set HIVE_QUINT or put quint on PATH, "
                  (count fixtures) " fixtures not checked"))))
