(ns hive-domain.evidence-prove-live-test
  "The `prove` task on examples/caixa through the REAL kernel, TLC and the
   mutant checker: the bundle holds :proven invariants, :model-checked laws with
   a state count, and the mutant report. Without hive-ansatz and the kernel, or
   without tla2tools, the test says it measured nothing; see
   `proof-ansatz-live-test` and doc/reference.md for the aliases that put them on the
   classpath."
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.evidence :as evidence]
            [hive-domain.examples.caixa :as caixa]
            [hive-domain.fs :as fs]
            [hive-domain.module :as module]
            [hive-domain.recife-port :as recife-port]
            [hive-domain.tools :as tools]
            [hive-domain.workspace :as workspace]
            [hive-domain.kernel-skip :as kernel])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- temp-dir ^java.io.File []
  (.toFile (Files/createTempDirectory "hive-domain-prove-live" (make-array FileAttribute 0))))

(defn- caixa-module!
  "A module under a fresh root whose emitted spec is the caixa example under
   ids unique to `run`, passed through `edit` (default identity); the module's
   name."
  ([root run] (caixa-module! root run identity))
  ([root run edit]
   (let [dir (io/file root "caixa")]
     (fs/write-text! (io/file dir "domain-gen.edn")
                     "{:namespace caixa.generated.caixa :output-dir \"src-generated\" :domain-version \"0.1.0\"}\n")
     (fs/write-text! (io/file dir "VERSION") "0.1.0\n")
     (fs/write-text! (io/file dir "src-generated" "caixa" "generated" "caixa.cljc")
                     (str "(ns caixa.generated.caixa)\n\n(def spec\n  " (pr-str (edit (caixa/spec run))) ")\n"))
     "caixa")))

(deftest ^:kernel prove-writes-proven-model-checked-and-mutant-evidence-for-caixa
  (let [root (temp-dir)
        run (str "caixa" (System/nanoTime))]
    (cond
      (nil? (workspace/ansatz-ports (temp-dir)))
      (kernel/skip! "the live prove run was not measured")

      (tools/unavailable? (recife-port/port))
      (println "SKIP: recife and hive-recife are not on the classpath (alias :recife-test);"
               "the live prove run was not measured")

      :else
      (let [name (caixa-module! root run)
            output (with-out-str (is (= 0 (:exit (workspace/run root ["prove" name])))))
            [module] (module/discover root)
            bundle (evidence/read (evidence/bundle-file (module/output-dir module) name))
            machine (keyword run "machine")
            invariants (get-in bundle [:machines machine :invariants])]
        (is (nil? (evidence/explain bundle)))
        (is (= [] (evidence/audit bundle)))
        (testing "every invariant is :proven or :model-checked, the proven ones by certificates"
          (is (= (count caixa/invariant-labels) (count invariants)))
          (is (every? #{:proven} (map :status (vals invariants)))
              (pr-str (update-vals invariants :status))))
        (testing "TLC checked the machine: verdict and distinct-state count"
          (is (= :ok (get-in bundle [:model-checks machine :verdict])))
          (is (pos-int? (get-in bundle [:model-checks machine :distinct-states])))
          (is (= {:recife {:status :ran}} (:tools bundle))))
        (testing "liveness is :model-checked, never :proven"
          (is (= :model-checked
                 (get-in bundle [:machines machine :liveness
                                 (keyword run "eventually-closed") :status]))))
        (testing "the mutant report counts the guard mutants and names the survivors"
          (let [report (get-in bundle [:mutants machine])]
            (is (pos-int? (:mutants report)))
            (is (vector? (:unjustified report)))))
        (testing "the correct machine is sound: its 4 survivors are equivalent modulo stuttering"
          (let [report (get-in bundle [:mutants machine])]
            (is (= [] (:unjustified report)))
            (is (= 4 (count (:equivalent report))))
            (is (not-any? #{:mutant-survived} (map :reason (:failures bundle []))))
            (is (= :replay-required (evidence/run-verdict bundle)))
            (is (re-find #"OK 1 module\(s\) verified" output) output)))
        (testing "versions are recorded, or the gap says why"
          (is (string? (get-in bundle [:versions :ansatz])))
          (is (every? (comp string? :reason) (vals (:version-gaps bundle)))))
        (testing "the task prints its bundle"
          (is (re-find #"caixa\.evidence\.edn" output)))))))

(deftest ^:kernel prove-exits-nonzero-on-a-machine-tlc-refutes
  ;; A closed register stays closed, so the law that it opens again is false.
  ;; Only TLC judges a liveness law: `check` accepts the machine.
  (let [root (temp-dir)
        run (str "caixa" (System/nanoTime))
        machine (keyword run "machine")
        law (keyword run "eventually-closed")
        status [:get [:var :state] :status]
        reopens #(update-in % [:laws law] assoc
                            :when [:= status :closed] :assert [:= status :open])]
    (cond
      (nil? (workspace/ansatz-ports (temp-dir)))
      (kernel/skip! "the live prove run was not measured")

      (tools/unavailable? (recife-port/port))
      (println "SKIP: recife and hive-recife are not on the classpath (alias :recife-test);"
               "the live prove run was not measured")

      :else
      (let [name (caixa-module! root run reopens)
            output (with-out-str
                     (let [{:keys [exit results]} (workspace/run root ["prove" name])]
                       (is (= 1 exit))
                       (is (= :failures (:verdict (first results))))))
            [module] (module/discover root)
            bundle (evidence/read (evidence/bundle-file (module/output-dir module) name))]
        (is (= :violated (get-in bundle [:model-checks machine :verdict])))
        (is (= [law] (get-in bundle [:model-checks machine :violated])))
        (is (= :liveness (get-in bundle [:model-checks machine :counterexample :violation-type])))
        (is (some #{:tlc-violation} (map :reason (:failures bundle))))
        (testing "the last line names the module and the reason"
          (is (re-find #"FAILED caixa: failures .*:tlc-violation"
                       (last (clojure.string/split-lines output)))
              output))))))
