(ns hive-domain.evidence-premises-test
  "The premise lists of an evidence bundle: who writes them, and who believes
   them."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.examples.evidence :as example]
            [hive-domain.machine :as machine]
            [hive-domain.module :as module]
            [hive-domain.premise :as premise]
            [hive-domain.proof :as proof]
            [hive-domain.workspace :as workspace])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private agreeable
  "A backend that proves whatever it is asked."
  {:prove #(assoc (select-keys % [:theorem :params :prop]) :status :proven)
   :verify (constantly true)})

(def ^:private spec
  "`:flag/open` is proven under a premise nothing can judge, `:flag/empty` has
   one that never holds, `:flag/plain` has none."
  {:domain/id :flag/v1
   :types {:flag/n :int}
   :operations {:flag/op {:input :flag/n :output :flag/n :law :flag/open}}
   :laws {:flag/open {:kind :relation :when [:>= [:var :input] 0]
                      :assert [:= [:var :output] [:var :input]]}
          :flag/empty {:kind :relation :when [:= 1 2] :assert true}
          :flag/plain {:kind :relation :assert [:= 1 1]}}})

(def ^:private lists
  {:vacuous-premises {:flag/empty {:reason :vacuous-premise}}
   :unknown-premises {:flag/open {:reason :unbounded-integer}}})

(def ^:private declaration
  {:domain spec :operation :flag/op :expr [:var :input]})

(defn- proved
  ([] (proved declaration))
  ([declaration]
   (proof/prove! (domain/compile-domain (machine/declaration-spec declaration)) agreeable)))

(defn- without-lists [bundle]
  (dissoc bundle :vacuous-premises :unknown-premises))

(defn- passes
  "How many premise passes `f` makes."
  [f]
  (let [calls (atom 0)
        report premise/report]
    (with-redefs [premise/report (fn [domain] (swap! calls inc) (report domain))]
      (f))
    @calls))

(deftest a-bundle-without-a-compile-report-has-no-lists
  (let [artifact (proved)
        whole (evidence/bundle artifact {:module "flag"})]
    (is (= lists (select-keys whole (keys lists))))
    (doseq [bare [(dissoc artifact :report)
                  (proof/prove! (dissoc artifact :report) agreeable)]
            :let [bundle (evidence/bundle bare {:module "flag"})]]
      (is (= (without-lists bundle) bundle))
      (is (= {:reason :not-judged}
             (get-in (machine/proof-stamp declaration bundle)
                     [:laws :flag/open :unknown-premise]))))))

(deftest with-a-spec-a-recorded-list-is-compared-and-not-believed
  (let [artifact (proved)
        bundle (evidence/bundle artifact {:module "flag"})
        current (:domain artifact)]
    (is (= [] (evidence/declaration-mismatches current bundle)))
    (is (= (assoc lists :verdict :verified) (evidence/run-verdict-report current bundle)))
    (doseq [[list-key edited] [[:unknown-premises {}]
                               [:vacuous-premises {}]
                               [:unknown-premises {:flag/open {:reason :budget}}]
                               [:unknown-premises (assoc (:unknown-premises lists)
                                                         :flag/other {:reason :budget})]
                               [:vacuous-premises (assoc (:vacuous-premises lists)
                                                         :flag/plain {:reason :vacuous-premise})]]
            :let [lying (assoc bundle list-key edited)]]
      (testing (pr-str list-key edited)
        (is (= [] (evidence/audit lying)))
        (is (= [{:path [list-key] :claimed edited :supported (get lists list-key)}]
               (evidence/declaration-mismatches current lying)))
        (is (= (assoc lists :verdict :unsupported)
               (evidence/run-verdict-report current lying)))
        (is (= :unsupported (:reason (evidence/verify artifact agreeable lying))))
        (is (= :stale (:hive.proof/currency (machine/proof-stamp declaration lying))))
        (testing "without a spec there is nothing to compare it with"
          (is (= (assoc lists list-key edited :verdict :replay-required)
                 (evidence/run-verdict-report lying))))))))

(deftest an-absent-list-is-not-judged-with-a-spec-either
  (let [artifact (proved)
        bundle (evidence/bundle artifact {:module "flag"})
        report #(evidence/run-verdict-report (:domain artifact) %)]
    (testing "an edited bundle was not made here, so its proofs need a replay"
      (is (= {:verdict :replay-required
              :vacuous-premises :not-judged :unknown-premises :not-judged}
             (report (without-lists bundle))))
      (is (= (assoc lists :verdict :replay-required :unknown-premises :not-judged)
             (report (dissoc bundle :unknown-premises)))))
    (is (:ok? (evidence/verify artifact agreeable (without-lists bundle))))))

(deftest the-lists-of-a-bundle-of-another-spec-say-nothing-of-this-one
  (let [bundle (evidence/bundle (proved) {:module "flag"})
        other (domain/normalize (assoc spec :domain/version "2"))]
    (is (= {:verdict :assurance-stale
            :vacuous-premises :not-judged :unknown-premises :not-judged}
           (evidence/run-verdict-report other bundle)))))

(deftest verify-answers-both-lists
  (let [artifact (proved)
        bundle (evidence/bundle artifact {:module "flag"})
        answer #(select-keys (evidence/verify artifact agreeable %) (into [:ok?] (keys lists)))
        not-judged (update-vals lists (constantly :not-judged))]
    (is (= (assoc lists :ok? true) (answer bundle)))
    (testing "what the spec gives, not what an edited bundle says"
      (is (= (assoc lists :ok? false) (answer (assoc bundle :unknown-premises {})))))
    (testing "a list the bundle lacks, and a bundle of another spec or none, say nothing"
      (is (= (assoc not-judged :ok? true) (answer (without-lists bundle))))
      (is (= (assoc not-judged :ok? false)
             (answer (assoc bundle :spec-hash (evidence/sha256 "another spec")))
             (answer nil))))))

(deftest the-lists-cost-no-second-premise-pass
  (let [;; a version no other run has, so no earlier run left a remembered spec
        declared (assoc-in declaration [:domain :domain/version] (str (random-uuid)))
        artifact (proved declared)
        bundle (evidence/bundle artifact {:module "flag"})]
    (is (= 1 (passes #(evidence/run-verdict-report (:domain artifact) bundle))))
    (is (= 1 (passes #(evidence/verify artifact agreeable bundle))))
    (testing "one, for the stamp: `validate!` remembers the spec that was proved"
      (is (= 1 (passes #(machine/proof-stamp declared bundle)))))
    (testing "a spec that differs is checked again, also when it means the same"
      (let [rewritten (assoc-in declared [:domain :types :flag/n] {:schema :int})]
        (is (= 2 (passes #(machine/proof-stamp rewritten bundle))))
        (is (= :current (:hive.proof/currency (machine/proof-stamp rewritten bundle))))))))

(deftest the-lists-survive-the-file
  (let [artifact (proved)
        file (io/file (str (Files/createTempDirectory "hive-domain-premises"
                                                      (make-array FileAttribute 0)))
                      "flag.evidence.edn")]
    (evidence/write! file (evidence/bundle artifact {:module "flag"}))
    (is (= (assoc lists :verdict :replay-required)
           (evidence/run-verdict-report (:domain artifact) (evidence/read file))))))

(deftest every-reason-read-back-from-a-file-is-the-one-computed
  (let [types [:int :string :any [:re "a+"] [:vector :int] [:map-of :keyword :int]
               [:map [:a :int]] [:map {:closed true} [:a {:optional true} :boolean]]
               [:map {:closed true} [:a [:int {:min 0 :max 99999}]]] 'bytes? [:maybe :string]
               [:int {:min -9223372036854775808 :max 9223372036854775807}]]
        id #(keyword "flag" (str %1 %2))
        artifact (-> {:domain/id :flag/v1
                      :types (into {} (map-indexed (fn [i t] [(id "type" i) t])) types)
                      :laws (into {} (map (fn [i] [(id "law" i)
                                                   {:kind :relation :params {:x (id "type" i)}
                                                    :when [:= [:var :x] :none] :assert [:= 1 1]}]))
                                  (range (count types)))}
                     domain/compile-domain
                     (proof/prove! agreeable))
        file (io/file (str (Files/createTempDirectory "hive-domain-premises"
                                                      (make-array FileAttribute 0)))
                      "flag.evidence.edn")
        _ (evidence/write! file (evidence/bundle artifact {:module "flag"}))
        stored (evidence/read file)]
    (is (= (count types) (count (:unknown-premises stored))))
    (is (= [] (evidence/declaration-mismatches (:domain artifact) stored)))))

;; --- what a person reads --------------------------------------------------------------

(defn- module-on-disk
  "A module whose generated namespace holds `spec`."
  []
  (let [root (str (Files/createTempDirectory "hive-domain-premises"
                                             (make-array FileAttribute 0)))
        write! (fn [path text]
                 (let [file (io/file root path)]
                   (io/make-parents file)
                   (spit file text)))]
    (write! "domain-gen.edn" (pr-str {:namespace 'flag.generated :output-dir "src-generated"
                                      :domain-version "0.1.0"}))
    (write! "VERSION" "0.1.0\n")
    (write! "src-generated/flag/generated.cljc"
            (str "(ns flag.generated)\n(def spec " (pr-str spec) ")\n"))
    (first (module/discover root))))

(deftest prove-hands-the-lists-to-what-it-prints
  (let [found (atom nil)
        printed (with-out-str
                  (reset! found (#'workspace/prove-selected! [(module-on-disk)] [agreeable])))
        [result] (:results @found)]
    (is (= lists (select-keys result (keys lists))))
    (is (= lists (select-keys (evidence/read (:file result)) (keys lists))))
    (is (str/includes? printed "Empty law: :flag/empty {:reason :vacuous-premise}"))
    (is (str/includes? printed "Premise not judged: :flag/open {:reason :unbounded-integer}"))))

(deftest the-example-that-reads-a-bundle-says-what-its-premises-do
  (let [bundle (evidence/bundle (proved) {:module "flag"})
        laws ["empty: unproven, no evidence"
              "open: proven, 1 proof checked by the kernel, premise not judged: unbounded-integer"
              "plain: proven, 1 proof checked by the kernel"]
        not-judged "premises not judged: a premise list is missing from this bundle"]
    (testing "one more line names a law whose premise never holds"
      (is (= (conj laws "premise never holds, so the law says nothing: empty")
             (example/summary bundle))))
    (testing "or says that a list is missing"
      (is (= not-judged (last (example/summary (without-lists bundle)))))
      (is (= not-judged (last (example/summary (dissoc bundle :vacuous-premises)))))
      (is (= (inc (count laws)) (count (example/summary (without-lists bundle))))))
    (testing "and there is none when both lists are there and no law is empty"
      (is (= laws (example/summary (assoc bundle :vacuous-premises {})))))))
