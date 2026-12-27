(ns hive-domain.evidence-monotone-test
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.evidence :as evidence]
            [hive-domain.evidence.monotone :as monotone]
            [hive-domain.workspace :as workspace]
            [hive-domain.lower.version :as version])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private tested {:seeds [1 2] :trials 10})

(def base
  "A conforming bundle: one proven law, one tested law, one model-checked
   machine invariant and one transition row reached by a tested law."
  {:bundle/version evidence/bundle-version
   :module "tank"
   :domain :tank/v1
   :domain-version "0.1.0"
   :spec-hash (str "sha256:" (apply str (repeat 64 "0")))
   :versions {}
   :laws {:tank/conserved {:status :proven :kind :invariant :certificate :tank/conserved}
          :tank/bounded {:status :tested :kind :invariant :tested tested}}
   :machines {:tank/machine
              {:invariants {:tank/conserved {:status :model-checked :kind :invariant
                                             :model-checked {:machine :tank/machine
                                                             :distinct-states 4}}}
               :liveness {}}}
   :inductive {}
   :certificates {:tank/conserved {}}
   :model-checks {}
   :mutants {}
   :seeds [1 2]
   :assurance [{:subject {:machine :tank/machine :transition :tank/move}
                :kind :transition :required :tested :declared? false
                :reached :tested :verdict :pass}]})

(defn- without-law [bundle id]
  (-> bundle
      (update :laws dissoc id)
      (update :certificates dissoc id)))

(deftest the-fixture-is-a-conforming-bundle
  (is (evidence/valid? base) (pr-str (evidence/explain base))))

(deftest the-strength-order-is-declared-once
  (is (= [3 2 1 0 0 0] (map evidence/strength [:proven :model-checked :tested
                                               :unproven :failed nil]))))

(deftest no-loss-passes
  (testing "the same bundle"
    (is (= {:ok? true :lost [] :justified []} (monotone/compare-bundles base base []))))
  (testing "adding a law passes"
    (is (:ok? (monotone/compare-bundles
               base (assoc-in base [:laws :tank/new] {:status :tested :tested tested}) []))))
  (testing "strengthening a status passes"
    (is (:ok? (monotone/compare-bundles
               base (assoc-in base [:laws :tank/bounded]
                              {:status :proven :certificate :tank/bounded}) [])))))

(deftest an-unjustified-loss-is-refused
  (testing "deleting a proven law (and its test) is red"
    (let [{:keys [ok? lost]} (monotone/compare-bundles
                              base (without-law base :tank/conserved) [])]
      (is (false? ok?))
      (is (= [{:subject {:law :tank/conserved} :law :tank/conserved
               :was :proven :now :absent}]
             lost))))
  (testing "weakening a status is red"
    (is (= [{:subject {:machine :tank/machine :law :tank/conserved} :law :tank/conserved
             :was :model-checked :now :tested}]
           (monotone/regressions
            base (assoc-in base [:machines :tank/machine :invariants :tank/conserved]
                           {:status :tested :tested tested})
            []))))
  (testing "a transition covered at the base with no evidence at the candidate is red"
    (is (= [{:subject {:machine :tank/machine :transition :tank/move}
             :was :tested :now :unproven}]
           (monotone/regressions
            base (assoc-in base [:assurance 0 :reached] :unproven) []))))
  (testing "a waiver typed in the candidate only is never read"
    (let [candidate (assoc (without-law base :tank/conserved)
                           :waivers [{:law :tank/conserved :reason "trust me"}])]
      (is (false? (:ok? (monotone/compare-bundles base candidate []))))))
  (testing "a waiver for another law does not cover this one"
    (is (false? (:ok? (monotone/compare-bundles
                       base (without-law base :tank/conserved)
                       [{:law :tank/bounded :reason "retired"}]))))))

(deftest a-model-check-of-an-older-lowering-is-not-a-loss
  ;; The older lowering passed false laws by TLC: it read their state as nil.
  (let [entry [:machines :tank/machine :liveness :tank/drains]
        checked {:status :model-checked :kind :liveness
                 :model-checked {:machine :tank/machine :distinct-states 4}}
        of-version (fn [n entry-now] (-> base (assoc :lowering/version n)
                                         (assoc-in entry entry-now)))
        old (dec version/lowering)
        compared (fn [was now] (monotone/compare-bundles was (of-version version/lowering now) []))
        rows (fn [rows] (mapv (juxt :law :was :now) rows))]
    (doseq [now [:failed :unproven]]
      (testing now
        (let [{:keys [ok? lost justified]} (compared (of-version old checked) {:status now})]
          (is (true? ok?))
          (is (= [] lost))
          (is (= [[:tank/drains :model-checked now]] (rows justified)))
          (is (= [monotone/older-lowering] (map :reason justified))))
        (testing "under one version it is a loss"
          (let [{:keys [ok? lost]} (compared (of-version version/lowering checked) {:status now})]
            (is (false? ok?))
            (is (= [[:tank/drains :model-checked now]] (rows lost)))))
        (testing "what was tested as well must still be"
          (is (= [[:tank/drains :tested now]]
                 (rows (:lost (compared (of-version old (assoc checked :tested tested))
                                        {:status now}))))))))
    (testing "a law that is gone is a loss"
      (is (= [[:tank/drains :absent]]
             (map (juxt :law :now)
                  (:lost (monotone/compare-bundles
                          (of-version old checked)
                          (assoc base :lowering/version version/lowering) []))))))
    (testing "a transition with a surviving mutant is a loss: no lowering read it"
      (let [row [:assurance 0 :reached]
            was (assoc-in (of-version old checked) row :model-checked)
            now (assoc-in (of-version version/lowering checked) row :failed)]
        (is (= [:failed] (map :now (monotone/regressions was now []))))))))

(deftest the-reason-of-an-older-lowering-names-no-one-kind-of-evidence
  ;; It stands beside a :model-checked row as well as a :proven one.
  (is (= "made under an older lowering version" monotone/older-lowering)))

(deftest a-justified-loss-passes
  (let [waivers [{:law :tank/conserved :reason "law retired in favour of tank/total"}]
        {:keys [ok? lost justified]} (monotone/compare-bundles
                                      base (without-law base :tank/conserved) waivers)]
    (is ok?)
    (is (empty? lost))
    (is (= [{:subject {:law :tank/conserved} :law :tank/conserved :was :proven
             :now :absent :reason "law retired in favour of tank/total"}]
           justified)))
  (testing "a waiver may name the whole subject"
    (is (:ok? (monotone/compare-bundles
               base (assoc-in base [:assurance 0 :reached] :unproven)
               [{:subject {:machine :tank/machine :transition :tank/move}
                 :reason "transition removed"}])))))

(deftest bundles-of-two-domains-are-not-compared
  (is (thrown? clojure.lang.ExceptionInfo
               (monotone/compare-bundles base (assoc base :domain :other/v1) []))))

(defn- temp-dir []
  (Files/createTempDirectory "hive-domain-monotone" (make-array FileAttribute 0)))

(deftest the-workspace-task-exits-nonzero-on-a-loss
  (let [dir (.toFile (temp-dir))
        path #(str (io/file dir %))]
    (evidence/write! (path "base.edn") base)
    (evidence/write! (path "candidate.edn") (without-law base :tank/conserved))
    (spit (path "waivers.edn") (pr-str [{:law :tank/conserved :reason "retired"}]))
    (let [run #(with-out-str (is (= %1 (:exit (workspace/run dir (into ["monotone"] %2))))))]
      (is (re-find #"LOST" (run 1 [(path "base.edn") (path "candidate.edn")])))
      (is (re-find #"WAIVED" (run 0 [(path "base.edn") (path "candidate.edn")
                                     (path "waivers.edn")])))
      (run 0 [(path "base.edn") (path "base.edn")])
      (run 1 [(path "base.edn")]))))
