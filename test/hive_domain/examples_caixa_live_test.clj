(ns hive-domain.examples-caixa-live-test
  "The caixa example through the REAL hive-ansatz ports and Ansatz kernel.
   The correct machine is proven once (11 invariants x 14 inductive
   obligations, 47 step laws); its bundle stamps the record `defmachine`
   emits. For the defective machine (the double post) only the obligations of
   `apply-r1` are sent to the kernel, which is where the defect is; `apply-r2`
   is its mirror image. Without hive-ansatz and the kernel on the classpath the
   test says it measured nothing; see `proof-ansatz-live-test` for how to put
   them there. A theorem name is installed in the kernel environment of the
   JVM, so each run proves under fresh ids."
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.examples.caixa :as caixa]
            [hive-domain.lower.ansatz :as lower]
            [hive-domain.machine :as machine]
            [hive-domain.proof :as proof]
            [hive-domain.refused-machine :as refused]
            [hive-domain.transition :as transition]
            [hive-domain.workspace :as workspace]
            [hive-domain.kernel-skip :as kernel])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private test-ns 'hive-domain.examples-caixa-live-test)

(defn- temp-dir ^java.io.File [prefix]
  (.toFile (Files/createTempDirectory prefix (make-array FileAttribute 0))))

(defn- fresh-run [] (str "caixa" (System/nanoTime)))

(deftest ^:kernel the-kernel-proves-the-caixa-machine-and-stamps-its-record
  (let [store (temp-dir "hive-domain-caixa-evidence")
        ports (workspace/ansatz-ports store)]
    (if-not ports
      (kernel/skip! "the caixa proofs were not measured")
      (let [run (fresh-run)
            id #(keyword run %)
            machine-id (id "machine")
            declaration {:domain (caixa/spec run) :machine machine-id}
            artifact (domain/compile-domain (machine/declaration-spec declaration))
            proven (proof/prove! artifact (proof/ansatz-backend ports))
            report (get-in proven [:report :assurance :inductive machine-id])
            bundle (evidence/bundle proven {:module "caixa"
                                            :versions (workspace/tool-versions)})
            file (io/file store "caixa.evidence.edn")
            record (symbol (str "Caixa" (subs run 5)))]
        (testing "every invariant is inductive: init and 13 steps each"
          (is (= (zipmap (map id caixa/invariant-labels)
                         (repeat {:status :proven :obligations 14 :failing []}))
                 (update-vals report #(update % :failing vec)))))
        (testing "every step law is proven"
          (let [steps (select-keys (:proofs proven)
                                   (keys (caixa/step-laws (caixa/spec run) machine-id)))]
            (is (= 47 (count steps)))
            (is (every? #{:proven} (map :status (vals steps))) (pr-str (update-vals steps :status)))))
        (testing "the invariants as plain laws over arbitrary states are not proven:
                  only their inductive form is. total-in-range-2 is the one
                  exception: its type (0..2) already says it"
          ;; the kernel refuses them: :rejected, never :error
          (is (= (assoc (zipmap caixa/invariant-labels (repeat :rejected))
                        "total-in-range-2" :proven)
                 (zipmap caixa/invariant-labels
                         (map #(get-in proven [:proofs (id %) :status])
                              caixa/invariant-labels)))))
        (testing "the bundle conforms and is internally consistent"
          (is (nil? (evidence/explain bundle)))
          (is (= [] (evidence/audit bundle))))
        (evidence/write! file bundle)
        (binding [*ns* (the-ns test-ns)]
          (eval (list 'hive-domain.machine/defmachine record declaration
                      {:evidence-file (.getPath file) :on-stale :error})))
        (let [construct (ns-resolve test-ns (symbol (str "->" record)))
              stamp (machine/layer-stamp construct)
              {:keys [transitions state-domain]} (get-in artifact [:machines machine-id])]
          (testing "the stamp is current, every invariant proven, liveness not"
            (is (= :current (:hive.proof/currency stamp)))
            (is (= (:spec-hash bundle) (:declaration-hash stamp)))
            (is (= (zipmap (map id caixa/invariant-labels) (repeat :proven))
                   (update-vals (:invariants stamp) :status)))
            (is (= :unproven (get-in stamp [:liveness (id "eventually-closed") :status]))))
          (testing "the record steps exactly like the model"
            (doseq [[transition-id step] transitions
                    state state-domain
                    input (:input-domain step)
                    :let [method (ns-resolve test-ns (symbol (name transition-id)))]]
              (is (= (transition/step step state input) (method (construct state) input))
                  (pr-str [transition-id state input])))))))))

(deftest ^:kernel the-kernel-refuses-the-double-post-at-apply
  (let [ports (workspace/ansatz-ports (temp-dir "hive-domain-caixa-defect"))]
    (if-not ports
      (kernel/skip! "the caixa defect was not measured")
      (let [run (fresh-run)
            id #(keyword run %)
            artifact (refused/exits-only (caixa/defective-spec run))
            prove (:prove (proof/ansatz-backend ports))
            status (fn [obligation] (:status (prove (lower/lower obligation))))
            applies (filter #(= (id "apply-r1") (:transition %))
                            (vals (proof/machine-obligations artifact)))
            by-invariant (update-vals (group-by :invariant applies)
                                      #(set (map (juxt :input status) %)))
            closed #{[{:amount 1} :proven] [{:amount 2} :proven]}
            broken [(id "applied-once-1") (id "total-in-range-1")]]
        (testing "at-most-once and the total bound are refused at every input"
          ;; the prover's rejection is a refusal, never an error
          (is (= (zipmap broken (repeat #{[{:amount 1} :refused] [{:amount 2} :refused]}))
                 (select-keys by-invariant broken))))
        (testing "every other invariant survives the double post, the balance among them"
          (is (every? #{closed} (vals (apply dissoc by-invariant broken))))
          (is (= closed (get by-invariant (id "balance-is-applied-total")))))
        (testing "the step law of apply-r1 is refused at every input; the balance law is not"
          (let [law-status (fn [label] (status (get (proof/obligations artifact) (id label))))]
            (is (= [:refused :refused]
                   (mapv #(law-status (str "applied-is-final-1.apply-r1." %)) [1 2])))
            (is (= [:proven :proven]
                   (mapv #(law-status (str "balance-never-decreases.apply-r1." %)) [1 2])))))))))
