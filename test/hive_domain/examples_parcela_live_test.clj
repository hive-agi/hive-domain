(ns hive-domain.examples-parcela-live-test
  "The parcela example through the REAL hive-ansatz ports and Ansatz kernel.
   The correct machine is proven once (9 invariants x 14 inductive
   obligations, 16 step laws); its bundle stamps the record `defmachine`
   emits. For the defective machine only the obligations of `edit-details`
   are sent to the kernel, which is where the defect is. Without hive-ansatz
   and the kernel on the classpath the test says it measured nothing; see
   `proof-ansatz-live-test` for how to put them there. A theorem name is
   installed in the kernel environment of the JVM, so each run proves under
   fresh ids."
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.examples.parcela :as parcela]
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

(def ^:private test-ns 'hive-domain.examples-parcela-live-test)

(defn- temp-dir ^java.io.File [prefix]
  (.toFile (Files/createTempDirectory prefix (make-array FileAttribute 0))))

(defn- fresh-run [] (str "parcela" (System/nanoTime)))

(deftest ^:kernel the-kernel-proves-the-parcela-machine-and-stamps-its-record
  (let [store (temp-dir "hive-domain-parcela-evidence")
        ports (workspace/ansatz-ports store)]
    (if-not ports
      (kernel/skip! "the parcela proofs were not measured")
      (let [run (fresh-run)
            id #(keyword run %)
            machine-id (id "machine")
            declaration {:domain (parcela/spec run) :machine machine-id}
            artifact (domain/compile-domain (machine/declaration-spec declaration))
            proven (proof/prove! artifact (proof/ansatz-backend ports))
            report (get-in proven [:report :assurance :inductive machine-id])
            bundle (evidence/bundle proven {:module "parcela"
                                            :versions (workspace/tool-versions)})
            file (io/file store "parcela.evidence.edn")
            record (symbol (str "Parcela" (subs run 7)))]
        (testing "every invariant is inductive: init and 13 steps each"
          (is (= (zipmap (map id parcela/invariant-labels)
                         (repeat {:status :proven :obligations 14 :failing []}))
                 (update-vals report #(update % :failing vec)))))
        (testing "every step law is proven"
          (let [steps (select-keys (:proofs proven)
                                   (keys (parcela/step-laws (parcela/spec run) machine-id)))]
            (is (= 16 (count steps)))
            (is (every? #{:proven} (map :status (vals steps))) (pr-str (update-vals steps :status)))))
        (testing "the invariants as plain laws over arbitrary states are not proven:
                  only their inductive form is"
          ;; the kernel refuses them: :rejected :kernel-refused, never :error
          (is (every? #{:rejected}
                      (map #(get-in proven [:proofs (id %) :status]) parcela/invariant-labels)))
          (is (every? #{:kernel-refused}
                      (map #(get-in proven [:proofs (id %) :reason]) parcela/invariant-labels))))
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
            (is (= (zipmap (map id parcela/invariant-labels) (repeat :proven))
                   (update-vals (:invariants stamp) :status)))
            (is (= :unproven (get-in stamp [:liveness (id "eventually-published") :status]))))
          (testing "the record steps exactly like the model"
            (doseq [[transition-id step] transitions
                    state state-domain
                    input (:input-domain step)
                    :let [method (ns-resolve test-ns (symbol (name transition-id)))]]
              (is (= (transition/step step state input) (method (construct state) input))
                  (pr-str [transition-id state input])))))))))

(deftest ^:kernel the-kernel-refuses-the-stale-edit-at-edit-details
  (let [ports (workspace/ansatz-ports (temp-dir "hive-domain-parcela-defect"))]
    (if-not ports
      (kernel/skip! "the parcela defect was not measured")
      (let [run (fresh-run)
            id #(keyword run %)
            artifact (refused/exits-only (parcela/defective-spec run))
            prove (:prove (proof/ansatz-backend ports))
            status (fn [obligation] (:status (prove (lower/lower obligation))))
            edits (filter #(= (id "edit-details") (:transition %))
                          (vals (proof/machine-obligations artifact)))
            by-invariant (update-vals (group-by :invariant edits)
                                      #(set (map (juxt :input status) %)))
            ;; the prover's rejection is a refusal, never an error
            refused #{[{:amount 1} :refused] [{:amount 2} :refused] [{:amount 3} :refused]}
            closed #{[{:amount 1} :proven] [{:amount 2} :proven] [{:amount 3} :proven]}]
        (testing "the invariants the stale open status breaks are refused at every input"
          (is (= {(id "counted-is-received") refused
                  (id "ledger-only-after-received") refused}
                 (select-keys by-invariant [(id "counted-is-received")
                                            (id "ledger-only-after-received")]))))
        (testing "the other invariants survive edit-details"
          (is (every? #{closed}
                      (vals (dissoc by-invariant (id "counted-is-received")
                                    (id "ledger-only-after-received"))))))
        (testing "the step law of edit-details is refused at every input"
          (is (= {:refused 3}
                 (frequencies
                  (for [n [1 2 3]]
                    (status (get (proof/obligations artifact)
                                 (id (str "received-is-final.edit-details." n)))))))))))))
