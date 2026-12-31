(ns hive-domain.proto-chain
  "The proto-first chain, end to end, on one hand-written proto file
   (test/fixtures/proto/chain/handover.proto): messages with protovalidate
   rules and the behaviour options, then the neutral type core and its
   projections, the DomainSpec and its machine, check-machine, the explorer,
   guard mutants, the recife model check, the kernel proofs, the evidence
   bundle with its stamp per law, the `defmachine` record and the exported
   cases; then an RPC contract option and its companion protobuf-JSON tree
   through four kernel-proven `defrefined` side conditions. `run` answers one
   row per stage; `print-table` prints them.

   A stage whose tool is not on the classpath (recife, the Ansatz kernel) is
   reported `:skipped` with its reason, never as a pass. Run every stage with

     mkdir -p classes
     hive-clj -J-Xmx2g -J-Dhive.kg.backend=datascript
              -M:test:test-tla:test-kernel:recife-test
              -n hive-domain.proto-chain-test -n hive-domain.proto-refinement-test"
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [hive-domain.adapter.malli :as malli-adapter]
            [hive-domain.adapter.quint :as quint]
            [hive-domain.adapter.typed :as typed]
            [hive-domain.boundary :as boundary]
            [hive-domain.case-export :as cases]
            [hive-domain.check-machine :as check-machine]
            [hive-domain.core :as domain]
            [hive-domain.core.type :as type]
            [hive-domain.deadlock :as deadlock]
            [hive-domain.evidence :as evidence]
            [hive-domain.failure :as failure]
            [hive-domain.machine :as machine]
            [hive-domain.mutate :as mutate]
            [hive-domain.proof :as proof]
            [hive-domain.examples.refine :as refine]
            [hive-domain.refine.lower :as refined]
            [hive-domain.proto :as proto]
            [hive-domain.prove :as prove]
            [hive-domain.recife-port :as recife-port]
            [hive-domain.stateful :as stateful]
            [hive-domain.transition :as transition]
            [hive-domain.workspace :as workspace]
            [hive-test.stateful :as explorer])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def proto-root "test/fixtures/proto/chain")
(def proto-file "handover.proto")
(def machine-id :handover/machine)

(defn- temp-dir ^java.io.File [prefix]
  (.toFile (Files/createTempDirectory prefix (make-array FileAttribute 0))))

(defn config
  "The transpile config of `proto-file` under `root`."
  [root]
  {:project-dir (.getAbsolutePath (temp-dir "hive-domain-proto-chain"))
   :proto-paths [(.getCanonicalPath (io/file root)) (.getCanonicalPath (io/file "proto"))]
   :files [proto-file]
   :namespace 'hive-domain.generated.proto-chain
   :tooling? false
   :domain-id :handover/v1
   :domain-version "0.1.0"})

(defn- row [stage ok? stamp established]
  {:stage stage :ok? (boolean ok?) :stamp stamp :established established})

;; --- stages ------------------------------------------------------------------

(defn- generated-stage [spec]
  (let [state (get-in spec [:types :handover/state :schema])]
    (row :proto->domain-spec (and (contains? (:machines spec) machine-id) (= 4 (count (:laws spec))))
         :generated
         {:types (count (:types spec)) :laws (count (:laws spec))
          :transitions (count (get-in spec [:machines machine-id :transitions]))
          :state-schema state})))

(defn- projection-stage [spec]
  (let [types (malli-adapter/types-of spec)
        state (get types :handover/state)
        opaque (into {} (keep (fn [[id t]] (when (seq (type/opaque-parts t)) [id t]))) types)
        round-trip (every? (fn [[id t]] (= (get-in spec [:types id :schema]) (malli-adapter/lower t))) types)
        module (quint/module-text "handover" types)]
    (row :neutral-type+projections
         (and (empty? opaque) round-trip (empty? (typed/refusals state)) (str/includes? module "HandoverState"))
         :projected
         {:neutral-kinds (frequencies (map :kind (vals types))) :opaque (keys opaque)
          :malli-round-trip round-trip :typed (typed/lower state types)
          :quint-bytes (count module)})))

(defn- check-stage [spec]
  (let [normal (domain/normalize spec)
        violations (check-machine/violations normal)
        report (get (check-machine/report normal) machine-id)]
    (row :check-machine (empty? violations) :checked
         {:violations violations :bounded (get-in report [:bounded-checks :ran])})))

(defn- twin-stage
  "The defective twin: Contest forgets to clear the declared amount."
  []
  (let [dir (temp-dir "hive-domain-proto-chain-twin")
        text (slurp (io/file proto-root proto-file))]
    (spit (io/file dir proto-file) (str/replace text "{:status :open, :declared 0}" "{:status :open}"))
    (spit (io/file dir "confirm-tree.json")
          (slurp (io/file proto-root "confirm-tree.json")))
    (let [refused (try (proto/transpile! (config (.getPath dir))) nil
                       (catch clojure.lang.ExceptionInfo error (ex-data error)))
          reasons (map (juxt :subject :reason) (:errors refused))]
      (row :defective-twin-refused (seq reasons) :refused {:refusals (vec reasons)}))))

(defn- explorer-stage [spec compiled]
  (let [m (get-in compiled [:machines machine-id])
        declared (assoc m :initial (get-in (domain/normalize spec) [:machines machine-id :initial]))
        result (explorer/check (stateful/machine m))
        dead (deadlock/undeclared-dead-ends declared)
        mutants (mutate/unjustified m)]
    (row :explorer+mutants (and (:ok? result) (empty? (:states dead)) (empty? mutants)) :tested
         {:states (:states result) :undeclared-dead-ends (:states dead)
          :boundary-cases (count (boundary/machine-boundary-cases m))
          :guard-mutants (count (mutate/guard-mutants m)) :unjustified (count mutants)})))

(defn- model-check-stage [gathered]
  (let [tool (get-in gathered [:tools :recife])
        entry (get-in gathered [:model-checks machine-id])]
    (if (= :unavailable (:status tool))
      (row :model-check true :skipped {:reason (:reason tool)})
      (row :model-check (= :ok (:verdict entry)) :model-checked
           (select-keys entry [:verdict :distinct-states :options :laws])))))

(defn- kernel-stage [proven ports]
  (if-not ports
    (row :kernel-proofs true :skipped {:reason "hive-ansatz and the Ansatz kernel are not on the classpath"})
    (let [inductive (get-in proven [:report :assurance :inductive machine-id])]
      (row :kernel-proofs (every? #{:proven} (map :status (vals inductive))) :proven
           {:inductive (update-vals inductive #(select-keys % [:status :obligations]))
            :obligations (frequencies (map :status (vals (:proofs proven))))}))))

(defn- only-recife-absent?
  "True when `failures` is not empty and every one of them is the recife tool
   being absent from the classpath."
  [failures]
  (and (seq failures)
       (every? #(= {:subject {:tool :recife} :reason :tool-unavailable} %) failures)))

(defn- bundle-stage
  "The evidence bundle row. When the model-check stage is `:skipped` and the only
   failure the bundle holds is the absence of recife, the row does not claim a
   failure: its stamp is `:model-check-skipped`, not `:verified` (no law is
   model-checked) and not `:failures`. Every other failure still fails the row."
  [bundle verified model-check-stamp]
  (let [verdict (evidence/run-verdict bundle)
        skipped? (and (= :skipped model-check-stamp)
                      (= :failures verdict)
                      (only-recife-absent? (failure/failures bundle)))
        reverify-ok? (or (:ok? verified true)
                         (and skipped? (= :failures (:reason verified))
                              (only-recife-absent? (:failures verified))))]
    (row :evidence-bundle
         (and (nil? (evidence/explain bundle)) (empty? (evidence/audit bundle)) reverify-ok?)
         (if skipped? :model-check-skipped verdict)
         {:spec-hash (:spec-hash bundle)
          :laws (update-vals (:laws bundle) :status)
          :machine (update-vals (get-in bundle [:machines machine-id]) #(update-vals % :status))
          :certificates (count (:certificates bundle))
          :reverify (when verified (select-keys verified [:ok? :reason]))})))

(defn- record-stage
  "The `defmachine` record of the proto's machine, stamped from `bundle`. It is
   defined in a namespace of its own that refers nothing: its methods are named
   after the RPCs, and `declare` is one of them."
  [spec bundle compiled]
  (let [file (io/file (temp-dir "hive-domain-proto-chain-evidence") "handover.evidence.edn")
        declaration {:domain spec :machine machine-id}
        record-ns (create-ns 'hive-domain.proto-chain.record)]
    (evidence/write! file bundle)
    (binding [*ns* record-ns]
      (eval (list 'hive-domain.machine/defmachine 'Handover declaration
                  {:evidence-file (.getPath file) :on-stale :error})))
    (let [construct (ns-resolve record-ns '->Handover)
          stamp (machine/layer-stamp construct)
          {:keys [transitions state-domain]} (get-in compiled [:machines machine-id])
          agrees (every? true? (for [[id step] transitions state state-domain input (:input-domain step)]
                                 (= (transition/step step state input)
                                    ((ns-resolve record-ns (symbol (name id))) (construct state) input))))]
      (row :defmachine-stamp (and (= :current (:hive.proof/currency stamp)) agrees)
           (:hive.proof/currency stamp)
           {:invariants (update-vals (:invariants stamp) :status)
            :liveness (update-vals (:liveness stamp) :status)
            :record-steps-like-model agrees}))))

(defn- refinement-stage
  "The RPC's authored protobuf-JSON tree, discharged by the kernel when
   available. The bundle and stamped defrefined function are derived only
   from the proto tree, never from a hand-written Clojure triple."
  [spec ports]
  (let [{:keys [triple contract] :as authored}
        (get-in spec [:metadata :proto/refinements :handover/confirm])
        vars {:declared :int :confirmed :int}
        obligations (refine/obligations {:types (:types spec) :vars vars} triple)
        backend (when ports (proof/ansatz-backend ports))
        results (when backend (into (sorted-map)
                                    (map (fn [[id ob]] [id (proof/attempt backend ob)]))
                                    obligations))
        laws (into (sorted-map)
                   (map (fn [[id ob]]
                          [id {:kind :refinement :params {} :assert (:expression ob)}]))
                   obligations)
        bundle (when backend
                 (evidence/bundle {:domain spec :laws laws :machines {} :proofs results}
                                  {:module "handover-refinement"}))
        _ (when (and backend
                     (not= (count obligations) (count (:certificates bundle))))
            (throw (ex-info "Missing refinement certificates"
                            {:error :hive-domain.proto-chain/missing-refinement-certificate})))
        _ (when (and backend
                     (not (every? (fn [[id cert]]
                                    (and (= id (:law-id cert))
                                         (true? ((:verify backend) cert))))
                                  (:certificates bundle))))
            (throw (ex-info "Refinement certificates did not reverify"
                            {:error :hive-domain.proto-chain/refinement-certificate})))
        opts (cond-> {:domain spec :vars vars
                      :values {:declared [0 1 2] :confirmed [0 1 2]}}
               bundle (assoc :bundle bundle
                             :require-stamp :proven
                             :rules-proof {:rule-table-hash (refined/rule-table-hash)
                                           :certificate refined/rules-certificate})
               (nil? bundle) (assoc :require-stamp :unproven))
        attempt (try (let [record-ns (create-ns 'hive-domain.proto-chain.refined)
                           _ (binding [*ns* record-ns]
                               (clojure.core/refer 'clojure.core)
                               (eval (:form (refined/expansion 'confirm-from-proto triple opts))))
                           f (ns-resolve record-ns 'confirm-from-proto)
                           stamps (refined/stamps f triple)]
                       {:function f :stamps stamps
                        :agrees (every? (fn [n] (= n (f n))) [1 2])})
                     (catch clojure.lang.Compiler$CompilerException e
                       {:refusal (ex-data (.getCause e))})
                     (catch clojure.lang.ExceptionInfo e {:refusal (ex-data e)}))
        status (if ports :proven :unproven)
        proven? (if ports
                  (and (= (count obligations) (count (filter #(= :proven (:status %))
                                                             (vals results))))
                       (= (count obligations) (count (:stamps attempt)))
                       (every? #(= :proven (:status %)) (vals (:stamps attempt))))
                  (and (= (count obligations) (count (:stamps attempt)))
                       (every? #(= :unproven (:status %)) (vals (:stamps attempt)))))
        twin-file (io/file (temp-dir "hive-domain-refinement-twin") "confirm-tree.json")
        _ (spit twin-file
                (str/replace (slurp (io/file proto-root "confirm-tree.json"))
                             "\"stmt\": { \"skip\": {} }"
                             "\"stmt\": { \"assign\": { \"bindings\": { \":confirmed\": \"0\" } } }"))
        twin-proto (io/file (.getParentFile twin-file) proto-file)
        _ (spit twin-proto (slurp (io/file proto-root proto-file)))
        wrong (get-in (:domain (proto/transpile! (config (.getParent twin-file))))
                      [:metadata :proto/refinements :handover/confirm :triple])
        twin (try (refined/expansion 'confirm-defect wrong
                                      {:domain spec :values {:declared [0 1 2]
                                                             :confirmed [0 1 2]}
                                       :require-stamp :unproven})
                  nil
                  (catch clojure.lang.ExceptionInfo e (ex-data e)))]
    [(row :proto->refinement-tree
          (and (map? authored) (= 4 (count obligations)) (:agrees attempt) proven?)
          status
          {:contract contract :conditions (count obligations)
           :stamps (frequencies (map :status (vals (:stamps attempt))))
           :rules (frequencies (map :rules (vals (:stamps attempt))))
           :agrees (:agrees attempt) :refusal (:refusal attempt)})
     (row :defective-refinement-refused
          (and (= :refine-lower/refuted (:reason twin))
               (:obligation twin) (:counterexample twin))
          :refused (select-keys twin [:reason :obligation :counterexample]))]))

(defn- cases-stage [compiled]
  (let [{:keys [header] :as export} (cases/export-cases compiled machine-id)]
    (row :exported-cases (:exhaustive? header) :exported
         {:count (count (:cases export)) :spec-hash (:spec-hash header)})))

;; --- the chain ---------------------------------------------------------------

(defn run
  "Every stage of the chain over the proto under `proto-root`, as rows
   `{:stage :ok? :stamp :established}`, in order."
  []
  (let [spec (:domain (proto/transpile! (config proto-root)))
        compiled (domain/compile-domain spec)
        ports (workspace/ansatz-ports (temp-dir "hive-domain-proto-chain-certs"))
        model-check (recife-port/port (io/file "classes"))
        gathered (prove/gather compiled {:model-check model-check :mutants mutate/unjustified}
                               {:versions (workspace/tool-versions)})
        proven (if ports (proof/prove! compiled (proof/ansatz-backend ports)) compiled)
        bundle (evidence/bundle proven (assoc gathered :module "handover"))
        verified (when ports (evidence/verify proven (proof/ansatz-backend ports) bundle))
        model-check-row (model-check-stage gathered)
        refinement-rows (refinement-stage spec ports)]
    [(generated-stage spec)
     (projection-stage spec)
     (check-stage spec)
     (explorer-stage spec compiled)
     model-check-row
     (kernel-stage proven ports)
     (bundle-stage bundle verified (:stamp model-check-row))
     (record-stage spec bundle compiled)
     (cases-stage compiled)
     (first refinement-rows)
     (second refinement-rows)
     ;; last: a refused transpile leaves the Malli registry without the
     ;; handover types the stages above look up.
     (twin-stage)]))

(defn print-table
  "Print one line per stage: verdict, stage, stamp, then what it established."
  [rows]
  (doseq [{:keys [stage ok? stamp established]} rows]
    (println (format "%-4s %-26s %-15s %s" (if ok? "ok" "FAIL") (name stage) (pr-str stamp)
                     (pr-str established)))))
