(ns hive-domain.examples-outbound-test
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.examples.outbound :as outbound]
            [hive-domain.expr :as expr]
            [hive-domain.lower.ansatz :as lower]
            [hive-domain.machine :as machine]
            [hive-domain.mutate :as mutate]
            [hive-domain.proof :as proof]
            [hive-domain.transition :as transition]
            [hive-domain.workspace :as workspace]
            [hive-domain.kernel-skip :as kernel])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private machine-id :outbound/message)
(def ^:private broken-id :outbound/unfenced)
(def ^:private compiled (delay (outbound/compile-spec)))
(def ^:private broken (delay (domain/compile-domain outbound/defective-spec)))

(defn- initial []
  (get-in outbound/spec [:machines machine-id :initial]))

(defn- step [model id state input]
  (transition/step (get-in model [:transitions id]) state input))

(defn- stateful-check
  "The mutant port's own exhaustive check of one compiled machine."
  [compiled-machine]
  (#'mutate/default-check compiled-machine))

(defn- admitted [model]
  (step model :outbound/admit (initial) {:priority-class :bulk}))

(deftest admits-only-below-the-requested-class-threshold
  (let [model (get-in @compiled [:machines machine-id])
        state (initial)]
    (is (= {:frontline-agent 4 :office-human 3 :automated-transactional 2 :bulk 1}
           outbound/admission-thresholds))
    (doseq [[class threshold] outbound/admission-thresholds
            n (range (inc outbound/model-limit))
            :let [candidate (assoc state :live-count n)
                  input {:priority-class class}
                  expected (when (< n threshold)
                             (assoc candidate :priority-class class :admitted-at n
                                    :live-count (inc n) :attempts 1))]]
      (is (= expected (step model :outbound/admit candidate input))
          (pr-str [class threshold n])))
    (is (nil? (step model :outbound/admit (admitted model) {:priority-class :frontline-agent})))))

(deftest only-a-definitive-rejection-opens-the-next-attempt
  (let [model (get-in @compiled [:machines machine-id])
        queued (admitted model)
        send #(step model :outbound/start-send % {:epoch 0})
        rejected #(step model :outbound/provider-reject % {:next-status :queued :slots-released 0})
        failed #(step model :outbound/provider-reject % {:next-status :failed :slots-released 1})
        retry #(step model :outbound/retry % {})
        first-send (send queued)
        first-rejected (rejected first-send)
        second-send (-> first-rejected retry send)
        third-send (-> second-send rejected retry send)]
    (is (= {:attempts 1 :adapter-calls 0 :non-acceptances 0}
           (select-keys queued [:attempts :adapter-calls :non-acceptances])))
    (is (nil? (retry queued)))
    (is (nil? (retry first-send)))
    (is (nil? (send first-send)))
    (is (nil? (failed first-send)))
    (is (nil? (send first-rejected)))
    (is (nil? (rejected first-rejected)) "a duplicate rejection consumes no pending call")
    (is (= [[:sending 1 1 0] [:sending 2 2 1] [:sending 3 3 2]]
           (mapv (juxt :status :attempts :adapter-calls :non-acceptances)
                 [first-send second-send third-send])))
    (is (nil? (rejected third-send)))
    (is (= [:failed 3 3 3 0]
           ((juxt :status :attempts :adapter-calls :non-acceptances :live-count)
            (failed third-send))))))

(deftest terminal-statuses-absorb-later-commands
  (let [model (get-in @compiled [:machines machine-id])
        queued (admitted model)
        sending (step model :outbound/start-send queued {:epoch 0})
        rejected {:next-status :queued :slots-released 0}
        send-again (fn [pending]
                     (->> (step model :outbound/provider-reject pending rejected)
                          (#(step model :outbound/retry % {}))
                          (#(step model :outbound/start-send % {:epoch 0}))))
        terminal-states [(step model :outbound/provider-accept sending {})
                         (step model :outbound/cancel queued {})
                         (step model :outbound/expire queued {})
                         (step model :outbound/provider-reject (-> sending send-again send-again)
                               {:next-status :failed :slots-released 1})]]
    (is (= [:sent :cancelled :expired :failed] (mapv :status terminal-states)))
    (doseq [state terminal-states]
      (is (= 0 (:live-count state)))
      (doseq [{:keys [transition input]} (transition/moves model)]
        (let [actual (step model transition state input)]
          (is (= (when (= :outbound/epoch-bump transition) (assoc state :current-epoch 1))
                 actual)
              (pr-str [(:status state) transition input])))))))

(deftest a-stale-token-is-a-reachable-counterexample-in-the-defective-machine
  (let [model (get-in @compiled [:machines machine-id])
        unfenced (get-in @broken [:machines broken-id])
        queued (admitted model)
        bumped (step model :outbound/epoch-bump queued {})
        fenced? #(expr/evaluate (get-in outbound/spec [:laws :outbound/fenced-start :assert])
                                {:state %})]
    (is (nil? (step model :outbound/start-send bumped {:epoch 0})))
    (let [wrong (step unfenced :outbound/start-send bumped {:epoch 0})]
      (is (= [:sending 0 1 1] ((juxt :status :epoch :epoch-at-start :current-epoch) wrong)))
      (is (false? (fenced? wrong))))
    (is (= [:sending 1 1]
           ((juxt :status :epoch :epoch-at-start)
            (step model :outbound/start-send bumped {:epoch 1}))))
    (testing "a leader change after start does not retroactively break the fence"
      (let [sending (step model :outbound/start-send queued {:epoch 0})
            after-bump (step model :outbound/epoch-bump sending {})]
        (is (= [:sending 0 0 1] ((juxt :status :epoch :epoch-at-start :current-epoch) after-bump)))
        (is (true? (fenced? after-bump)))))))

(def ^:private admitted-queued
  [:and [:= [:get [:var :state] :status] :queued] [:>= [:get [:var :state] :admitted-at] 0]])

(defn- law-violations
  "Invariant id -> violating reachable states of `compiled-machine`, by the
   exhaustive check the mutant port runs."
  [compiled-machine]
  (let [{:keys [ok? invariant-violations left-domain]}
        (stateful-check compiled-machine)]
    {:ok? ok? :left-domain (count left-domain)
     :violations (frequencies (map :invariant invariant-violations))
     :first (first (sort-by (juxt (comp :attempts :state) (comp str :state))
                            invariant-violations))}))

(deftest no-outbound-guard-mutant-is-unjustified
  ;; Before :outbound/ended-reserves-no-attempt, retry with `admitted-queued`
  ;; dropped survived every law (48 new moves from :cancelled and :expired
  ;; states, none a self-loop) and was the one :unjustified survivor.
  (let [model (get-in @compiled [:machines machine-id])
        survivors (mutate/unjustified model)
        {:keys [unjustified equivalent refusal]} (mutate/classify model survivors)]
    (is (= 24 (count (mutate/guard-mutants model))))
    (is (= [] (mapv (juxt :transition :dropped) unjustified)))
    (is (nil? refusal))
    (is (= 15 (count equivalent)))
    (is (every? #{:stutter-only} (map :class equivalent)))
    (is (not-any? #(and (= :outbound/retry (:transition %)) (= admitted-queued (:dropped %)))
                  survivors))))

(deftest the-retry-mutant-is-killed-by-the-ended-message-law
  (let [model (get-in @compiled [:machines machine-id])
        mutant (some #(when (and (= :outbound/retry (:transition %))
                                 (= admitted-queued (:dropped %)))
                        (:machine %))
                     (mutate/guard-mutants model))
        {:keys [ok? left-domain violations first]} (law-violations mutant)]
    (is (some? mutant))
    (is (false? ok?))
    (is (= 0 left-domain) "killed by the law, not by leaving the state domain")
    (is (= {:outbound/ended-reserves-no-attempt 48} violations))
    (is (= {:status :cancelled :attempts 2 :attempts-at-status 1 :adapter-calls 1}
           (select-keys (:state first) [:status :attempts :attempts-at-status :adapter-calls])))))

(deftest a-retry-without-the-queued-check-is-refused-at-the-ended-message-law
  (let [twin (get-in (domain/compile-domain outbound/retry-after-end-spec)
                     [:machines :outbound/retry-after-end])
        model (get-in @compiled [:machines machine-id])
        queued (admitted model)
        rejected (-> (step model :outbound/start-send queued {:epoch 0})
                     (#(step model :outbound/provider-reject % {:next-status :queued :slots-released 0})))
        expired (step model :outbound/expire rejected {})
        law #(expr/evaluate (get-in outbound/spec [:laws :outbound/ended-reserves-no-attempt :assert])
                            {:state %})]
    (testing "the correct machine refuses to retry an expired message"
      (is (= [:expired 1 1] ((juxt :status :attempts :attempts-at-status) expired)))
      (is (nil? (step model :outbound/retry expired {}))))
    (testing "the twin reserves a second attempt for it, and the law is false there"
      (let [wrong (step twin :outbound/retry expired {})]
        (is (= [:expired 2 1] ((juxt :status :attempts :attempts-at-status) wrong)))
        (is (false? (law wrong)))))
    (testing "the exhaustive check refuses the twin at that law and at no other"
      (let [{:keys [ok? left-domain violations]} (law-violations twin)]
        (is (false? ok?))
        (is (= 0 left-domain))
        (is (= {:outbound/ended-reserves-no-attempt 48} violations))))
    (testing "the correct machine keeps the law on every reachable state"
      (is (= {:ok? true :left-domain 0 :violations {} :first nil}
             (law-violations model))))))

(deftest each-machine-lowers-the-same-init-and-step-obligations
  (doseq [[artifact id] [[@compiled machine-id] [@broken broken-id]]
          :let [moves (transition/moves (get-in artifact [:machines id]))
                obligations (vals (proof/machine-obligations artifact))]]
    (is (= (set (get-in outbound/spec [:machines machine-id :invariants]))
           (set (map :invariant obligations))))
    (doseq [[law entries] (group-by :invariant obligations)]
      (is (= 1 (count (filter #(= :inductive-init (:kind %)) entries))) (str law))
      (is (= (set moves) (set (map #(select-keys % [:transition :input])
                                   (filter #(= :inductive-step (:kind %)) entries)))) (str law)))
    (is (= {:lowered (count obligations)}
           (frequencies (map (comp :status lower/lower) obligations))))))

(def ^:private test-ns 'hive-domain.examples-outbound-test)

(defn- generated-var [name]
  (ns-resolve test-ns name))

(defn- emit! [record-name declaration options]
  (binding [*ns* (the-ns test-ns)]
    ;; The macro sees the same literal data that goes into the proof; there
    ;; is no separately maintained source body and expansion does not prove.
    (eval (list 'hive-domain.machine/defmachine record-name declaration options))))

(defn- runtime-agreement! [record-name model]
  (let [construct (generated-var (symbol (str "->" record-name)))
        init (generated-var (symbol (str "initial-" record-name)))
        states (conj (:state-domain model) (assoc (initial) :live-count -1))]
    (is (= (initial) (:state (init))))
    (doseq [[id rule] (:transitions model)
            :let [method (generated-var (symbol (name id)))
                  inputs (conj (:input-domain rule) ::not-declared)
                  mismatch (first (for [state states, input inputs
                                        :let [expected (transition/step rule state input)
                                              actual (method (construct state) input)]
                                        :when (not= expected actual)]
                                    {:state state :input input :expected expected :actual actual}))]]
      (is (nil? mismatch) (pr-str [id mismatch])))))

(deftest generated-record-matches-the-transition-interpreter
  (binding [*err* (java.io.StringWriter.)]
    (emit! 'OutboundRecord {:domain outbound/spec :machine machine-id} {}))
  (runtime-agreement! 'OutboundRecord (get-in @compiled [:machines machine-id])))

(defn- fresh-proof-ids [spec]
  ;; The warm kernel remembers theorem names. Rename machine selectors (the
  ;; namespace of their proof obligations) without changing the model.
  (let [suffix (str "-" (System/nanoTime))]
    (update spec :machines
            (fn [machines]
              (into {} (map (fn [[id model]]
                              [(keyword (namespace id) (str (name id) suffix)) model]))
                    machines)))))

(defn- kernel-evidence! [backend store]
  (let [spec (fresh-proof-ids outbound/spec)
        id (ffirst (:machines spec))
        declaration {:domain spec :machine id}
        artifact (domain/compile-domain (machine/declaration-spec declaration))
        proved (proof/prove! artifact backend)
        report (get-in proved [:report :assurance :inductive id])
        bundle (evidence/bundle proved {:module "outbound" :versions (workspace/tool-versions)})
        file (io/file store "outbound.evidence.edn")
        laws (get-in spec [:machines id :invariants])]
    (is (= (zipmap laws (repeat {:status :proven :obligations 14})) report) (pr-str report))
    (is (= [] (evidence/audit bundle)))
    (evidence/write! file bundle)
    (let [stored (evidence/read file)
          verified (evidence/verify artifact backend stored)]
      (is (= bundle stored))
      (is (true? (:ok? verified)) (pr-str (dissoc verified :certificates)))
      ;; 7 invariants x 14 obligations (init + 13 moves).
      (is (= {:valid 98} (frequencies (vals (:certificates verified))))))
    (emit! 'ProvenOutbound declaration {:evidence-file (str file) :on-stale :error})
    (let [constructor (generated-var 'initial-ProvenOutbound)
          stamp (machine/layer-stamp constructor)
          statuses #(update-vals % :status)
          admit (generated-var 'admit)]
      (is (= :current (:hive.proof/currency stamp)))
      (is (= (:spec-hash bundle) (:declaration-hash stamp)))
      (is (= (zipmap laws (repeat :proven)) (statuses (:invariants stamp))))
      (is (= {:outbound/eventually-terminal :unproven} (statuses (:liveness stamp))))
      (is (= stamp (machine/layer-stamp admit)))
      (runtime-agreement! 'ProvenOutbound (get-in artifact [:machines id])))))

(defn- kernel-refusal! [backend]
  (let [spec (fresh-proof-ids outbound/defective-spec)
        id (ffirst (:machines spec))
        proved (proof/prove! (domain/compile-domain spec) backend)
        report (get-in proved [:report :assurance :inductive id])
        fence (get report :outbound/fenced-start)]
    (testing "the other laws are proven only under the fence, and name it"
      (is (= #{{:status :open :obligations 14 :assumes-unproven [:outbound/fenced-start]}}
             (set (vals (dissoc report :outbound/fenced-start))))))
    (is (= :open (:status fence)))
    ;; the kernel refuses the defect's step: :rejected :kernel-refused, never
    ;; :error, which is kept for a resource stop
    (is (= (set (for [token [0 1]]
                  {:kind :inductive-step :transition :outbound/start-send
                   :input {:epoch token} :status :rejected
                   :reason :kernel-refused}))
           (set (map #(dissoc % :law) (:failing fence))))
        (pr-str fence))))

(deftest ^:kernel live-kernel-evidence-stamps-the-correct-machine-and-refuses-the-defect
  (let [store (.toFile (Files/createTempDirectory "hive-outbound-evidence"
                                                 (make-array FileAttribute 0)))]
    (try
      (if-let [ports (workspace/ansatz-ports store)]
        (let [backend (proof/ansatz-backend ports)]
          (kernel-evidence! backend store)
          (kernel-refusal! backend))
        (kernel/skip! "outbound proof evidence was not measured"))
      (finally
        (doseq [file (reverse (file-seq store))] (io/delete-file file))))))
