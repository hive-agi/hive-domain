(ns hive-domain.failure
  "The failures of an evidence bundle as stable `{:subject :reason}` pairs.

   A failure is a failed or refused entry. Its SUBJECT names what failed by
   ids the declaration owns: a machine, a law, a transition, an input, a tool.
   Its REASON is one keyword of `reasons`. Neither carries a run id, a
   timestamp, a temporary path or a generated theorem name, so the same defect
   on a re-run is the same pair and a consumer can deduplicate on it.

   Pure over bundle data: nothing here runs a tool."
  (:require [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def reasons
  "The closed set of failure reasons.

     :kernel-refused       the kernel refused, refuted or rejected an obligation
     :refuted              the backend answered a counterexample to a plain law
     :not-lowerable        an obligation lies outside the kernel's fragment
     :not-inductive        an invariant is not proven inductive
     :assumes-unproven     every obligation of an invariant is proven, but it
                           assumes a sibling that is not
     :tlc-violation        the model checker (recife, TLC) found a violated law
     :tlc-error            the model checker did not answer a verdict
     :mutant-survived      no law refutes a guard mutant
     :mutant-error         the mutant check of a machine did not answer
     :domain-exit          the machine itself has a reachable enabled step
                           that leaves its finite state domain
     :conformance-mismatch the record and the model disagree at a step
     :conformance-error    a conformance replay raised
     :no-traces            a conformance run replayed zero traces
     :no-steps             a conformance run replayed zero steps
     :bad-trace            a replayed trace is not a trace of the model
     :nondeterministic-trace the same trace replayed to different states
     :tool-unavailable     a tool is not on the classpath
     :identifier-collision the recife lowering refused a model whose laws
                           yield one component identifier"
  #{:kernel-refused :refuted :kernel-error :solver-budget :timeout
    :not-lowerable :not-inductive :assumes-unproven :tlc-violation :tlc-error
    :identifier-collision :domain-exit
    :mutant-survived :mutant-error :conformance-mismatch :conformance-error :no-traces
    :no-steps :bad-trace :nondeterministic-trace :tool-unavailable
    ;; :expected-violation          a law the spec declares expected violated
    ;;                              (`:expect`, with a reason) was violated;
    ;;                              the law stays :failed, verify passes it
    ;; :expected-violation-missing  a declared expected violation was not found
    :expected-violation :expected-violation-missing})

(def Subject
  [:map {:closed true}
   [:machine {:optional true} :qualified-keyword]
   [:law {:optional true} :qualified-keyword]
   [:transition {:optional true} :qualified-keyword]
   [:input {:optional true} :any]
   [:state {:optional true} :any]
   [:dropped {:optional true} :any]
   [:tool {:optional true} :keyword]])

(def Failure
  [:map {:closed true}
   [:subject Subject]
   [:reason (into [:enum] (sort reasons))]])

(defn- failure
  [subject reason]
  {:subject subject :reason reason})

(def ^:private status-reason
  "The failure reason of an obligation the kernel did not prove, by its status:
   a lowering that refused is `:not-lowerable`, and a kernel that raised is
   `:kernel-error` (a resource stop, never a refusal of the proof)."
  {:unsupported :not-lowerable
   :error :kernel-error})

(defn- obligation-reason
  "The failure reason an open obligation is recorded under: an obligation the
   kernel did not JUDGE (status `:error`: it ran out of heap, stack, budget or
   time) keeps the resource reason it carries, `:kernel-error`,
   `:solver-budget` or `:timeout`, never `:kernel-refused`; any other keeps the
   reason it was given when nothing else names it."
  [{:keys [status reason]}]
  (cond
    (and (= :error status) (not (contains? reasons reason))) :kernel-error
    (contains? reasons reason) reason
    :else (get status-reason status :kernel-refused)))

(defn proof-reason
  "Why the proof `result` does not prove its obligation, or nil when it does or
   there is no result: `:refuted` for a counterexample, why it was refused before
   the kernel saw it (such as `:nonlinear-product`), the resource stop, or
   `:kernel-refused`. The second may lie outside `reasons`."
  [{:keys [status reason refusal] :as result}]
  (case status
    (nil :proven) nil
    :refuted :refuted
    :unsupported (or (:reason refusal) reason :not-lowerable)
    (obligation-reason result)))

(defn- obligation-failure
  [machine invariant {:keys [transition input] :as obligation}]
  (failure (cond-> {:machine machine :law invariant}
             transition (assoc :transition transition)
             (some? input) (assoc :input input))
           (obligation-reason obligation)))

(defn- open-invariant-failures
  [machine invariant {:keys [status failing assumes-unproven]}]
  (when (not= :proven status)
    (cons (failure {:machine machine :law invariant}
                   (if (seq assumes-unproven) :assumes-unproven :not-inductive))
          (map #(obligation-failure machine invariant %) failing))))

(defn- inductive-failures
  [bundle]
  (for [[machine invariants] (:inductive bundle)
        [invariant report] invariants
        row (open-invariant-failures machine invariant report)]
    row))

(defn- law-failures
  "Each plain law that is `:unproven` and whose row says why. An invariant that a
   machine lists is left to `inductive-failures`. A temporal law, whose row lists
   its obligations, and one whose premise never holds are no failure. A reason
   outside `reasons` says why the law could not be stated to the kernel, so it is
   `:not-lowerable`."
  [bundle]
  (let [listed (into #{} (mapcat (comp keys :invariants)) (vals (:machines bundle)))]
    (for [[law {:keys [status reason obligations]}] (:laws bundle)
          :when (and (= :unproven status) reason (not= :vacuous-premise reason)
                     (nil? obligations) (not (contains? listed law)))]
      (failure {:law law} (get reasons reason :not-lowerable)))))

(defn- failed-law-ids
  "The ids of the machine's invariant and liveness entries that are `:failed`."
  [{:keys [invariants liveness]}]
  (for [[id {:keys [status]}] (concat invariants liveness)
        :when (= :failed status)]
    id))

(defn- expected-law-ids
  "The ids of the machine's entries that carry a declared `:expected` violation."
  [{:keys [invariants liveness]}]
  (set (for [[id entry] (concat invariants liveness) :when (:expected entry)] id)))

(defn- model-check-failures
  "A violated machine is one failure per `:failed` law it names, or one for the
   machine when no law is named. A failed law the spec expects violated is
   `:expected-violation`, never `:tlc-violation`."
  [bundle]
  (for [[machine {:keys [verdict]}] (:model-checks bundle)
        :when (= :violated verdict)
        :let [entries (get-in bundle [:machines machine])
              expected (expected-law-ids entries)]
        subject (or (seq (map (fn [law] {:machine machine :law law})
                              (failed-law-ids entries)))
                    [{:machine machine}])]
    (failure subject (if (expected (:law subject)) :expected-violation :tlc-violation))))

(defn- missing-expectation-failures
  "A declared expected violation the bundle does not hold as `:failed`: the run
   did not find it (or did not run), so the expectation is unmet."
  [bundle]
  (for [[machine {:keys [invariants liveness]}] (:machines bundle)
        [law {:keys [expected status]}] (concat invariants liveness)
        :when (and expected (not= :failed status))]
    (failure {:machine machine :law law} :expected-violation-missing)))

(defn- mutant-failures
  [bundle]
  (concat
   (for [[machine {:keys [unjustified]}] (:mutants bundle)
         {:keys [transition dropped]} unjustified]
     (failure {:machine machine :transition transition :dropped dropped}
              :mutant-survived))
   (for [[machine {:keys [negated]}] (:mutants bundle)
         {:keys [transition negated]} (:unjustified negated)]
     (failure {:machine machine :transition transition :dropped [:not negated]}
              :mutant-survived))))

(defn- domain-exit-failures
  "The original machine's own reachable domain exits: the state, the transition
   and the input are the subject, so a re-run of the same exit is the same
   pair."
  [bundle]
  (for [[machine {:keys [domain-exits]}] (:mutants bundle)
        {:keys [state transition input]} domain-exits]
    (failure (cond-> {:machine machine :transition transition}
               (some? input) (assoc :input input)
               (some? state) (assoc :state state))
             :domain-exit)))

(def ^:private conformance-reason
  {:mismatch :conformance-mismatch
   :error :conformance-error
   :no-traces :no-traces
   :no-steps :no-steps
   :bad-trace :bad-trace
   :nondeterministic-trace :nondeterministic-trace})

(defn- conformance-subject
  [machine {:keys [command]}]
  (cond-> {:machine machine} command (assoc :transition command)))

(defn- conformance-failures
  [bundle]
  (for [[machine {:keys [status] defect :failure}] (:conformance bundle)
        :when (= :failed status)]
    (failure (conformance-subject machine defect)
             (get conformance-reason (:reason defect) :conformance-error))))

(defn- tool-failures
  [bundle]
  (for [[tool {:keys [status]}] (:tools bundle)
        :when (= :unavailable status)]
    (failure {:tool tool} :tool-unavailable)))

(defn failures
  "Every failure of `bundle` as a sorted, de-duplicated vector of
   `{:subject :reason}`: refused or open obligations of machines and of plain
   laws, TLC violations, surviving mutants, the machine's own reachable domain
   exits, failed conformance runs, unavailable tools, and the pairs a run
   recorded under `:failures`."
  [bundle]
  (->> (concat (inductive-failures bundle)
               (law-failures bundle)
               (model-check-failures bundle)
               (missing-expectation-failures bundle)
               (mutant-failures bundle)
               (domain-exit-failures bundle)
               (conformance-failures bundle)
               (tool-failures bundle)
               (:failures bundle))
       distinct
       (sort-by (fn [{:keys [subject reason]}] (pr-str [(into (sorted-map) subject) reason])))
       vec))

(defn pairs
  "The set of `[subject reason]` of `failures`."
  [failures]
  (into #{} (map (juxt :subject :reason)) failures))

(m/=> proof-reason [:=> [:cat [:maybe :map]] [:maybe :keyword]])
(m/=> failures [:=> [:cat :map] [:vector Failure]])
(m/=> pairs [:=> [:cat [:sequential :map]] [:set :any]])
