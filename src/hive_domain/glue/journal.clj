(ns hive-domain.glue.journal
  "Check a driver journal from the compiled spec and the reviewed table alone.
   It replays `transition/step` and the reviewed rows; it shares no settlement
   code with the driver. An accepted journal is one the reviewed machine allows.
   It is not evidence that a leaf did what it reported, and a refusal in it is
   not checked for being justified."
  (:require [hive-domain.glue :as glue]
            [hive-domain.glue.data :as data]
            [hive-domain.machine :as machine]
            [hive-domain.transition :as transition]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private intent-keys
  [:intent-id :base-version :transition :input :effects :direction :deadline-ns])

(defn- successor [{:keys [rules]} state {:keys [transition input]}]
  (when-let [rule (get rules transition)]
    (let [next-state (transition/step rule state input)]
      (when (and next-state (transition/in-state-domain? rule next-state))
        next-state))))

(defn- reviewed [context row] (get-in context [:reviewed (:transition row)]))

(defn- reviewed-effects [context row]
  (let [effect (:effect (reviewed context row))]
    (if (= :pure effect) [] [effect])))

(defn- same-intent? [row intent]
  (and intent (= (select-keys row intent-keys) (select-keys intent intent-keys))))

(def ^:private in-order
  [:intent-out-of-order (fn [_ ledger row] (= (:next-id ledger) (:intent-id row)))])

(def ^:private decision
  "What must hold for a row that starts a step, in the order it is reported."
  [in-order
   [:after-quarantine (fn [_ ledger _] (not (:quarantined? ledger)))]
   [:while-in-flight (fn [_ ledger _] (nil? (:pending ledger)))]
   [:stale-version (fn [_ ledger row] (= (:version ledger) (:base-version row)))]
   [:unknown-transition (fn [context _ row] (some? (reviewed context row)))]
   [:direction-not-reviewed (fn [context _ row] (= (:direction (reviewed context row)) (:direction row)))]
   [:effects-not-reviewed (fn [context _ row] (= (reviewed-effects context row) (:effects row)))]
   [:not-enabled (fn [context ledger row] (some? (successor context (:state ledger) row)))]])

(def ^:private in-flight
  [:not-in-flight (fn [_ ledger row] (same-intent? row (:pending ledger)))])

(def ^:private after-dispatch
  [in-flight
   [:before-dispatch (fn [_ ledger row] (contains? (:dispatched ledger) (:intent-id row)))]])

(def ^:private failure-step
  [:failure-step-not-reviewed
   (fn [context _ row]
     (= (select-keys (:failure (reviewed context row)) [:transition :input]) (:failure-step row)))])

(def ^:private checks
  "Kind of row -> its [reason predicate] pairs; a predicate gets the context,
   the ledger before the row, and the row."
  {:reserved decision
   :pure decision
   :dispatched [in-flight
                [:dispatched-twice (fn [_ ledger row] (not (contains? (:dispatched ledger) (:intent-id row))))]]
   :ack after-dispatch
   :failure (conj after-dispatch failure-step)
   :ambiguous (conj after-dispatch failure-step)
   :expired [in-flight failure-step]
   :unreported after-dispatch
   :fenced-late [[:never-dispatched (fn [_ ledger row]
                                      (same-intent? row (get (:dispatched ledger) (:intent-id row))))]
                 [:still-in-flight (fn [_ ledger row]
                                     (not= (:intent-id row) (:intent-id (:pending ledger))))]]
   :refused [in-order
             [:effects-on-refusal (fn [_ _ row] (= [] (:effects row)))]]})

(defn- kind
  "The outcome, except that an :ack without effects is a pure step. No row may
   call itself :pure: that is a name of this checker, not an outcome."
  [{:keys [outcome effects]}]
  (case outcome
    :ack (if (empty? effects) :pure :ack)
    :pure nil
    outcome))

(defn- moved [context ledger step]
  (-> ledger
      (assoc :state (successor context (:state ledger) step) :pending nil)
      (update :version inc)))

(defn- advance
  "The ledger after an accepted row."
  [context ledger row]
  (let [started (update ledger :next-id inc)]
    (case (kind row)
      :pure (moved context started row)
      :reserved (assoc started :pending row)
      :refused started
      :dispatched (assoc-in ledger [:dispatched (:intent-id row)] row)
      :ack (moved context ledger row)
      :failure (moved context ledger (:failure-step row))
      (:ambiguous :expired) (assoc (moved context ledger (:failure-step row)) :quarantined? true)
      ledger)))

(def ^:private settlements #{:ack :failure :ambiguous :expired})

(defn- recorded-result
  "The reason a row misstates the ledger it leaves behind, or nil. A row that
   settles an effect must say whether the owner is quarantined."
  [ledger row]
  (cond
    (not= (:version ledger) (:state-version row)) :state-version
    (and (or (settlements (kind row)) (contains? row :quarantined?))
         (not= (:quarantined? ledger) (:quarantined? row))) :quarantine-flag))

(defn- refused-because [{:keys [identity] :as context} ledger row]
  (let [rules (get checks (kind row))]
    (cond
      (nil? rules) :unknown-outcome
      (not= identity (select-keys row (keys identity))) :other-identity
      :else (some (fn [[reason holds?]] (when-not (holds? context ledger row) reason)) rules))))

(defn- examine [context ledger [index row]]
  (let [refused (refused-because context ledger row)
        after (when-not refused (advance context ledger row))]
    (if-let [reason (or refused (recorded-result after row))]
      (reduced {:error ::violation :reason reason :index index
                :intent-id (:intent-id row) :transition (:transition row)})
      after)))

(defn check
  "`{:ok {:state :version :quarantined?}}` when every row of the journal `rows`
   is one the reviewed table and the compiled spec allow after the rows before
   it; else the first violation, `{:error ::violation :reason :index ...}`.

   A row must carry the spec and binding hashes of this table and the
   driver's id. A step must be
   enabled when it is reserved, with the reviewed direction and effect, no other
   intent in flight and no quarantine before it. An intent is dispatched once,
   settled only after that (only expiry may come before), and fails through its
   reviewed route."
  [spec table rows]
  (let [{:keys [machine transitions] :as manifest} (glue/manifest spec table)
        context {:identity (assoc (select-keys manifest [:spec-hash :binding-hash]) :driver data/driver-id)
                 :reviewed transitions
                 :rules (:transitions (machine/expansion 'JournalCheck {:domain spec :machine machine} nil))}
        result (reduce (partial examine context)
                       {:state (get-in spec [:machines machine :initial]) :version 0 :next-id 0
                        :quarantined? false :pending nil :dispatched {}}
                       (map-indexed vector rows))]
    (if (:error result)
      result
      {:ok (select-keys result [:state :version :quarantined?])})))
