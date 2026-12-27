(ns hive-domain.examples.parcela
  "Installment (parcela) lifecycle of a payment service, as one DomainSpec
   machine whose invariants the Ansatz kernel proves inductive.

   The model. A parcela has a closed `:status` (`:pending :overdue :received
   :canceled`), an `:amount` and an `:amount-paid` in centavos (1..3 and 0..3:
   small bounds for the model), a `:received-count` (0..2) and a
   `:ledger-entries` counter (0..2) standing for the ledger reference. Strings,
   notes, the due date and the ledger reference itself are abstracted away.
   Transitions:

     receive               manual settlement of an open parcela, in full
     settle-from-provider  a provider payment of exactly the amount, on an open
                           parcela
     late-settlement       a provider payment arriving after the parcela is
                           closed (`:received` or `:canceled`); it changes
                           nothing. A payment arriving while the parcela is
                           open is `settle-from-provider`.
     cancel                an open parcela is canceled
     edit-details          an open parcela gets a new amount; status and
                           payment are not written (the update carries a status
                           predicate and writes only what it edits)
     mark-overdue          `:pending` becomes `:overdue`
     publish-entry         one ledger entry for a received parcela

   The wanted property, in the requester's words: \"once status is received, no
   transition returns it to an open status or lowers amount_paid, and
   received_count is at most 1\". Half of it speaks of STEPS, and the kernel
   proves state invariants, so it is covered in two parts.

   State invariants, proven inductive (initial state plus every transition and
   declared input, with all invariants as hypotheses), so they hold in every
   reachable state:

     received-at-most-once       received-count <= 1. This IS the third clause.
     received-is-counted         status = :received  =>  received-count = 1
     counted-is-received         received-count = 1  =>  status = :received
     received-is-paid-in-full    status = :received  =>  amount-paid = amount
     received-is-paid            status = :received  =>  amount-paid > 0
                                 (true only because the amount is at least 1:
                                 with an amount of 0 the kernel refuses it at
                                 `receive`)
     open-is-unpaid              status in {:pending :overdue}  =>  amount-paid = 0
     canceled-is-unpaid          status = :canceled  =>  amount-paid = 0
     ledger-at-most-once         ledger-entries <= 1
     ledger-only-after-received  ledger-entries = 1  =>  status = :received

   What they do NOT say: none of them speaks of two consecutive states. A
   transition that rewrites a received parcela to a fresh pending one (status
   `:pending`, amount-paid 0, both counters 0) keeps every one of them true; see
   `stale-row-spec`. So the invariants say that a reachable state is
   consistent, never that a received parcela stays received.

   Step laws, proven by the kernel as plain laws (one per transition and
   declared input, stated through `hive-domain.lower.inductive/successor`, the
   same substitution the inductive obligations use, with every machine
   invariant and the guard as hypotheses):

     received-is-final.<transition>.<n>   from status :received the next state
                                          has status :received and an
                                          amount-paid no lower. This is the
                                          first two clauses, slightly stronger
                                          (the status cannot become :canceled
                                          either).
     late-settlement-changes-nothing.<n>  from :received or :canceled, a late
                                          provider payment changes no field.

   Their hypotheses are the invariants, which are proven inductive, so the step
   laws hold for every step out of a reachable state.

   Liveness: `eventually-published` (a received parcela eventually has its
   ledger entry, under weak fairness of `publish-entry`) is declared
   `:leads-to` for the model checker. It is never `:proven`.

   `defective-spec` is the real defect: `edit-details` has no status predicate
   and writes back the stale row it read while the parcela was open (status
   `:pending`, amount-paid 0), reverting a concurrent settlement. The kernel
   refuses `counted-is-received` and `ledger-only-after-received` at
   `edit-details`, and every `received-is-final.edit-details.<n>` step law."
  (:require [hive-domain.core :as domain]
            [hive-domain.expr :as expr]
            [hive-domain.lower.inductive :as inductive]
            [hive-domain.state-domain :as state-domain]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def open-statuses
  "The statuses in which a parcela still waits for payment."
  #{:pending :overdue})

(def closed-statuses
  "The statuses a parcela ends in."
  #{:received :canceled})

(def invariant-labels
  "The machine invariants, in declaration order."
  ["received-at-most-once" "received-is-counted" "counted-is-received"
   "received-is-paid-in-full" "received-is-paid" "open-is-unpaid"
   "canceled-is-unpaid" "ledger-at-most-once" "ledger-only-after-received"])

(defn- field [k] [:get [:var :state] k])

(def ^:private status (field :status))
(def ^:private amount (field :amount))
(def ^:private paid (field :amount-paid))
(def ^:private received-count (field :received-count))
(def ^:private ledger-entries (field :ledger-entries))

(def ^:private invariant-asserts
  {"received-at-most-once" [:<= received-count 1]
   "received-is-counted" [:implies [:= status :received] [:= received-count 1]]
   "counted-is-received" [:implies [:= received-count 1] [:= status :received]]
   "received-is-paid-in-full" [:implies [:= status :received] [:= paid amount]]
   "received-is-paid" [:implies [:= status :received] [:> paid 0]]
   "open-is-unpaid" [:implies [:in status open-statuses] [:= paid 0]]
   "canceled-is-unpaid" [:implies [:= status :canceled] [:= paid 0]]
   "ledger-at-most-once" [:<= ledger-entries 1]
   "ledger-only-after-received" [:implies [:= ledger-entries 1] [:= status :received]]})

(def ^:private payments [{:paid 1} {:paid 2} {:paid 3}])
(def ^:private edits [{:amount 1} {:amount 2} {:amount 3}])

(defn- transitions
  [id edit-details]
  (let [t (fn [label input input-domain guard updates]
            {:id (id label) :state (id "state") :input (id input)
             :input-domain input-domain :guard guard :updates updates})]
    (into {}
          (map (juxt :id identity))
          [(t "receive" "no-input" [{}] [:in status open-statuses]
              {:status :received :amount-paid amount
               :received-count [:+ received-count 1]})
           (t "settle-from-provider" "payment" payments
              [:and [:in status open-statuses]
               [:= [:get [:var :input] :paid] amount]]
              {:status :received :amount-paid [:get [:var :input] :paid]
               :received-count [:+ received-count 1]})
           (t "late-settlement" "payment" payments [:in status closed-statuses] {})
           (t "cancel" "no-input" [{}] [:in status open-statuses] {:status :canceled})
           (merge (t "edit-details" "details" edits nil nil) edit-details)
           (t "mark-overdue" "no-input" [{}] [:= status :pending] {:status :overdue})
           (assoc (t "publish-entry" "no-input" [{}]
                     [:and [:= status :received] [:= ledger-entries 0]]
                     {:ledger-entries [:+ ledger-entries 1]})
                  :fairness :weak)])))

(def ^:private correct-edit
  {:guard [:in status open-statuses]
   :updates {:amount [:get [:var :input] :amount]}})

(def ^:private stale-open-status-edit
  ;; The shipped full-row UPDATE with no status predicate: it fires in every
  ;; status and writes back the row read while the parcela was still open.
  {:guard true
   :updates {:amount [:get [:var :input] :amount]
             :status :pending
             :amount-paid 0}})

(defn- bind-input
  "`expression` with each `[:get [:var :input] k]` replaced by `(get input k)`."
  [expression input]
  (cond
    (not (vector? expression)) expression
    (= :literal (first expression)) expression
    (and (= :get (first expression)) (= [:var :input] (second expression)))
    (get input (nth expression 2))
    :else (into [(first expression)] (map #(bind-input % input)) (rest expression))))

(defn step-laws
  "The step half of the wanted property as plain laws over the machine
   `machine-id` of `spec`, one per transition and declared input, each
   `:checked-on` its transition and input. The premise `:when` is every
   machine invariant and the guard at the current state, and covers the
   guard; the law's own precondition sits in the claim, `[:implies
   precondition claim]`, the next state written through the transition's
   updates."
  [spec machine-id]
  (let [{:keys [state invariants transitions]} (get-in spec [:machines machine-id])
        run (namespace machine-id)
        hypotheses (mapv #(get-in spec [:laws % :assert]) invariants)
        law (fn [label transition-id guard input precondition claim]
              [(keyword run label)
               {:kind :relation
                :params {:state state}
                :when (into [:and] (conj hypotheses (bind-input guard input)))
                :assert [:implies precondition claim]
                :checked-on {:transition transition-id :input input}
                :targets #{:ansatz}}])
        next-of (fn [expression updates input] (inductive/successor expression updates input))]
    (into (sorted-map)
          (concat
           (for [[transition-id {:keys [guard updates input-domain]}] transitions
                 [index input] (map-indexed vector input-domain)]
             (law (str "received-is-final." (name transition-id) "." (inc index))
                  transition-id guard input [:= status :received]
                  [:and
                   (next-of [:= status :received] updates input)
                   [:>= (next-of paid updates input) paid]]))
           (let [transition-id (keyword run "late-settlement")
                 {:keys [guard updates input-domain]} (get transitions transition-id)]
             (for [[index input] (map-indexed vector input-domain)]
               (law (str "late-settlement-changes-nothing." (inc index))
                    transition-id guard input [:in status closed-statuses]
                    (into [:and]
                          (for [k [:status :amount :amount-paid
                                   :received-count :ledger-entries]]
                            [:= (next-of (field k) updates input) (field k)])))))))))

(defn- base-spec
  [run edit-details]
  (let [id #(keyword run %)
        invariant (fn [label]
                    [(id label) {:kind :invariant
                                 :params {:state (id "state")}
                                 :assert (invariant-asserts label)
                                 :targets #{:ansatz}}])]
    {:domain/id (id "v1")
     :domain/version "0.1.0"
     :types {(id "status") {:schema [:enum :pending :overdue :received :canceled]}
             (id "state") {:schema [:map {:closed true}
                                    [:status (id "status")]
                                    [:amount [:int {:min 1 :max 3}]]
                                    [:amount-paid [:int {:min 0 :max 3}]]
                                    [:received-count [:int {:min 0 :max 2}]]
                                    [:ledger-entries [:int {:min 0 :max 2}]]]}
             (id "no-input") {:schema [:map {:closed true}]}
             (id "payment") {:schema [:map {:closed true} [:paid [:int {:min 1 :max 3}]]]}
             (id "details") {:schema [:map {:closed true} [:amount [:int {:min 1 :max 3}]]]}}
     :operations {}
     :laws (into {(id "eventually-published")
                  {:kind :leads-to
                   :params {:state (id "state")}
                   :when [:= status :received]
                   :assert [:= ledger-entries 1]
                   :targets #{:recife}}}
                 (map invariant)
                 invariant-labels)
     :machines
     {(id "machine")
      {:state (id "state")
       :initial {:status :pending :amount 2 :amount-paid 0
                 :received-count 0 :ledger-entries 0}
       :commands {}
       :invariants (mapv id invariant-labels)
       :liveness [(id "eventually-published")]
       :terminal [:in status closed-statuses]
       :transitions (transitions id edit-details)}}}))

(defn- with-step-laws
  [spec run]
  (update spec :laws merge (step-laws spec (keyword run "machine"))))

(defn invariant-states
  "Every value of the machine's state type at which all its invariants hold."
  [spec machine-id]
  (let [{:keys [state invariants]} (get-in spec [:machines machine-id])
        asserts (map #(get-in spec [:laws % :assert]) invariants)
        {:keys [values]} (state-domain/finite-domain spec state)]
    (filterv (fn [value] (every? #(expr/evaluate % {:state value}) asserts))
             values)))

(defn spec
  "The correct machine, its invariants and its step laws under ids in the
   namespace `run` (default `\"parcela\"`). The machine declares as its state
   domain the states at which every invariant holds (15 of the 432 the type
   admits): `defmachine` inlines the state domain into every generated method,
   and the full one exceeds the JVM method size limit. The proofs never read
   it; since the invariants are proven inductive, no step out of a declared
   state leaves it."
  ([] (spec "parcela"))
  ([run]
   (let [machine-id (keyword run "machine")
         declared (with-step-laws (base-spec run correct-edit) run)]
     (assoc-in declared [:machines machine-id :state-domain]
               (invariant-states (domain/normalize declared) machine-id)))))

(defn defective-spec
  "The machine with the real defect: `edit-details` fires in any status and
   writes back a stale open status and amount-paid 0. Its state domain is the
   whole state type, so the evaluator can reach the broken states."
  ([] (defective-spec "parcela"))
  ([run] (with-step-laws (base-spec run stale-open-status-edit) run)))

(defn stale-row-spec
  "The defect in its widest form, also resetting both counters: every state
   invariant still holds after it, and only the step laws refuse it."
  ([] (stale-row-spec "parcela"))
  ([run]
   (with-step-laws
     (base-spec run (assoc stale-open-status-edit :updates
                           {:amount [:get [:var :input] :amount]
                            :status :pending
                            :amount-paid 0
                            :received-count 0
                            :ledger-entries 0}))
     run)))

(defn compile-spec
  "Compile the correct machine on demand; avoids registry work at ns load."
  []
  (domain/compile-domain (spec)))
