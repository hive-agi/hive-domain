(ns hive-domain.examples.caixa
  "Cash-register (caixa) movements of a payment service, recorded at most once
   per request id, as one DomainSpec machine whose invariants the Ansatz kernel
   proves inductive.

   The requirement, in the requester's words: \"a request with id R to record a
   movement is applied at most once; a repeat of the same request id changes
   nothing; a request against a closed register is rejected; the register
   balance equals the sum of the applied movements\".

   The model, and how it maps to the real service. Small bounds keep the
   kernel's arithmetic fast and the generated record small; the proofs are
   about the shape, not the numbers.

     request ids      two ids, 1 and 2. The argument is per id and the ids do
                      not interact, so two ids stand for any number: the second
                      one shows that applying one id does not touch another.
                      Each id has its own fields, because the kernel fragment
                      has no maps (a real service keys a table by request id).
     amounts          1..2 centavos stand for any positive amount.
     movements        deposits only. Withdrawals are NOT modelled; that is a
                      choice, and it is why `balance-never-decreases` can be a
                      law. A service with withdrawals needs a signed amount
                      and a different law (balance = deposits - withdrawals).
     balance          0..4 (two ids times the largest amount), integer centavos.
     register         `:open` or `:closed`. Closing is final in the model; a
                      real register opens a new session, which is a new
                      machine instance.

   State fields: `:status`; per request id r, `:applied-<r>` (how often r was
   applied, 0..2 so the defect has room) and `:total-<r>` (the sum of its
   applied movements). `:total-1` is 0..4 although one movement needs only
   0..2: the room keeps a double post of the largest amount inside the type,
   so the kernel sees it. With 0..2 the type itself hides the defect at amount
   2 (measured: the step leaves the type and the obligation closes vacuously).
   `:total-2` stays 0..2, because the declared state type must stay below the
   enumeration limit of 10000 values; request 2 therefore shows the double
   post only at amount 1. `:balance`; and the witness `:balance-at-close`
   (the balance the register was closed with, 0 while open).

   Transitions (one per request id where the id matters, because the kernel
   fragment has no `:if`):

     apply-r<r>     an open register and an id not yet applied: record the
                    movement; total-<r> and balance grow by the amount
     replay-r<r>    the same id again: idempotent replay, changes nothing
     reject-closed  any request against a closed register: rejected, changes
                    nothing
     close          an open register is closed and its balance is marked

   State invariants, proven inductive (initial state plus every transition and
   declared input, all invariants as hypotheses):

     applied-once-<r>            applied-<r> <= 1: at most once per request id
     unapplied-has-no-total-<r>  applied-<r> = 0  =>  total-<r> = 0
     applied-has-total-<r>       applied-<r> = 1  =>  total-<r> >= 1
     total-in-range-<r>          total-<r> <= 2: one movement at most
     balance-is-applied-total    balance = total-1 + total-2
     closed-is-frozen            status = :closed  =>  balance = balance-at-close
                                 (a closed register takes no movement)
     open-has-no-close-mark      status = :open  =>  balance-at-close = 0

   Step laws, proven as plain `:relation` laws (one per transition and
   declared input, `:checked-on` that transition and input, through
   `hive-domain.lower.inductive/successor`). Their premise `:when` is every
   invariant and the guard, and must cover the guard, so a `:proven` stamp
   covers every step the transition takes; a law's own precondition is part
   of its claim, `:assert [:implies precondition claim]`:

     applied-is-final-<r>.<transition>.<n>     from applied-<r> >= 1, the next
                                               state has the same applied-<r>
                                               and total-<r>: an applied id is
                                               never posted again
     balance-never-decreases.<transition>.<n>  balance' >= balance (deposits
                                               only, see above)
     replay-changes-nothing-<r>.<n>            replay-r<r> changes no field
     reject-changes-nothing.<n>                reject-closed changes no field

   Liveness: `eventually-closed` (an open register is eventually closed, under
   weak fairness of `close`) is declared `:leads-to` for the model checker.
   It is never `:proven`.

   `defective-spec` is the classic double post: `apply-r<r>` checks that the
   register is open but not that the request id was already applied, so a
   retried request is posted twice. Checked at `apply-r1`, the kernel refuses
   `applied-once-1` and `total-in-range-1` at both inputs ({:amount 1} and
   {:amount 2}), and both `applied-is-final-1.apply-r1.<n>` step laws.
   Documented refusal from the first attempt: with `:total-1` typed 0..2, the
   obligations of `applied-once-1` and `total-in-range-1` at {:amount 2} were
   PROVEN for the defective machine, because the successor left the type.
   A type bound tight enough to forbid the bad state hides the step into it. Every other invariant and
   `balance-never-decreases.apply-r1.<n>` stay proven. `balance-is-applied-total`
   still holds there: the double post keeps the books internally consistent,
   which is why a balance reconciliation alone never finds it.

   What the proofs do not cover for a real service: the uniqueness of the
   request id in the database and its atomicity across concurrent workers
   (the model is one sequential machine; a real service needs a unique key or
   a conditional insert so that the check of `apply` and its write are one
   step), a request id reused with a different amount (here a replay carries
   any amount and is answered as a replay), withdrawals, reopening, currency
   rounding, and the handwritten adapter around the generated record."
  (:require [hive-domain.core :as domain]
            [hive-domain.expr :as expr]
            [hive-domain.lower.inductive :as inductive]
            [hive-domain.state-domain :as state-domain]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def request-ids
  "The request ids of the model."
  [1 2])

(def invariant-labels
  "The machine invariants, in declaration order."
  ["applied-once-1" "applied-once-2"
   "unapplied-has-no-total-1" "unapplied-has-no-total-2"
   "applied-has-total-1" "applied-has-total-2"
   "total-in-range-1" "total-in-range-2"
   "balance-is-applied-total" "closed-is-frozen" "open-has-no-close-mark"])

(def state-fields
  "Every field of the state, in a fixed order."
  [:status :applied-1 :total-1 :applied-2 :total-2 :balance :balance-at-close])

(defn- field [k] [:get [:var :state] k])

(defn- applied [r] (field (keyword (str "applied-" r))))
(defn- total [r] (field (keyword (str "total-" r))))

(def ^:private status (field :status))
(def ^:private balance (field :balance))
(def ^:private close-mark (field :balance-at-close))
(def ^:private amount [:get [:var :input] :amount])

(def ^:private invariant-asserts
  {"applied-once-1" [:<= (applied 1) 1]
   "applied-once-2" [:<= (applied 2) 1]
   "unapplied-has-no-total-1" [:implies [:= (applied 1) 0] [:= (total 1) 0]]
   "unapplied-has-no-total-2" [:implies [:= (applied 2) 0] [:= (total 2) 0]]
   "applied-has-total-1" [:implies [:= (applied 1) 1] [:>= (total 1) 1]]
   "applied-has-total-2" [:implies [:= (applied 2) 1] [:>= (total 2) 1]]
   "total-in-range-1" [:<= (total 1) 2]
   "total-in-range-2" [:<= (total 2) 2]
   "balance-is-applied-total" [:= balance [:+ (total 1) (total 2)]]
   "closed-is-frozen" [:implies [:= status :closed] [:= balance close-mark]]
   "open-has-no-close-mark" [:implies [:= status :open] [:= close-mark 0]]})

(def ^:private movements [{:amount 1} {:amount 2}])
(def ^:private requests
  (vec (for [r request-ids, a [1 2]] {:request r :amount a})))

(defn- correct-apply-guard
  [r]
  [:and [:= status :open] [:= (applied r) 0]])

(defn- double-post-guard
  ;; The defect: the register must be open, the request id is not checked.
  [_r]
  [:= status :open])

(defn- transitions
  [id apply-guard]
  (let [t (fn [label input input-domain guard updates]
            {:id (id label) :state (id "state") :input (id input)
             :input-domain input-domain :guard guard :updates updates})]
    (into {}
          (map (juxt :id identity))
          (concat
           (for [r request-ids]
             (t (str "apply-r" r) "movement" movements (apply-guard r)
                {(keyword (str "applied-" r)) [:+ (applied r) 1]
                 (keyword (str "total-" r)) [:+ (total r) amount]
                 :balance [:+ balance amount]}))
           (for [r request-ids]
             (t (str "replay-r" r) "movement" movements [:>= (applied r) 1] {}))
           [(t "reject-closed" "request" requests [:= status :closed] {})
            (assoc (t "close" "no-input" [{}] [:= status :open]
                      {:status :closed :balance-at-close balance})
                   :fairness :weak)]))))

(defn- bind-input
  "`expression` with each `[:get [:var :input] k]` replaced by `(get input k)`."
  [expression input]
  (cond
    (not (vector? expression)) expression
    (= :literal (first expression)) expression
    (and (= :get (first expression)) (= [:var :input] (second expression)))
    (get input (nth expression 2))
    :else (into [(first expression)] (map #(bind-input % input)) (rest expression))))

(defn- step-law
  "One step law checked on `transition-id` at `input`: the premise is every
   invariant and the guard, the preconditions sit in the claim."
  [state hypotheses [transition-id guard input] preconditions claim]
  {:kind :relation
   :params {:state state}
   :when (into [:and] (conj hypotheses (bind-input guard input)))
   :assert (case (count preconditions)
             0 claim
             1 [:implies (first preconditions) claim]
             [:implies (into [:and] preconditions) claim])
   :checked-on {:transition transition-id :input input}
   :targets #{:ansatz}})

(defn step-laws
  "The step properties as plain laws over the machine `machine-id` of `spec`,
   one per transition and declared input, each `:checked-on` its transition
   and input. The premise `:when` is every machine invariant and the guard at
   the current state, and covers the guard; a step law's own precondition
   sits in the claim, `[:implies precondition claim]`, the next state written
   through the transition's updates."
  [spec machine-id]
  (let [{:keys [state invariants transitions]} (get-in spec [:machines machine-id])
        run (namespace machine-id)
        hypotheses (mapv #(get-in spec [:laws % :assert]) invariants)
        law (fn [label move preconditions claim]
              [(keyword run label) (step-law state hypotheses move preconditions claim)])
        next-of (fn [expression updates input] (inductive/successor expression updates input))
        moves (for [[transition-id {:keys [guard updates input-domain]}] (sort-by key transitions)
                    [index input] (map-indexed vector input-domain)]
                [(str (name transition-id) "." (inc index)) [transition-id guard input] updates])
        unchanged (fn [updates input]
                    (into [:and]
                          (for [k state-fields]
                            [:= (next-of (field k) updates input) (field k)])))
        only (fn [label]
               (let [transition-id (keyword run label)
                     {:keys [guard updates input-domain]} (get transitions transition-id)]
                 (map-indexed (fn [index input]
                                [(inc index) [transition-id guard input] updates])
                              input-domain)))]
    (into (sorted-map)
          (concat
           (for [r request-ids
                 [suffix [_ _ input :as move] updates] moves]
             (law (str "applied-is-final-" r "." suffix) move
                  [[:>= (applied r) 1]]
                  [:and
                   [:= (next-of (applied r) updates input) (applied r)]
                   [:= (next-of (total r) updates input) (total r)]]))
           (for [[suffix [_ _ input :as move] updates] moves]
             (law (str "balance-never-decreases." suffix) move []
                  [:>= (next-of balance updates input) balance]))
           (for [r request-ids
                 [n [_ _ input :as move] updates] (only (str "replay-r" r))]
             (law (str "replay-changes-nothing-" r "." n) move []
                  (unchanged updates input)))
           (for [[n [_ _ input :as move] updates] (only "reject-closed")]
             (law (str "reject-changes-nothing." n) move []
                  (unchanged updates input)))))))

(defn- base-spec
  [run apply-guard]
  (let [id #(keyword run %)
        invariant (fn [label]
                    [(id label) {:kind :invariant
                                 :params {:state (id "state")}
                                 :assert (invariant-asserts label)
                                 :targets #{:ansatz}}])]
    {:domain/id (id "v1")
     :domain/version "0.1.0"
     :types {(id "status") {:schema [:enum :open :closed]}
             (id "state") {:schema [:map {:closed true}
                                    [:status (id "status")]
                                    [:applied-1 [:int {:min 0 :max 2}]]
                                    [:total-1 [:int {:min 0 :max 4}]]
                                    [:applied-2 [:int {:min 0 :max 2}]]
                                    [:total-2 [:int {:min 0 :max 2}]]
                                    [:balance [:int {:min 0 :max 4}]]
                                    [:balance-at-close [:int {:min 0 :max 4}]]]}
             (id "no-input") {:schema [:map {:closed true}]}
             (id "movement") {:schema [:map {:closed true} [:amount [:int {:min 1 :max 2}]]]}
             (id "request") {:schema [:map {:closed true}
                                      [:request [:int {:min 1 :max 2}]]
                                      [:amount [:int {:min 1 :max 2}]]]}}
     :operations {}
     :laws (into {(id "eventually-closed")
                  {:kind :leads-to
                   :params {:state (id "state")}
                   :when [:= status :open]
                   :assert [:= status :closed]
                   :targets #{:recife}}}
                 (map invariant)
                 invariant-labels)
     :machines
     {(id "machine")
      {:state (id "state")
       :initial {:status :open :applied-1 0 :total-1 0 :applied-2 0 :total-2 0
                 :balance 0 :balance-at-close 0}
       :commands {}
       :invariants (mapv id invariant-labels)
       :liveness [(id "eventually-closed")]
       :terminal [:= status :closed]
       :transitions (transitions id apply-guard)}}}))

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
   namespace `run` (default `\"caixa\"`). The machine declares as its state
   domain the states at which every invariant holds (18 of the 6750 the type
   admits, all of them reachable), so `defmachine` inlines a small domain.
   The proofs never read it; since the invariants are proven inductive, no
   step out of a declared state leaves it."
  ([] (spec "caixa"))
  ([run]
   (let [machine-id (keyword run "machine")
         declared (with-step-laws (base-spec run correct-apply-guard) run)]
     (assoc-in declared [:machines machine-id :state-domain]
               (invariant-states (domain/normalize declared) machine-id)))))

(defn defective-spec
  "The double post: `apply-r<r>` checks the register but not the request id.
   Its state domain is the whole state type, so the evaluator can reach the
   broken states."
  ([] (defective-spec "caixa"))
  ([run] (with-step-laws (base-spec run double-post-guard) run)))

(defn compile-spec
  "Compile the correct machine on demand; avoids registry work at ns load."
  []
  (domain/compile-domain (spec)))
