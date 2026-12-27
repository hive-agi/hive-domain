(ns hive-domain.stateful
  "Lower a compiled transition machine to the plain-data command algebra consumed
   by hive-test.stateful, without making hive-domain depend on hive-test."
  (:require [hive-domain.boundary :as boundary]
            [hive-domain.deadlock :as deadlock]
            [hive-domain.expr :as expr]
            [hive-domain.transition :as transition]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def Machine
  "The shape `machine` answers. `:boundary-seeds` and `:state-domain` are
   present only when the lowering was asked for boundary seeds."
  [:map
   [:init ifn?]
   [:commands [:map-of :qualified-keyword
               [:map [:args ifn?] [:pre ifn?] [:next ifn?]]]]
   [:invariants [:map-of :qualified-keyword ifn?]]
   [:goals [:map-of :qualified-keyword ifn?]]
   [:boundary-seeds {:optional true} [:sequential [:tuple :map :any]]]
   [:state-domain {:optional true} [:sequential :map]]])

(def exit-key
  "Key that marks the map a command's `:next` answers instead of a bare nil
   when the step it replays leaves the finite state domain."
  ::domain-exit)

(defn exit
  "The successor of a step that leaves the finite state domain, as data: `:state`
   is the state the step started from, `:input` its input, and `:next` the nil
   `step` answered, which the marker key carries. hive-test.stateful knows no
   exit of its own, so lowering one to a bare nil would put a nil in the state
   set, where the first law to read a field of it throws."
  [state input next-state]
  {exit-key true :state state :input input :next next-state})

(defn exit?
  "True when `value` is the exit record `exit` answers."
  [value]
  (and (map? value) (contains? value exit-key)))

(defn exit-data
  "The `{:state :input :next}` of an `exit` record, the record itself else."
  [value]
  (if (exit? value) (dissoc value exit-key) value))

(defn observed-state
  "The model a law or a report reads of a reached `state`: the state itself,
   or, for an `exit` record, the state the exiting step started from. hive-test
   evaluates every `:invariants` and `:goals` predicate and the dead-end check
   on the reached value, and a law written over machine fields would otherwise
   dereference the nil successor."
  [state]
  (if (exit? state) (:state (exit-data state)) state))

(defn- initial-state
  [compiled-machine]
  (or (:initial compiled-machine)
      (get-in compiled-machine [:hive-test.stateful :initial])
      (get-in compiled-machine [:recife :model-spec-draft :init-state])))

(defn- law-ids
  "The law ids of `kind` the machine checks: its hive-test.stateful selection,
   else the ids of its recife `plans`, else none."
  [compiled-machine kind plans]
  (or (get-in compiled-machine [:hive-test.stateful
                                (if (= kind :invariants) :invariants :liveness)])
      (when (seq plans) (mapv :id plans))
      []))

(defn- temporal-goal?
  "True for a liveness law that is not a plain reachability goal."
  [kind law-kind]
  (and (= kind :liveness) (contains? #{:leads-to :always-eventually} law-kind)))

(defn- runtime-predicate
  "The environment predicate of a law: its plan's, else its compiled one, else
   compiled from its expression. Nil when none exists."
  [law plan]
  (or (:predicate plan)
      (get-in law [:runtime :predicate])
      (when (contains? law :expression)
        (expr/compile-predicate (:expression law)))))

(defn- state-predicate!
  "`[law-id (fn [state] boolean)]`; throws when the law has no predicate.
   A law reads the exit record's own state, so a law never dereferences the
   nil successor and a law that genuinely fails on it still reports."
  [kind law-id law plan]
  (if-let [predicate (runtime-predicate law plan)]
    [law-id (fn [state] (boolean (predicate {:state (observed-state state)})))]
    (throw (ex-info "Compiled machine law has no runtime predicate"
                    {:error :hive-domain.stateful/missing-law-predicate
                     :law law-id :kind kind}))))

(defn- law-predicates
  [compiled-machine kind]
  (let [plans (get-in compiled-machine [:recife :plan kind])
        planned (into {} (map (juxt :id identity)) plans)
        laws (:laws compiled-machine)]
    (into {}
          (keep (fn [law-id]
                  (let [law (get laws law-id)
                        plan (get planned law-id)]
                    (when-not (temporal-goal? kind (or (:kind law) (:kind plan)))
                      (state-predicate! kind law-id law plan)))))
          (law-ids compiled-machine kind plans))))

(def no-undeclared-dead-end
  "Invariant id under which a machine with declared transitions forbids a
   reachable state with no enabled move where its `:terminal` does not hold:
   the deadlock a model checker reports, stated as a state predicate."
  :hive-domain/no-undeclared-dead-end)

(defn- undeclared-dead-end-free
  "The dead-end invariant over the same indexed transitions as the commands.
   An exit record is checked at the state the exiting step started from."
  [compiled-machine indexes]
  (let [stuck? (deadlock/dead-end-predicate compiled-machine indexes)]
    (fn [state]
      (let [state (observed-state state)]
        (or (not (stuck? state))
            (deadlock/terminal? compiled-machine state))))))

(def no-domain-exit
  "Invariant id under which a machine with declared transitions forbids a
   reached enabled step that leaves the finite state domain: the violation
   `check` already refuses such a machine for, restated where a caller reaches
   the stateful check directly. `:state` of the violation is the exiting
   state, `:input` its input, `:next` the nil the step answered."
  :hive-domain/no-domain-exit)

(defn- domain-exit-free
  "The domain-exit invariant: false of an exit record, true of every state."
  []
  (fn [state] (not (exit? state))))

(defn- bare-command
  "The unseeded command: bare inputs from every state, stepped from the model."
  [declaration index]
  {:args (fn [_model] (:input-domain declaration))
   :pre (fn [model input]
          (transition/enabled? declaration index model input))
   :next (fn [model input]
           (or (transition/step declaration index model input)
               (exit model input nil)))})

(defn- pair-command
  "The seeded command: only the `seeded` pairs, each replayed from its own state."
  [declaration index seeded]
  (let [member (set seeded)]
    {:args (fn [_model] seeded)
     :pre (fn [_model pair]
            (and (contains? member pair)
                 (transition/enabled? declaration index (first pair) (second pair))))
     :next (fn [_model pair]
             (when (contains? member pair)
               (let [[state input] pair]
                 (or (transition/step declaration index state input)
                     (exit state input nil)))))}))

(defn- initial-pair-command
  "The seeded command offered from `initial` only: there the pairs first and
   then the bare inputs, everywhere else the bare inputs alone. A pair is
   replayed from its own state, a bare input from the model."
  [declaration index seeded initial]
  (let [inputs (:input-domain declaration)
        member (set seeded)
        at-initial (into (vec seeded) inputs)
        replayed (fn [model a] (if (contains? member a) a [model a]))]
    {:args (fn [model] (if (= initial model) at-initial inputs))
     :pre (fn [model a]
            (let [[state input] (replayed model a)]
              (transition/enabled? declaration index state input)))
     :next (fn [model a]
             (let [[state input] (replayed model a)]
               (or (transition/step declaration index state input)
                   (exit state input nil))))}))

(defn- command
  "Lower one indexed transition, using `seeded-command` if seeds exist."
  [declaration index seed-entry seeded-command]
  (if-let [[_ pairs] seed-entry]
    (seeded-command declaration index pairs)
    (bare-command declaration index)))

(defn- with-machine-domain
  "`compiled-machine` with its machine-level `:state-domain` given to every
   transition that declares none (`hive-domain.deadlock/with-machine-domain`,
   the one place this is decided).

   A transition's guard and step decide state membership from the
   transition's OWN `:state-domain`. A certificate view
   (`hive-domain.certificate/machine-view`) keeps the domain on the machine,
   so lowered as it stands every guard is false: the original explores one
   state and no move, and every guard mutant reads as equivalent to it. A
   transition's own domain is kept."
  [compiled-machine]
  (deadlock/with-machine-domain compiled-machine))

(defn- seeded-commands
  "Lower the commands and return their seeds and indexes alongside them.
   Derived seeds are offered only from the initial state."
  [compiled-machine seeds options initial]
  (let [transitions (:transitions compiled-machine)
        indexes (deadlock/domain-indexes transitions)
        derived? (and (nil? seeds) (:boundary-seeds? options false) (seq transitions))
        seeds (if derived? (boundary/boundary-seeds compiled-machine) seeds)
        seeded-command (if derived?
                         (fn [declaration index pairs]
                           (initial-pair-command declaration index pairs initial))
                         pair-command)]
    {:seeds seeds
     :indexes indexes
     :commands (into (sorted-map)
                     (map (fn [[id declaration]]
                            [id (command declaration (get indexes id)
                                         (when seeds (find seeds id)) seeded-command)]))
                     transitions)}))

(defn machine
  "Lower a compiled machine into hive-test.stateful's plain Machine shape.

   A machine-level `:state-domain` is the domain of every transition that
   declares none of its own, so a certificate view lowers to the same
   commands as the compiled machine it was read from.

   Each transition becomes a command keyed by its transition id; its finite
   input domain supplies :args and the declared Expr guard/updates supply :pre
   and :next. With transitions, :invariants also holds
   `no-undeclared-dead-end`, so a stuck non-terminal state is a violation here
   exactly as it is a deadlock in the model checker, and `no-domain-exit`.

   An ENABLED step whose next state leaves the finite state domain lowers to an
   exit record (`exit`) instead of the bare nil `transition/step` answers, so
   the reached value is a map whose :state is the exiting state, :input its
   input and :next that nil. Laws, the dead-end invariant and a caller's report
   read `observed-state`, which answers a record's :state; the record itself is
   never dereferenced as a mode. `no-domain-exit` is false of it, so a machine
   with a reachable exit never passes `check` silently, and the violation names
   the state, the input and the nil next.

   Where `check` already refuses such a machine earlier, this trusts that
   refusal for the message and reports the same thing at the stateful layer for
   a direct caller: the invariants agree, nothing is decided twice.

   :goals retain ordinary :liveness predicates as reachability checks, not
   guarantees under fairness. :leads-to is omitted: it needs reachability
   conditional on an antecedent state. :always-eventually is omitted too:
   independent recurrence does not require a shared reachable state satisfying
   the conjunction of goals that hive-test checks.

   `seeds`, when given, is `{transition-id [[state input] ...]}` as
   `hive-domain.boundary/boundary-seeds` answers it. A seeded command's
   :args yields those pairs instead of bare inputs and :pre/:next take a pair,
   so every boundary case is replayed from the state it was derived on.
   `options` `{:boundary-seeds? true}` derives them (`seeded-commands`); off
   by default, so a caller that passes nothing gets exactly the old lowering."
  ([compiled-machine] (machine compiled-machine nil))
  ([compiled-machine seeds] (machine compiled-machine seeds nil))
  ([compiled-machine seeds options]
   (let [compiled-machine (with-machine-domain compiled-machine)
         initial (initial-state compiled-machine)
         transitions (:transitions compiled-machine)]
     (when (nil? initial)
       (throw (ex-info "Compiled machine has no initial state"
                       {:error :hive-domain.stateful/missing-initial-state
                        :machine (:id compiled-machine)})))
     (let [{:keys [seeds commands indexes]} (seeded-commands compiled-machine seeds options initial)]
       (cond-> {:init (constantly initial)
                :commands commands
                :invariants (cond-> (law-predicates compiled-machine :invariants)
                              (seq transitions)
                              (assoc no-undeclared-dead-end (undeclared-dead-end-free compiled-machine indexes)
                                     no-domain-exit (domain-exit-free)))
                :goals (law-predicates compiled-machine :liveness)}
         seeds (assoc :boundary-seeds (vec (mapcat val seeds))
                      :state-domain (vec (:state-domain compiled-machine))))))))

(m/=> machine [:function
               [:=> [:cat [:map]] Machine]
               [:=> [:cat [:map] [:maybe [:map-of :qualified-keyword [:vector [:tuple :map :any]]]]] Machine]
               [:=> [:cat [:map]
                     [:maybe [:map-of :qualified-keyword [:vector [:tuple :map :any]]]]
                     [:maybe [:map [:boundary-seeds? {:optional true} :boolean]]]]
                Machine]])
