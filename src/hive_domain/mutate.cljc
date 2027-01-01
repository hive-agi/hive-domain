(ns hive-domain.mutate
  "Derive transition-guard mutants and find those no machine law refutes."
  (:require [hive-domain.deadlock :as deadlock]
            [hive-domain.stateful :as stateful]
            [hive-domain.transition :as transition]
            [malli.core :as m]
            [hive-domain.declared :as declared]
            [hive-domain.step-law :as step-law]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private Mutant
  [:map
   [:transition :qualified-keyword]
   [:dropped :any]
   [:machine :map]])

(def ^:private Mutants [:vector Mutant])

(defn conjuncts
  "The top-level conjuncts of `guard`, in order: the arguments of an `:and`,
   else `[guard]`. A nested `:and` stays one conjunct, so `[:and a [:and b c]]`
   has two. The unit `guard-mutants` drops one of."
  [guard]
  (if (and (vector? guard) (= :and (first guard)))
    (vec (rest guard))
    [guard]))

(defn without-conjunct
  "Drop the term at `dropped-index`, then return `true`, the sole remaining
   term, or an `:and` of the remaining terms in order."
  [terms dropped-index]
  (let [remaining (into [] (comp (map-indexed vector)
                                 (remove #(= dropped-index (first %)))
                                 (map second)) terms)]
    (case (count remaining)
      0 true
      1 (first remaining)
      (into [:and] remaining))))

(defn guard-mutants
  "Return one labelled machine per top-level conjunct removed from every guard.

   Each result is {:transition id :dropped expression :machine mutant-machine}.
   A guard that is not an :and has one top-level conjunct; removing it makes
   that transition unconditional. Nested conjunctions are left intact. A
   transition without a :guard entry has no conjunct to remove."
  [compiled-machine]
  (vec
   (mapcat (fn [[transition-id declaration]]
             (when-let [[_ guard] (declared/guard declaration)]
               (let [terms (conjuncts guard)]
                 (map (fn [[index dropped]]
                        {:transition transition-id
                         :dropped dropped
                         :machine (assoc-in compiled-machine
                                            [:transitions transition-id :guard]
                                            (without-conjunct terms index))})
                      (map-indexed vector terms)))))
           (sort-by key (:transitions compiled-machine)))))

(defn- explore
  "Every state of `machine` reachable from its initial state, with its edges and
   the moves leaving the state domain. With `limit`, the exploration stops once
   more than `limit` states are known and answers `:complete? false`; otherwise
   `:complete? true`."
  ([machine] (explore machine nil))
  ([machine limit]
   (let [ident (or (:ident machine) identity)
         root ((:init machine))]
     (loop [pending [root]
            cursor 0
            states {(ident root) root}
            edges {}
            left-domain []]
       (cond
         (and limit (> (count states) limit))
         {:states states :edges edges :left-domain left-domain :complete? false}

         (< cursor (count pending))
         (let [state (nth pending cursor)
               state-id (ident state)
               moves (vec (for [[command-id {:keys [args pre next]}] (:commands machine)
                                input (if args (args state) [nil])
                                :when (or (nil? pre) (pre state input))]
                            [command-id input (next state input)]))
               ;; An exit record is the nil `transition/step` answers for an
               ;; enabled step out of the domain: a move that leaves the
               ;; domain, never a reached state.
               leaves? (fn [next-state]
                         (or (nil? next-state) (stateful/exit? next-state)))
               leaving (filter (fn [[_ _ next-state]] (leaves? next-state)) moves)
               successors (remove (fn [[_ _ next-state]] (leaves? next-state)) moves)
               fresh (remove (fn [[_ _ next-state]]
                               (contains? states (ident next-state)))
                             successors)]
           (recur (into pending (map (fn [[_ _ next-state]] next-state) fresh))
                  (inc cursor)
                  (into states (map (fn [[_ _ next-state]]
                                     [(ident next-state) next-state])) fresh)
                  (assoc edges state-id
                         (mapv (fn [[command-id input next-state]]
                                 [command-id input (ident next-state)])
                               successors))
                  (into left-domain
                        (map (fn [[command-id input _]]
                               {:state state
                                :transition command-id
                                :input input}))
                        leaving)))

         :else
         {:states states
          :edges edges
          :left-domain left-domain
          :complete? true})))))

(defn- invariant-violations
  [machine states]
  (vec (for [[state-id state] states
             [invariant predicate] (:invariants machine)
             :when (not (predicate state))]
         {:invariant invariant :state state :state-id state-id})))

(defn domain-exits
  "The reachable steps of `compiled-machine` that are enabled and whose next
   state lies outside the finite state domain, breadth first, as
   `{:state :transition :input :next}` — `:next` being the nil `transition/step`
   answered.

   `unjustified` reads an exit as a refutation of a MUTANT, so a mutant is
   never reported wrongly clean by one. The original machine's own exits are
   the other half: no law refutes the original, so before this nothing in the
   report mentioned them and a machine could be reported clean while a
   reachable state had no successor. `:complete?` false means the exploration
   stopped at `limit` states (default `deadlock/exploration-limit`) and exits
   past it are not listed."
  ([compiled-machine] (domain-exits compiled-machine deadlock/exploration-limit))
  ([compiled-machine limit]
   (let [{:keys [left-domain complete?]} (explore (stateful/machine compiled-machine) limit)]
     {:exits (mapv #(assoc % :next nil) left-domain)
      :complete? complete?})))

(defn- predecessor-index
  "state-id -> set of state-ids with an edge into it."
  [edges]
  (reduce-kv (fn [index from destinations]
               (reduce (fn [acc [_ _ to]] (update acc to (fnil conj #{}) from))
                       index destinations))
             {} edges))

(defn- backward-closure
  "Every state-id that reaches one of `targets` along `predecessors`, the
   targets included."
  [predecessors targets]
  (loop [frontier targets
         reachable targets]
    (if (seq frontier)
      (let [fresh (remove reachable (mapcat #(get predecessors % #{}) frontier))]
        (recur (set fresh) (into reachable fresh)))
      reachable)))

(defn- goal-dead-ends
  "The explored states from which goal `goal-id` (satisfied where `predicate`
   holds) is unreachable."
  [states predecessors [goal-id predicate]]
  (let [goal-states (into #{} (keep (fn [[state-id state]]
                                      (when (predicate state) state-id)))
                          states)
        can-reach-goal (backward-closure predecessors goal-states)]
    (for [[state-id state] states
          :when (not (contains? can-reach-goal state-id))]
      {:goal goal-id :state state :state-id state-id})))

(defn- dead-ends
  [machine {:keys [states edges]}]
  (when-let [goals (seq (:goals machine))]
    (let [predecessors (predecessor-index edges)]
      (into [] (mapcat #(goal-dead-ends states predecessors %)) goals))))

(defn- original-enables
  "`(fn [transition-id state input])` answering whether `original` (a
   compiled machine) enables that move; nil `original` enables nothing."
  [original]
  (let [transitions (:transitions (deadlock/with-machine-domain original))
        indexes (update-vals transitions transition/domain-index)]
    (fn [transition-id state input]
      (boolean (when-let [declaration (get transitions transition-id)]
                 (transition/enabled? declaration (get indexes transition-id) state input))))))

(defn- relation-violations
  "The moves of `exploration` (of `mutant-machine`) that break a step law the
   mutant declares, in breadth-first order, each `{:kind :relation :law :state
   :step [transition-id input]}`: the witness the certificate writes for the
   same kill. A move the `original` machine also takes is not read, so a law
   only the original breaks never refutes one of its mutants: what is judged
   is the move the mutation added. A law without a value at such a move throws,
   naming itself (`hive-domain.step-law/holds?`)."
  [original mutant-machine {:keys [states edges]}]
  (let [relations (:relations mutant-machine)
        enabled-before? (original-enables original)]
    (when (seq relations)
      (vec (for [[state-id destinations] edges
                 :let [state (get states state-id)]
                 [transition-id input _] destinations
                 :when (not (enabled-before? transition-id state input))
                 [law relation] relations
                 :when (and (= transition-id (:transition relation))
                            (or (not (contains? relation :input))
                                (= input (:input relation)))
                            (not (step-law/holds? law relation state input)))]
             {:kind :relation :law law :state state :step [transition-id input]})))))

(defn- summarize
  [{:keys [states left-domain]} {:keys [invariant-violations dead-ends relation-violations]}]
  (let [refuted? (boolean (or (seq invariant-violations)
                              (seq dead-ends)
                              (seq left-domain)
                              (seq relation-violations)))]
    {:ok? (not refuted?)
     :refuted? refuted?
     :states (count states)
     :invariant-violations invariant-violations
     :dead-ends dead-ends
     :left-domain left-domain
     :relation-violations (vec relation-violations)}))

(defn check-mutant
  "The default mutant check of `mutant-machine`, a guard mutant of
   `original`: its reachable states are explored and read for broken
   invariants, undeclared dead ends and moves leaving the state domain, and
   every move the mutation ADDED (one `original` does not take from that state
   under that input) is read against the step laws (`:relation` laws
   `:checked-on` its transition) the machine declares under `:relations`. A
   broken step law is a kill: `:relation-violations` holds its witness
   `{:kind :relation :law :state :step}`."
  [original mutant-machine]
  (let [machine (stateful/machine mutant-machine)
        exploration (explore machine)]
    (summarize exploration
               {:invariant-violations (invariant-violations machine (:states exploration))
                :dead-ends (dead-ends machine exploration)
                :relation-violations (relation-violations original mutant-machine exploration)})))

(defn- default-check
  "`check-mutant` of a bare machine, with no original to compare: every move
   it takes is read against its step laws."
  [mutant-machine]
  (check-mutant nil mutant-machine))

(def ^:private finding-keys
  "Result keys whose non-empty value is a refutation."
  [:invariant-violations :dead-ends :left-domain :relation-violations])

(defn- has-findings?
  [result]
  (boolean (some #(seq (get result %)) finding-keys)))

(defn- left-domain? [result]
  (and (map? result) (seq (:left-domain result))))

(defn- says?
  "`(fn [result])`: the result is a map with the key `k`."
  [k]
  (fn [result] (and (map? result) (contains? result k))))

(defn- names-findings? [result]
  (and (map? result) (some (partial contains? result) finding-keys)))

(def ^:private result-readings
  "How a checker's answer is read, most specific first: the first row whose
   `:holds?` is true of the result decides, and its `:refuted?` answers the
   verdict. A move leaving the state domain refutes whatever else the result
   says; an explicit :refuted? is believed next; then findings, then :ok?, then a
   bare boolean (true meaning every law held)."
  [{:id :left-domain :holds? left-domain? :refuted? (constantly true)}
   {:id :says-refuted :holds? (says? :refuted?) :refuted? (comp boolean :refuted?)}
   {:id :has-findings :holds? names-findings? :refuted? has-findings?}
   {:id :says-ok :holds? (says? :ok?) :refuted? (complement :ok?)}
   {:id :boolean :holds? boolean? :refuted? not}])

(defn- refuted?
  [result]
  (if-let [reading (first (filter (fn [{:keys [holds?]}] (holds? result))
                                  result-readings))]
    ((:refuted? reading) result)
    (throw (ex-info "Mutant check must return a boolean or a check result"
                    {:error :hive-domain.mutate/invalid-check-result
                     :result result}))))

(defn unjustified
  "Return guard mutants not refuted by any invariant, reachability goal or
   step law.

   The optional checker receives each mutated compiled machine. It may return
   true when all laws hold, false when a law fails, or a result map with :ok?;
   stateful check results are classified from invariant violations, dead ends,
   and moves leaving the state domain, so vacuity alone never counts as a
   refutation. The default checker lowers each mutant with
   hive-domain.stateful/machine and exhaustively checks its invariants and
   goals independently, and the step laws at every move the mutation adds
   (`check-mutant`)."
  ([compiled-machine]
   (unjustified compiled-machine (partial check-mutant compiled-machine)))
  ([compiled-machine check-fn]
   (into []
         (remove (fn [{:keys [machine]}]
                   (refuted? (check-fn machine))))
         (guard-mutants compiled-machine))))

(defn survivors
  "The mutant survivors no law refutes, as `unjustified` answers them, with
   `check-fn` (the mutant port) applied ONCE to the whole machine so a caller
   can supply its own; `[]` when `check-fn` is nil."
  [compiled-machine check-fn]
  (if check-fn (vec (check-fn compiled-machine)) (unjustified compiled-machine)))

(defn report
  "The mutant report of `compiled-machine`: its guard mutants, the survivors
   `check-fn` (default `unjustified`) leaves unjustified, and the ORIGINAL
   machine's own reachable `domain-exits` with `:complete?`.

   `unjustified` alone answers only about the mutants, so it answers `[]` for a
   machine nobody mutated usefully — which reads as clean even when the
   original machine itself has a reachable state with no successor. The caller
   that must refuse such a machine reads `:domain-exits`; `check` refuses it
   earlier, so a direct caller of this report is the one that needs it."
  ([compiled-machine] (report compiled-machine nil))
  ([compiled-machine check-fn]
   (let [{:keys [exits complete?]} (domain-exits compiled-machine)]
     {:mutants (guard-mutants compiled-machine)
      :unjustified (survivors compiled-machine check-fn)
      :domain-exits exits
      :complete? complete?})))

(defn- moves-between-distinct-states
  "The [from to] pairs of an exploration's edges, self-loops removed."
  [edges]
  (into #{} (for [[from destinations] edges
                  [_ _ to] destinations
                  :when (not= from to)]
              [from to])))

(defn- stutter-equivalent?
  [original mutant]
  (and (:complete? original) (:complete? mutant)
       (empty? (:left-domain original)) (empty? (:left-domain mutant))
       (= (set (keys (:states original))) (set (keys (:states mutant))))
       (= (moves-between-distinct-states (:edges original))
          (moves-between-distinct-states (:edges mutant)))))

(defn classify
  "Split `survivors` (the mutants of `compiled-machine` no law refuted, as
   `unjustified` answers them) into `{:unjustified [...] :equivalent [...]}`.

   A survivor is `:equivalent`, class `:stutter-only`, when ALL of these hold:
   (1) both explorations, of `compiled-machine` and of the mutant, are
   exhaustive within `limit` states (default `deadlock/exploration-limit`);
   (2) their reachable state sets are equal; (3) their sets of moves between
   DISTINCT states, compared as [from to] pairs with self-loops removed, are
   equal; (4) no move of either leaves the state domain. The two machines then
   have the same behaviours up to stuttering: no invariant, dead-end check,
   liveness goal or law about a change of state can tell them apart. Every
   other survivor, one that carries no machine to explore included, stays in
   `:unjustified`. Each entry keeps the survivor's `:transition` and `:dropped`;
   an equivalent one adds `:class`.

   An original whose exploration has no move between distinct states (it
   reaches fewer than two states) is VACUOUS: every mutant that adds only
   self-loops, or nothing, would compare equal to it whatever its guard. The
   classification is then refused: every survivor stays `:unjustified` and
   the answer carries `:refusal {:reason ::vacuous-original :states n
   :moves 0}`. A machine lowered with its state domain missing explores
   exactly so."
  ([compiled-machine survivors]
   (classify compiled-machine survivors deadlock/exploration-limit))
  ([compiled-machine survivors limit]
   (let [original (delay (explore (stateful/machine compiled-machine) limit))
         vacuous (delay (let [{:keys [states edges]} @original
                              moves (moves-between-distinct-states edges)]
                          (when (empty? moves)
                            {:reason ::vacuous-original
                             :states (count states)
                             :moves (count moves)})))
         equivalent? (fn [{:keys [machine]}]
                       (and (seq (:transitions machine))
                            (stutter-equivalent?
                             @original (explore (stateful/machine machine) limit))))]
     (if-let [refusal (and (seq survivors) @vacuous)]
       {:unjustified (vec survivors) :equivalent [] :refusal refusal}
       (let [{equivalent true others false} (group-by (comp boolean equivalent?) survivors)]
         {:unjustified (vec others)
          :equivalent (mapv #(-> (select-keys % [:transition :dropped])
                                 (assoc :class :stutter-only))
                            equivalent)})))))

(m/=> guard-mutants [:=> [:cat [:map]] Mutants])
(m/=> unjustified
     [:function
      [:=> [:cat [:map]] Mutants]
      [:=> [:cat [:map] ifn?] Mutants]])
(def ^:private Classification
  [:map
   [:unjustified [:vector :map]]
   [:equivalent [:vector :map]]
   [:refusal {:optional true}
    [:map [:reason [:= ::vacuous-original]] [:states nat-int?] [:moves nat-int?]]]])

(m/=> classify
     [:function
      [:=> [:cat [:map] [:sequential :map]] Classification]
      [:=> [:cat [:map] [:sequential :map] nat-int?] Classification]])
