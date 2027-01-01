(ns hive-domain.examples.todo
  "A todo list with a limit of two live todos and ids that are never reused, as
   one DomainSpec machine whose invariants are stated for the Ansatz kernel,
   which closes most of their obligations but not all (see Measured).
   Toy 1 of the proving ground: every invariant, step law and transition is
   generated per slot from the declarations below.

   The model. The kernel fragment has no maps or collections, so the list is
   three slots, one per todo id. Three ids with a limit of two make the limit
   reachable while an id is still free; with two ids the limit guard would be
   vacuous. The todo text is a wire fact (validated at the boundary) and no
   guard reads it, so it is not modelled.

     :slot-<r>  [:enum :free :open :done :gone]  lifecycle of id r; :gone is final
     :next      [:int {:min 1 :max 4}]           next id to allocate; 4 = all used
     :live      [:int {:min 0 :max 3}]           open or done todos
     :done      [:int {:min 0 :max 3}]           done todos

   `:live` and `:done` go up to 3 although the limit is 2: the headroom keeps
   an add over the limit INSIDE the type, so the kernel sees it. With 0..2 the
   step leaves the type and its obligation closes vacuously; `check` refuses
   that machine for the step (the `:narrow-type` twin shows both).

   Transitions, five per slot r (the fragment has no `:if`), input `{}`:

     add-<r>          [:and [:= next r] [:< live limit]]  slot open, next+1, live+1
     complete-<r>     [:= slot :open]   slot done, done+1 (weakly fair)
     reopen-<r>       [:= slot :done]   slot open, done-1
     remove-open-<r>  [:= slot :open]   slot gone, live-1
     remove-done-<r>  [:= slot :done]   slot gone, live-1, done-1

   Clearing all done todos is a sequence of remove-done steps here; an atomic
   clear needs `:if`.

   Invariants, stated as one induction (initial state and every transition). A
   step assumes all invariants first, and in the second round only those that are
   left (see Measured):

     free-is-unallocated-<r>    slot r free  =>  next <= r
     unallocated-is-free-<r>    next <= r    =>  slot r free
     next-in-range              next <= 4
     live-bounded               live <= limit   (the limit)
     live-le-allocated          live <= next - 1 (a lemma: without it omega
                                runs out of budget on live-bounded at add)
     done-le-live               done <= live
     id-<r>-follows-a-removal   for an id above the limit: allocated only after
                                an earlier id is gone (without it 4 invariant
                                states, next 4 with two live and slot 3 gone,
                                are unreachable and the domain is not the
                                reachable set)
     live-counts-slots-<bits>   one implication per live/not-live pattern of
                                the three slots: the pattern => live = its count
     done-counts-slots-<bits>   the same over done

   The counting invariants are eight implications each because the fragment on
   this branch refuses `:if`; `live-counts-if` is the single-law form, which
   the lowering refuses by name until the widened kernel fragment lands.

   Step laws, proven as plain laws (every invariant and the guard as
   hypotheses, the next state through `inductive/successor`):

     gone-is-final-<r>.<t>.1             slot r gone stays gone
     next-never-decreases.<t>.1          next' >= next: ids are never reused
     frame-<r>.<t>.1                     a transition of another slot leaves slot r
     complete-only-touches-done.<t>.1    complete and reopen keep live

   Liveness `open-eventually-settled-<r>` (an open todo is eventually done or
   gone) holds only under weak fairness of `complete-<r>`, an assumption about
   the user declared on that transition; it is for the model checker, never
   `:proven`.

   Twins, each one changed option of the same declaration (`twin-spec`):

     :over-limit   add drops the limit conjunct
     :id-reuse     add drops the next-id conjunct
     :resurrect    reopen also fires from :gone
     :narrow-type  :over-limit with :live typed 0..2: the vacuity control.
                   The kernel alone PROVES it although the add is defective;
                   `check` refuses the machine, naming add-3 with two live

   `check` also refuses :id-reuse and :resurrect, whose defective step leaves
   the state type from a reachable state. The headroom of :over-limit keeps the
   step inside the type; `check` names the state that breaks the limit.

   Measured (Ansatz 0.2.715, 2026-12-03): 28 of 4096 typed states satisfy the
   invariants, all reachable; TLC through recife finds the same 28. The 96 step
   laws are proven. Of the 432 inductive obligations 306 are proven
   (2026-12-23); the other 126, steps of 20 counting, allocation and
   done-le-live invariants, end with 'omega work budget exhausted' (27
   invariants as hypotheses), none refuted.

   A step assumes all 27, and what is assumed must itself be proven
   (`hive-domain.induction`). So the steps of the other 7 invariants are proven
   again from those 7 alone: 105 more obligations, all proven (Ansatz 0.2.748,
   2026-12-28). `live-bounded` (the limit), `live-le-allocated`,
   `next-in-range`, `free-is-unallocated-3` and `unallocated-is-free-<r>` are
   `:proven`. The second round took 20 s of kernel time; the first, with the
   plain laws, 584 s. That the 20 invariants left open hold is established by
   exploration, not by proof."
  (:require [hive-domain.core :as domain]
            [hive-domain.expr :as expr]
            [hive-domain.lower.inductive :as inductive]
            [hive-domain.state-domain :as state-domain]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def slots
  "The todo ids of the model, one slot each."
  [1 2 3])

(def limit
  "How many todos may be live at once."
  2)

(def actions
  "The per-slot transition families, in declaration order."
  ["add" "complete" "reopen" "remove-open" "remove-done"])

(def state-fields
  "Every field of the state, in a fixed order."
  [:slot-1 :slot-2 :slot-3 :next :live :done])

(def ^:private live-values #{:open :done})
(def ^:private not-live-values #{:free :gone})
(def ^:private not-done-values #{:free :open :gone})

(defn- field [k] [:get [:var :state] k])
(defn- slot-key [r] (keyword (str "slot-" r)))
(defn- slot [r] (field (slot-key r)))

(def ^:private next-id (field :next))
(def ^:private live (field :live))
(def ^:private done (field :done))

;; -----------------------------------------------------------------------------
;; Invariants
;; -----------------------------------------------------------------------------

(def ^:private patterns
  "Every subset of the slots, as one boolean per slot in slot order."
  (vec (for [a [true false] b [true false] c [true false]] [a b c])))

(defn- pattern-label [pattern]
  (apply str (map #(if % "1" "0") pattern)))

(defn- counts-slots
  "`[label assert]` per pattern: when exactly the slots marked true are in
   `inside` (the rest in `outside`), `counter` equals how many are marked."
  [prefix counter inside outside]
  (for [pattern patterns]
    [(str prefix "-" (pattern-label pattern))
     [:implies
      (into [:and] (map (fn [r member?] [:in (slot r) (if member? inside outside)])
                        slots pattern))
      [:= counter (count (filter true? pattern))]]]))

(defn- allocation-invariants []
  (concat
   (for [r slots]
     [(str "free-is-unallocated-" r) [:implies [:= (slot r) :free] [:<= next-id r]]])
   (for [r slots]
     [(str "unallocated-is-free-" r) [:implies [:<= next-id r] [:= (slot r) :free]]])))

(defn- removal-invariants
  "An id above the limit is allocated only after an earlier id was removed:
   when it was added at most `limit - 1` todos were live, and an allocated
   todo that is not live is gone for good."
  [limit]
  (for [r slots :when (> r limit)]
    [(str "id-" r "-follows-a-removal")
     [:implies [:in (slot r) #{:open :done :gone}]
      (into [:or] (for [q slots :when (< q r)] [:= (slot q) :gone]))]]))

(defn- invariant-asserts
  "`[label assertion]` of every invariant under `limit`, in declaration order."
  [limit]
  (vec (concat
        (allocation-invariants)
        [["next-in-range" [:<= next-id 4]]
         ["live-bounded" [:<= live limit]]
         ["live-le-allocated" [:<= live [:- next-id 1]]]
         ["done-le-live" [:<= done live]]]
        (removal-invariants limit)
        (counts-slots "live-counts-slots" live live-values not-live-values)
        (counts-slots "done-counts-slots" done #{:done} not-done-values))))

(def invariant-labels
  "The machine invariants under the default limit, in declaration order."
  (mapv first (invariant-asserts limit)))

(def live-counts-if
  "`live-counts-slots` as ONE law, the live count as a sum of `:if` terms. The
   kernel fragment on this branch refuses `:if`; the eight implications above
   state the same thing inside it."
  [:= live (into [:+] (for [r slots] [:if [:in (slot r) live-values] 1 0]))])

;; -----------------------------------------------------------------------------
;; Transitions
;; -----------------------------------------------------------------------------

(def twins
  "The defective twins `twin-spec` builds, each one changed option."
  #{:over-limit :id-reuse :resurrect :narrow-type})

(defn- add-guard
  "The add guard of slot `r`: `r` is the next id and, only for an id above the
   limit, fewer than `limit` todos are live (below it the invariants already
   imply that, and a conjunct no mutant can kill is not written). The
   over-limit twins drop the limit; the id-reuse twin checks only the limit."
  [twin limit r]
  (case twin
    (:over-limit :narrow-type) [:= next-id r]
    :id-reuse [:< live limit]
    (if (> r limit)
      [:and [:= next-id r] [:< live limit]]
      [:= next-id r])))

(defn- reopen-guard
  "The reopen guard of slot `r`; the resurrect twin also reopens a gone todo."
  [twin r]
  (if (= :resurrect twin)
    [:in (slot r) #{:done :gone}]
    [:= (slot r) :done]))

(defn- slot-moves
  "`[action guard updates]` of the five transitions of slot `r`."
  [{:keys [twin limit]} r]
  (let [k (slot-key r)]
    [["add" (add-guard twin limit r)
      {k :open :next [:+ next-id 1] :live [:+ live 1]}]
     ["complete" [:= (slot r) :open] {k :done :done [:+ done 1]}]
     ["reopen" (reopen-guard twin r) {k :open :done [:- done 1]}]
     ["remove-open" [:= (slot r) :open] {k :gone :live [:- live 1]}]
     ["remove-done" [:= (slot r) :done] {k :gone :live [:- live 1] :done [:- done 1]}]]))

(defn- transition
  "The declaration of `action` on slot `r` under the ids of `id`."
  [id r [action guard updates]]
  (cond-> {:id (id (str action "-" r)) :state (id "state") :input (id "no-input")
           :input-domain [{}] :guard guard :updates updates}
    (= "complete" action) (assoc :fairness :weak)))

(defn- transitions
  "Every transition of the machine, by id."
  [id options]
  (into (sorted-map)
        (for [r slots
              move (slot-moves options r)
              :let [declaration (transition id r move)]]
          [(:id declaration) declaration])))

;; -----------------------------------------------------------------------------
;; Step laws
;; -----------------------------------------------------------------------------

(defn- catalogue
  "`{:id :slot :action}` of every transition, from the names alone."
  [run]
  (for [r slots a actions]
    {:id (keyword run (str a "-" r)) :slot r :action a}))

(defn- step-law
  "A step law checked on transition `id` of `machine`: the premise is every
   invariant and the guard, so it covers every step the transition takes;
   the law's own `preconditions` sit in the claim about `next-of`. The todo
   transitions take no input, so `:checked-on` names the transition only."
  [spec machine-id {:keys [id]} [label preconditions claim]]
  (let [{:keys [state invariants transitions]} (get-in spec [:machines machine-id])
        {:keys [guard updates]} (get transitions id)
        next-of #(inductive/successor % updates {})
        hypotheses (mapv #(get-in spec [:laws % :assert]) invariants)
        claim (claim next-of)]
    [(keyword (namespace machine-id) (str label "." (name id) ".1"))
     {:kind :relation
      :params {:state state}
      :when (into [:and] (conj hypotheses guard))
      :assert (case (count preconditions)
                0 claim
                1 [:implies (first preconditions) claim]
                [:implies (into [:and] preconditions) claim])
      :checked-on {:transition id}
      :targets #{:ansatz}}]))

(defn- step-claims
  "`[label preconditions claim]` of every step law about `move`."
  [{own :slot action :action}]
  (concat
   (for [r slots]
     [(str "gone-is-final-" r) [[:= (slot r) :gone]]
      (fn [next-of] [:= (next-of (slot r)) :gone])])
   [["next-never-decreases" [] (fn [next-of] [:>= (next-of next-id) next-id])]]
   (for [r slots :when (not= r own)]
     [(str "frame-" r) [] (fn [next-of] [:= (next-of (slot r)) (slot r)])])
   (when (#{"complete" "reopen"} action)
     [["complete-only-touches-done" [] (fn [next-of] [:= (next-of live) live])]])))

(defn step-laws
  "The step properties as plain laws over the machine `machine-id` of `spec`,
   one per transition: gone is final, next never decreases, each transition
   leaves the other slots alone, complete and reopen keep `:live`."
  [spec machine-id]
  (into (sorted-map)
        (for [move (catalogue (namespace machine-id))
              claim (step-claims move)]
          (step-law spec machine-id move claim))))

;; -----------------------------------------------------------------------------
;; The DomainSpec
;; -----------------------------------------------------------------------------

(def initial
  "Every slot free, id 1 next, nothing live."
  {:slot-1 :free :slot-2 :free :slot-3 :free :next 1 :live 0 :done 0})

(def terminal
  "The one intended end: every id allocated and removed. Ids are never reused,
   so with three slots gone no add, complete, reopen or remove is enabled.
   Every other state has a move, so the deadlock check accepts exactly this."
  (into [:and] (map (fn [r] [:= (slot r) :gone])) slots))

(defn- state-type
  [id {:keys [twin]}]
  (let [counter [:int {:min 0 :max (if (= :narrow-type twin) 2 3)}]]
    [:map {:closed true}
     [:slot-1 (id "slot")] [:slot-2 (id "slot")] [:slot-3 (id "slot")]
     [:next [:int {:min 1 :max 4}]]
     [:live counter]
     [:done counter]]))

(defn- invariant-law [id [label assert]]
  [(id label) {:kind :invariant :params {:state (id "state")}
               :assert assert :targets #{:ansatz}}])

(defn- settled-law [id r]
  [(id (str "open-eventually-settled-" r))
   {:kind :leads-to :params {:state (id "state")}
    :when [:= (slot r) :open]
    :assert [:in (slot r) #{:done :gone}]
    :targets #{:recife}}])

(defn- liveness-ids [id]
  (mapv #(id (str "open-eventually-settled-" %)) slots))

(defn- base-spec
  "The machine without step laws, built from `options` `{:twin :limit}`."
  [run options]
  (let [id #(keyword run %)
        asserts (invariant-asserts (:limit options))]
    {:domain/id (id "v1")
     :domain/version "0.1.0"
     :types {(id "slot") {:schema [:enum :free :open :done :gone]}
             (id "state") {:schema (state-type id options)}
             (id "no-input") {:schema [:map {:closed true}]}}
     :operations {}
     :laws (into {}
                 (concat (map #(invariant-law id %) asserts)
                         (map #(settled-law id %) slots)))
     :machines
     {(id "list")
      {:state (id "state")
       :initial initial
       :terminal terminal
       :commands {}
       :invariants (mapv (comp id first) asserts)
       :liveness (liveness-ids id)
       :transitions (transitions id options)}}}))

(defn- with-step-laws
  [spec run]
  (update spec :laws merge (step-laws spec (keyword run "list"))))

(defn invariant-states
  "Every value of the machine's state type at which all its invariants hold."
  [spec machine-id]
  (let [{:keys [state invariants]} (get-in spec [:machines machine-id])
        asserts (map #(get-in spec [:laws % :assert]) invariants)
        {:keys [values]} (state-domain/finite-domain spec state)]
    (filterv (fn [value] (every? #(expr/evaluate % {:state value}) asserts))
             values)))

(defn spec
  "The correct machine `<run>/list`, its invariants and step laws, under ids in
   the namespace `run` (default `\"todo\"`). `options` `{:limit n}` changes the
   limit (default 2). The declared state domain is the set of states at which
   every invariant holds, so `defmachine` inlines a small domain; the proofs
   never read it."
  ([] (spec "todo"))
  ([run] (spec run {}))
  ([run options]
   (let [machine-id (keyword run "list")
         declared (with-step-laws (base-spec run (merge {:limit limit} options)) run)]
     (assoc-in declared [:machines machine-id :state-domain]
               (invariant-states (domain/normalize declared) machine-id)))))

(defn twin-spec
  "The defective twin `twin` (one of `twins`) under ids in the namespace
   `run`. Its state domain is the whole state type, so the evaluator can reach
   the broken states."
  ([twin] (twin-spec twin "todo"))
  ([twin run]
   {:pre [(contains? twins twin)]}
   (with-step-laws (base-spec run {:twin twin :limit limit}) run)))

(defn compile-spec
  "Compile the correct machine on demand; avoids registry work at ns load."
  []
  (domain/compile-domain (spec)))
