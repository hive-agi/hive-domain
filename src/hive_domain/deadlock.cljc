(ns hive-domain.deadlock
  "Reachable dead ends of a machine with declared transitions: states where no
   declared move is enabled.

   Terminal states are declared, never derived. A dead end is an accepted end
   only where the machine's `:terminal` predicate holds; every other dead end
   is undeclared, and a model checker reports it as a deadlock. Without
   `:terminal` the machine never stops, so every dead end is undeclared."
  (:require [hive-domain.expr :as expr]
            [hive-domain.transition :as transition]
            [hive-domain.values :as values]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def exploration-limit
  "Most states one exploration visits: the enumeration limit every finite
   state domain is already held under."
  values/enumeration-limit)

(defn with-machine-domain
  "`machine` with its machine-level `:state-domain` given to every transition
   that declares none, as `hive-domain.core` compiles a machine. A
   transition's own `:state-domain` is kept.

   A transition's guard and step decide state membership from the
   transition's OWN `:state-domain`. A certificate view
   (`hive-domain.certificate/machine-view`) keeps the domain on the machine,
   so read as it stands every guard is false: it explores one state, which is
   stuck. Every exploration here reads the machine through this first, so a
   view explores exactly as the compiled machine it was read from."
  [{:keys [state-domain transitions] :as machine}]
  (cond-> machine
    (and (some? state-domain) (seq transitions))
    (assoc :transitions
           (into (empty transitions)
                 (map (fn [[id declaration]]
                        [id (cond-> declaration
                              (not (contains? declaration :state-domain))
                              (assoc :state-domain state-domain))]))
                 transitions))))

(defn terminal?
  "True when `machine` declares `:terminal` and it evaluates to exactly `true`
   in `state`. Any other value, `0` or a keyword included, is not terminal: a
   `:terminal` that is not a predicate can never silence a dead end.
   `hive-domain.core/check` refuses such a `:terminal` by name.

   A fault (a `:terminal` naming an undeclared path) is not `true` either, so
   it never accepts a dead end."
  [machine state]
  (and (contains? machine :terminal)
       (true? (expr/evaluate (:terminal machine) {:state state}))))

(defn domain-indexes
  "Transition id -> its `transition/domain-index`, built once for repeated
   queries over these same declarations. The indexes of other transitions give
   wrong answers, without an error."
  [transitions]
  (update-vals transitions transition/domain-index))

(defn- moves-on?
  "True when `move` is enabled in `state` and changes it. `indexes` from
   `domain-indexes`; nil scans."
  [transitions indexes state {:keys [transition input]}]
  (let [declaration (get transitions transition)
        index (get indexes transition)]
    (and (transition/enabled? declaration index state input)
         (not= state (transition/step declaration index state input)))))

(defn- stuck? [transitions indexes moves state]
  (not-any? (partial moves-on? transitions indexes state) moves))

(defn dead-end?
  "True when no enabled move changes `state`. A move that leaves the state as
   it is counts as no step, as in recife: recife adds an inequality check to
   every step, so a process returning an unchanged db is not enabled. TLC
   itself counts a self-loop as a successor, so the printed TLA+ module and
   the recife path can disagree on a state whose only enabled moves leave it
   unchanged. An enabled move whose successor leaves the domain is not a dead
   end: it is a domain exit."
  [{:keys [transitions] :as machine} state]
  ;; one state: an index would walk every domain once, more than the scans
  ;; it saves, so this one asks the scanning arities
  (stuck? transitions nil (transition/moves machine) state))

(defn dead-end-predicate
  "Like `dead-end?`, but for repeated queries over an already indexed machine.
   `indexes` must come from the same transitions (after `with-machine-domain`
   if needed): those of others give wrong answers, without an error. Capture the moves and use the same stutter/exit rules."
  [{:keys [transitions] :as machine} indexes]
  (let [moves (transition/moves machine)]
    (partial stuck? transitions indexes moves)))

(defn- successors [transitions indexes moves state]
  (keep (fn [{:keys [transition input]}]
          (transition/step (get transitions transition) (get indexes transition)
                           state input))
        moves))

(defn- explore
  "States reachable from `:initial`, breadth first, stopping before the
   `limit`-th state is passed. `indexes` from `domain-indexes`."
  [{:keys [initial transitions]} indexes moves limit]
  (loop [seen #{initial} order [initial] frontier [initial]]
    (let [fresh (into [] (comp (mapcat (partial successors transitions indexes moves))
                               (distinct) (remove seen))
                      frontier)]
      (cond
        (empty? fresh) {:states order :complete? true}
        (> (+ (count order) (count fresh)) limit) {:states order :complete? false}
        :else (recur (into seen fresh) (into order fresh) fresh)))))

(defn reachable
  "The states of `machine` (`:initial`, `:transitions`) reachable through
   steps that stay in the domain, breadth first, as `{:states :complete?}`:
   the exploration `dead-ends` reads. `:complete?` is false when it stopped
   at `limit` states (default `exploration-limit`). A machine-level
   `:state-domain` is the domain of every transition that declares none
   (`with-machine-domain`), so a certificate view explores as its compiled
   machine does."
  ([machine] (reachable machine exploration-limit))
  ([machine limit]
   (let [machine (with-machine-domain machine)]
     (explore machine (domain-indexes (:transitions machine))
              (transition/moves machine) limit))))

(def DeadEnds
  "Dead ends found by one bounded exploration. `:status` `:explored` means
   `:states` is every dead end; `:incomplete` (`:complete?` false) means the
   exploration stopped at `:limit` states and dead ends past it are not
   listed, so `:states` is never the whole answer."
  [:map
   [:status [:enum :explored :incomplete]]
   [:states [:vector :any]]
   [:explored nat-int?]
   [:limit pos-int?]
   [:complete? :boolean]])

(defn dead-ends
  "The reachable states of `machine` (`:initial`, `:transitions`) with no
   enabled move, in breadth-first order, exploring at most `limit` states
   (default `exploration-limit`). A machine-level `:state-domain` is the
   domain of every transition that declares none (`with-machine-domain`):
   read without it, a certificate view reports its initial state as a dead
   end it does not have."
  ([machine] (dead-ends machine exploration-limit))
  ([machine limit]
   (let [{:keys [transitions] :as machine} (with-machine-domain machine)
         indexes (domain-indexes transitions)
         moves (transition/moves machine)
         {:keys [states complete?]} (explore machine indexes moves limit)]
     {:status (if complete? :explored :incomplete)
      :states (filterv (partial stuck? transitions indexes moves) states)
      :explored (count states)
      :limit limit
      :complete? complete?})))

(defn undeclared-dead-ends
  "The `dead-ends` where the declared `:terminal` does not hold: the states a
   model checker reports as deadlocks."
  ([machine] (undeclared-dead-ends machine exploration-limit))
  ([machine limit]
   (update (dead-ends machine limit) :states
           (partial filterv #(not (terminal? machine %))))))

(defn- finding
  "The finding of one machine's `undeclared-dead-ends` entry, or nil when it
   lists no state: `:exhaustive?` true when the exploration reached every
   reachable state (`:status :explored`), false when the limit cut it short."
  [machine-id {:keys [status states explored limit]}]
  (when (seq states)
    {:kind :undeclared-dead-end
     :subject [machine-id :dead-end]
     :reason :undeclared-dead-end
     :states states
     :exhaustive? (= :explored status)
     :explored explored
     :limit limit}))

(defn findings
  "`{:errors :warnings}` of `entries`, machine id -> its `undeclared-dead-ends`
   entry (an entry without `:states`, a machine not explored, gives nothing).
   An undeclared dead end found by an exhaustive exploration is an error: the
   machine can stop where its `:terminal` says it may not. One found by an
   exploration the limit cut short is a warning (`:exhaustive? false`): it is
   real, but the states past the limit were never seen, so the answer is not
   the whole one. Both are in machine-id order."
  [entries]
  (let [all (keep (fn [[id entry]] (finding id entry)) (sort-by key entries))]
    {:errors (filterv :exhaustive? all)
     :warnings (filterv (complement :exhaustive?) all)}))

(m/=> terminal? [:=> [:cat :map :any] :boolean])
(m/=> dead-end? [:=> [:cat :map :any] :boolean])
(m/=> domain-indexes
      [:=> [:cat [:maybe [:map-of :any :map]]] [:map-of :any transition/DomainIndex]])
(m/=> dead-end-predicate
      [:=> [:cat :map [:maybe [:map-of :any transition/DomainIndex]]] ifn?])
(m/=> reachable [:function
                 [:=> [:cat [:map [:initial :any]]]
                  [:map [:states [:vector :any]] [:complete? :boolean]]]
                 [:=> [:cat [:map [:initial :any]] pos-int?]
                  [:map [:states [:vector :any]] [:complete? :boolean]]]])
(m/=> dead-ends [:=> [:cat [:map [:initial :any]]] DeadEnds])
(m/=> undeclared-dead-ends [:=> [:cat [:map [:initial :any]]] DeadEnds])
