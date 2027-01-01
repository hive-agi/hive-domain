(ns hive-domain.transition
  "Pure interpreter for finite, declarative domain transitions."
  (:require [hive-domain.expr :as expr]
            [malli.core :as m]
            [hive-domain.declared :as declared]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private Compiled
  "An expression beside a delay of the function it compiles to."
  [:map [:expression :any] [:run [:fn delay?]]])

(def DomainIndex
  "What `domain-index` answers for one transition."
  [:map
   [:state-domain set?]
   [:input-domain set?]
   [:guard Compiled]
   [:updates [:map-of :any Compiled]]])

(defn- compiled
  "The `Compiled` of `expression`: `compile` validates it at the first use."
  [compile expression]
  {:expression expression :run (delay (compile expression))})

(defn- run
  "The value of `expression` in `environment`: by the function of `entry` when
   that was compiled from this very expression, else by `interpret`."
  [entry interpret expression environment]
  (if (and entry (identical? expression (:expression entry)))
    (@(:run entry) environment)
    (interpret expression environment)))

(defn domain-index
  "Hash sets of the transition's finite state and input domains, and its guard
   and updates compiled. Build it once where the transition is lowered and pass
   it to `enabled?`, `step` and `in-state-domain?`, which then decide membership
   by lookup instead of scanning the domain vectors, and validate each
   expression once instead of at every call.

   Pass it with the transition it was built from. The domains of another
   transition are not noticed: membership is then answered for the wrong one. A
   guard or an update that is not the one the index was built from is noticed,
   and is validated and read as itself.

   Membership is Clojure equality, as in the scan: each domain is poured into a
   fresh hash set, never kept as given, so a domain declared as a sorted set is
   not looked up by its comparator. Domain values and inputs are Clojure values;
   a java.util collection equal to a member is found by the scan and not by the
   index (EDN never yields one). The index realises the whole domain when the
   transition is lowered."
  [{:keys [state-domain input-domain updates] :as transition}]
  {:state-domain (into #{} state-domain)
   :input-domain (into #{} input-domain)
   :guard (compiled expr/compile-predicate (declared/guard transition false))
   :updates (into {}
                  (map (fn [[field expression]]
                         [field (compiled expr/compile-expression expression)]))
                  updates)})

(defn- member?
  "True when `value` is one of the transition's `role` domain values: a lookup
   in `index` when one is given, else a scan of the declared vector."
  [transition index role value]
  (boolean
   (if index
     (contains? (get index role) value)
     (some #(= value %) (get transition role)))))

(defn in-state-domain?
  "True when `state` is one of the transition's declared finite states."
  ([transition state] (in-state-domain? transition nil state))
  ([transition index state] (member? transition index :state-domain state)))

(def holds?
  "The guard-position rule, a var alias of `hive-domain.expr/holds?`: a fault
   is false, so a typo'd variable keeps a transition disabled instead of
   enabling it. The alias is the same var, so qualifying `expr/holds?` reaches
   `enabled?`."
  #'expr/holds?)

(defn enabled?
  "True when state lies in the declared finite whole-state domain, input is a
   declared value, and the existing Expr guard evaluates true. `index`, from
   `domain-index` of this transition, turns both domain checks into lookups.

   A guard reading an undeclared path is a fault, and a fault is not true: the
   transition stays DISABLED. So does one that declares no guard at all."
  ([transition state input] (enabled? transition nil state input))
  ([transition index state input]
   (boolean
    (and (map? state)
         (member? transition index :state-domain state)
         (member? transition index :input-domain input)
         (run (:guard index) holds? (declared/guard transition false)
              {:state state :input input})))))

(defn moves
  "Every declared [transition-id input] pair in deterministic order."
  [machine]
  (vec (for [[transition-id declaration] (sort-by key (:transitions machine))
             input (:input-domain declaration)]
         {:transition transition-id :input input})))

(defn- written
  "Field -> the value its update expression evaluates to, every expression
   read against the same pre-state. A fault stands in as its map."
  [{:keys [updates]} index state input]
  (let [environment {:state state :input input}]
    (into {}
          (map (fn [[field expression]]
                 [field (run (get-in index [:updates field]) expr/evaluate
                             expression environment)]))
          updates)))

(defn step
  "Apply all update expressions against the same pre-state when enabled, else nil.
   The result is nil unless it lies within the explicit finite state domain.
   `index`, from `domain-index` of this transition, makes membership a lookup.

   An update reading an undeclared path is a fault, and a fault stands in the
   value position as its map: the next state carries it instead of a nil. A
   state whose values include a fault is not a known state, so the finite
   domain membership test cannot decide it and the step is returned as it
   stands rather than silently dropped.

   The nil of an enabled step that leaves the domain reads as no move:
   `domain-exits` names those steps."
  ([transition state input] (step transition nil state input))
  ([transition index state input]
   (when (enabled? transition index state input)
     (let [changes (written transition index state input)
           next-state (merge state changes)]
       (when (or (some expr/fault? (vals changes))
                 (in-state-domain? transition index next-state))
         next-state)))))

(defn domain-exits
  "Every enabled step of `transition` that leaves its finite state domain, as
   `{:state :input :next}` in domain order: the pairs of the state x input
   product at which the transition is enabled and its updates write a `:next`
   that is not a declared state (one carrying a fault included). Empty means
   the transition is closed under its steps. `step` answers such a pair with
   nil, which a caller that keeps only successors reads as no move, so
   whoever must refuse the declaration asks here. Lazy; the domain index is
   built and the guard validated once for the product, whose pairs are all
   declared, so the guard alone enables them. A malformed guard throws at the
   call, also when the product is empty."
  [{:keys [state-domain input-domain] :as transition}]
  (let [index (domain-index transition)
        guard-holds? (expr/compile-predicate (declared/guard transition false))]
    (for [state state-domain
          input input-domain
          :when (and (map? state) (guard-holds? {:state state :input input}))
          :let [next-state (merge state (written transition index state input))]
          :when (not (in-state-domain? transition index next-state))]
      {:state state :input input :next next-state})))

(m/=> domain-index [:=> [:cat [:map]] DomainIndex])
(m/=> in-state-domain? [:function
                        [:=> [:cat [:map] :any] :boolean]
                        [:=> [:cat [:map] [:maybe DomainIndex] :any] :boolean]])
(m/=> enabled? [:function
                [:=> [:cat [:map] :map :any] :boolean]
                [:=> [:cat [:map] [:maybe DomainIndex] :map :any] :boolean]])
(m/=> moves [:=> [:cat [:map]] [:vector [:map [:transition :qualified-keyword] [:input :any]]]])
(m/=> step [:function
            [:=> [:cat [:map] :map :any] [:maybe :map]]
            [:=> [:cat [:map] [:maybe DomainIndex] :map :any] [:maybe :map]]])
(m/=> domain-exits [:=> [:cat [:map]]
                    [:sequential [:map [:state :map] [:input :any] [:next :map]]]])


(defmacro deftransition
  "Declare inert transition data at compile time; perform no validation or I/O."
  [name declaration]
  `(def ~name '~declaration))
