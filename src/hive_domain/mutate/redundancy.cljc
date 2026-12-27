(ns hive-domain.mutate.redundancy
  "Kernel form (form 1) of guard-mutant classification: a conjunct of a guard
   that the machine's invariants imply.

   For guard G = c AND rest of transition T, Inv the conjunction of the
   machine's invariants and a conjunct index i naming c, the obligation is
   `forall state, input: Inv AND rest IMPLIES c`: kind `:guard-redundancy`,
   subject `[machine T i]`. It is an ordinary portable expression AST, lowered
   by `hive-domain.lower.ansatz/lower` like any other law, so a backend that
   proves it admits the drop mutant as `:equivalent` at `:proven`. A proof
   that FAILS is not `:unprotected`: the invariants may be too weak, and the
   reachable-state form (`hive-domain.mutate.domain`) decides next.

   The premise holds only over states satisfying the invariants, so the
   invariants used are recorded on the obligation (`:invariants`): a caller
   that has not established them inductively proves a conditional, never a
   redundancy."
  (:require [hive-domain.expr :as expr]
            [hive-domain.lower.bounds :as bounds]
            [hive-domain.mutate :as mutate]
            [hive-domain.proof :as proof]
            [hive-domain.lower.obligation-id :as oid]
            [hive-domain.declared :as declared]
            [hive-domain.law-parameter :as law-parameter]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- conjuncts
  "`expression` as the top-level conjuncts of an `:and`, flattened, so the
   premise of `Inv AND rest` is one flat conjunction."
  [expression]
  (if (and (vector? expression) (= :and (first expression)))
    (mapcat conjuncts (rest expression))
    [expression]))

(defn- implication
  "`hypotheses` implying `goal`, one antecedent each, in order."
  [hypotheses goal]
  (reduce (fn [consequent hypothesis] [:implies hypothesis consequent])
          goal
          (reverse hypotheses)))

(defn obligation-id
  "The id of the guard-redundancy obligation of conjunct `index` of `transition`
   of `machine-id`."
  [machine-id transition index]
  (oid/machine-id :guard-redundancy machine-id transition [(inc index)]))

(defn- machine-invariants
  "The invariant ids `machine` declares: its own `:invariants`, else the
   `:hive-test.stateful` selection a compiled machine carries."
  [machine]
  (or (:invariants machine)
      (get-in machine [:hive-test.stateful :invariants])
      []))

(defn- invariant-expressions
  "The expressions of the `:invariant` laws named by `invariants`, in order."
  [artifact invariants]
  (->> invariants
       (map #(get-in artifact [:laws %]))
       (filter #(= :invariant (:kind %)))
       (mapv :expression)))

(defn- guard-terms
  "The top-level conjuncts of the guard `declaration` declares, none when it
   declares none."
  [declaration]
  (if-let [[_ guard] (declared/guard declaration)] (mutate/conjuncts guard) []))

(defn- binders
  "The types the guard of `declaration` is asked over: the MACHINE's state,
   whatever state type the transition declares, and the transition's input."
  [machine declaration]
  (merge (select-keys machine [:state]) (select-keys declaration [:input])))

(defn- refusal-of
  "Why `expression`, asked of `declaration` on `machine`, is not one the kernel
   may be given, or nil: the transition declares another state type than the
   machine's, the fragment does not hold it, or it reads a path of another type
   than the integers and the closed encodings of `types`."
  [machine declaration types expression]
  (let [params (binders machine declaration)
        read (expr/read-paths expression)]
    (or (some-> (first (law-parameter/step-differs machine declaration))
                (select-keys [:reason :expected :declared]))
        (expr/ansatz-refusal expression)
        (bounds/type-refusal types params (bounds/encodings types params read) read))))

(defn obligation
  "The guard-redundancy obligation of conjunct `conjunct` (0-based) of
   `transition`'s guard in machine `machine-id` of `artifact` (a compiled
   domain), or nil when the conjunct does not exist.

   `opts` is `{:machine-id :transition :conjunct}` plus `:invariants`, the
   invariant ids the premise is held to (default: the machine's declared
   invariants; pass only those established as inductive to narrow it). The
   answer is a proof obligation as `hive-domain.proof/obligation` shapes one:
   `{:law :kind :status :binders :expression :bounds :operators}` plus
   `:machine :transition :conjunct :removed :rest :invariants`. `:status` is
   `:ready-to-lower` when the kernel may be given the expression, else
   `:unsupported` with `:refusal` (`refusal-of`). `:removed` is the conjunct
   `c`, `:rest` the guard without it."
  [artifact {:keys [machine-id transition conjunct invariants]}]
  (let [machine (get-in artifact [:machines machine-id])
        invariants (or invariants (machine-invariants machine))
        declaration (get-in machine [:transitions transition])
        params (binders machine declaration)
        terms (guard-terms declaration)]
    (when (< conjunct (count terms))
      (let [removed (nth terms conjunct)
            rest (mutate/without-conjunct terms conjunct)
            premises (->> (concat (invariant-expressions artifact invariants)
                                  (conjuncts rest))
                          (remove true?)
                          distinct)
            expression (implication (vec premises) removed)
            types (:types (:domain artifact))
            read (expr/read-paths expression)
            encodings (bounds/encodings types params read)
            refusal (refusal-of machine declaration types expression)]
        (cond-> {:law (obligation-id machine-id transition conjunct)
                 :kind :guard-redundancy
                 :machine machine-id
                 :transition transition
                 :conjunct conjunct
                 :invariants (vec invariants)
                 :removed removed
                 :rest rest
                 :status (if (nil? refusal) :ready-to-lower :unsupported)
                 :binders params
                 :operators (expr/operators-in expression)
                 :expression expression
                 :bounds (bounds/of-paths types params read)}
          (seq encodings) (assoc :encodings encodings)
          refusal (assoc :refusal refusal))))))

(defn obligations
  "Every guard-redundancy obligation of each transition of `machine-id` in
   `artifact`, by obligation id: one per top-level conjunct of its guard."
  ([artifact machine-id]
   (obligations artifact machine-id
                (machine-invariants (get-in artifact [:machines machine-id]))))
  ([artifact machine-id invariants]
   (let [machine (get-in artifact [:machines machine-id])]
     (oid/distinct-index
      (sorted-map)
      (for [[transition-id declaration] (sort-by key (:transitions machine))
            index (range (count (guard-terms declaration)))
            :let [declared (obligation artifact {:machine-id machine-id
                                                 :transition transition-id
                                                 :conjunct index
                                                 :invariants invariants})]
            :when declared]
        [(:law declared) declared])))))

(defn discharging
  "The subject-free map `hive-domain.proof/attempt` takes from an obligation:
   `:law :kind :status :binders :expression :bounds :operators`, plus
   `:encodings` and `:refusal` when the obligation carries them. The subject
   keys (`:machine :transition :conjunct :invariants :removed :rest`) are
   left off: `attempt` reads only what the lowering and the certificate name."
  [{:keys [encodings refusal] :as obligation}]
  (cond-> (select-keys obligation [:law :kind :status :binders :expression
                                   :bounds :operators])
    (seq encodings) (assoc :encodings encodings)
    refusal (assoc :refusal refusal)))

(defn discharge
  "Attempt every guard-redundancy obligation of `machine-id` in `artifact`
   through `backend` (`{:prove :verify}`, as `hive-domain.proof/attempt`
   takes), by obligation id: the result of `attempt` plus the subject it
   answered (`:machine :transition :conjunct :invariants`), `:proven` only
   when the kernel verified the certificate."
  ([artifact machine-id backend]
   (discharge artifact machine-id backend
              (machine-invariants (get-in artifact [:machines machine-id]))))
  ([artifact machine-id backend invariants]
   (into (sorted-map)
         (map (fn [[id obligation]]
                [id (merge (select-keys obligation [:machine :transition
                                                    :conjunct :invariants])
                           (proof/attempt backend (discharging obligation)))]))
         (obligations artifact machine-id invariants))))
