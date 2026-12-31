(ns hive-domain.compat.names
  "What a name of a contract stands for: a parameter, the state, a value the
   environment binds, or the result.

   A result may go by any name, and a contract does not say which. The rule, one
   for both sides (`canonical-pair`):

     state      a name in a `:frame` or an `:effect`, or whose value before the
                call appears in the contract, in either spelling (`state-of`)
     result     one of `result-names`; else the only name of the postcondition
                that is no parameter, no state and not read by the precondition,
                when the other side does not use that name for something else
     otherwise  not clear, and the pair is refused (`unclear`)"
  (:require [hive-domain.expr :as expr]
            [hive-domain.old-name :as old-name]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def result-names
  "The names reserved for a contract's result, the canonical one first."
  [:result :output :refine/ret])

(def ambient-namespaces
  "Name namespaces whose variables the ENVIRONMENT binds rather than a side's
   `:params`: `old`, and every namespace that starts with `old.`, for values
   before a call and `refine` for variant snapshots
   (`hive-domain.examples.refine` reserves them). A contract reads them without
   declaring them, so they are bound and need no partner."
  #{"old" "refine"})

(defn ambient?
  "True when `x` is an ambient name, which no side has to declare."
  [x]
  (or (old-name/old? x)
      (and (keyword? x) (contains? ambient-namespaces (namespace x)))))

(defn reserved?
  "True when `x` is a name no parameter can have: an ambient one, which one in a
   namespace `old.<ns>` is too, the value of a name in `<ns>` before a call."
  [x]
  (ambient? x))

(defn- read-by [{:keys [pre post]}]
  (into (set (expr/variables-in pre)) (expr/variables-in post)))

(defn- assigned
  "The names `contract` says a call may change: its `:frame`, and what its
   `:effect` assigns."
  [{:keys [frame effect]}]
  (into (set frame) (filter keyword?) (when (map? effect) (keys effect))))

(defn- computed-from
  "The names the `:effect` and the `:result` of a refinement contract
   (`hive-domain.examples.refine`) read: parameters, and state before the call."
  [{:keys [effect result]}]
  (into #{}
        (comp (filter expr/expression?) (mapcat expr/variables-in))
        (cons result (when (map? effect) (vals effect)))))

(defn- mentioned
  "Every name that appears in `contract`, or on its side of the map between the
   names of a `canonical-pair`."
  [contract]
  (-> (assigned contract)
      (into (keys (:params contract)))
      (into (read-by contract))
      (into (computed-from contract))
      (into (::mapped contract))))

(defn owners
  "The variables whose value before the call the old name `x` may be in
   `contract`, sorted: `:a/n` for `:old.a/n`; for `:old/n` every variable called
   `n` that the contract has, `:n` or in a namespace, as `:a/n`; `:n` when it has
   none."
  [contract x]
  (let [variable (old-name/base-name x)
        called? #(and (not (ambient? %)) (= (name variable) (name %)))]
    (or (when-not (namespace variable)
          (seq (sort (filter called? (mentioned contract)))))
        [variable])))

(defn state-of
  "The names `contract` treats as state: those it says a call may change, those
   its `:effect` or `:result` reads beside the parameters, and every variable
   whose value before the call appears in it, in either spelling (`owners`), or
   in the map between the names of a `canonical-pair`. A map alone does not make
   a parameter state."
  [contract]
  (let [changed (comp (filter old-name/old?) (mapcat #(owners contract %)))]
    (-> (into #{} changed (::mapped contract))
        (into (computed-from contract))
        (as-> found (reduce disj found (keys (:params contract))))
        (into (assigned contract))
        (into changed (mentioned (dissoc contract ::mapped))))))

(defn names-of
  "Every name `contract` declares as a parameter, treats as state or reads."
  [contract]
  (-> (state-of contract) (into (keys (:params contract))) (into (read-by contract))))

(defn- own-result
  "What `contract` by itself says of the name of its result: `{:told x}` for one
   of `result-names`; `{:guess x}` for the only name of its postcondition that is
   no parameter, no state and not read by its precondition; `{:unclear names}`
   for several such names; or nil. `:result` stays the result where a
   precondition reads it."
  [{:keys [params pre post] :as contract}]
  (let [placed (-> (state-of contract)
                   (into (keys params))
                   (into (remove #{:result}) (expr/variables-in pre)))
        free (into #{} (remove placed) (expr/variables-in post))
        told (some free result-names)
        [x & more :as left] (sort (remove reserved? free))]
    (cond
      told {:told told}
      more {:unclear (vec left)}
      x {:guess x})))

(defn- judged
  "`found`, what a side says of its result, after a look at the other side. `own`
   are the other names of the side, `others` those of the other side, and
   `partner?` says whether the map relates a name to one of `others`. A name told
   that is something else there is no result. A guess is not clear when the other
   side uses it, its partner, or a name that differs in the namespace alone and is
   not known here, for something else."
  [{:keys [told guess] :as found} own others partner?]
  (let [x (or told guess)
        same? #(or (= x %) (partner? x %))
        twin? #(and (= (name x) (name %)) (not (contains? own %)))]
    (cond
      told (when-not (some same? others) found)
      (and guess (some (some-fn same? twin?) others)) {:unclear [guess]}
      :else found)))

(def ^:private called
  "The name of the result in an answer of `own-result`, or nil."
  (some-fn :told :guess))

(defn- results
  "What `[caller provider]` say of the names of their results. Each side is judged
   by the same rule (`own-result`, then `judged`), whichever it is. A name in
   `param-map` is one its side has."
  [required provided param-map]
  (let [r (own-result required)
        p (own-result provided)
        besides (fn [contract found mapped]
                  (disj (into (names-of contract) (remove (set result-names)) mapped)
                        (called found)))
        caller (besides required r (keys param-map))
        provider (besides provided p (vals param-map))]
    [(judged r caller provider (fn [x other] (= other (get param-map x))))
     (judged p provider caller (fn [x other] (= x (get param-map other))))]))

(defn old-values
  "Name with a namespace -> the name by which `contract` may read its value before
   the call."
  [contract]
  (into {}
        (for [x (sort (filter old-name/old? (read-by contract)))
              variable (owners contract x)
              :when (namespace variable)]
          [variable x])))

(defn unclear
  "Why a name of `contract`, one of a `canonical-pair`, has no clear role, or
   nil."
  [contract]
  (::unclear contract))

(defn- unclear-old-value
  "The refusal of an old name `contract` reads that may be the value of several of
   its variables, or nil."
  [contract]
  (some (fn [x]
          (let [found (owners contract x)]
            (when (next found)
              {:reason :old-value-not-clear :variable x :names (vec found)})))
        (sort (filter old-name/old? (read-by contract)))))

(defn- with-result
  "`contract` with its result, as `found` says, called `:result`; or with what is
   not clear about its names."
  [contract {:keys [unclear] :as found}]
  (let [x (called found)
        refusal (or (unclear-old-value contract)
                    (when unclear {:reason :result-not-clear :names unclear}))]
    (cond
      refusal (assoc contract ::unclear refusal)
      (contains? #{nil :result} x) contract
      :else (update contract :post expr/substitute {x [:var :result]}))))

(defn- canonical-map
  "`param-map` between the canonical names: the caller's result `r` and the
   provider's `p` are both `:result`. An entry for the caller's result stays, so
   that one which sends it elsewhere is seen."
  [param-map r p]
  (let [target #(if (and p (= p %)) :result %)
        others (into {} (map (fn [[from to]] [from (target to)])) param-map)]
    (cond-> others
      (and r (not= :result r)) (dissoc r :result)
      (contains? param-map r) (assoc :result (target (get param-map r))))))

(defn canonical-pair
  "`[required provided param-map]` with the result of both sides called
   `:result`, whatever name each uses, so the two compare on one vocabulary. A
   side with a name whose role is not clear says so (`unclear`)."
  [required provided param-map]
  (let [required (assoc required ::mapped (keys param-map))
        provided (assoc provided ::mapped (vals param-map))
        [r p] (results required provided param-map)]
    [(with-result required r) (with-result provided p)
     (canonical-map param-map (called r) (called p))]))
