(ns hive-domain.compat.names
  "What a name of a contract stands for: a parameter, the state, a value the
   environment binds, or the result.

   A result may go by any name, and a contract does not say which. One side
   alone cannot tell it from a state variable the other side changes, so
   `canonical-pair` decides over both sides and the map between them."
  (:require [hive-domain.expr :as expr]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def result-names
  "The names reserved for a contract's result, the canonical one first."
  [:result :output :refine/ret])

(def ambient-namespaces
  "Name namespaces whose variables the ENVIRONMENT binds rather than a side's
   `:params`: `old` for values before a call and `refine` for variant
   snapshots (`hive-domain.examples.refine` reserves both). A contract reads
   them without declaring them, so they are bound and need no partner."
  #{"old" "refine"})

(defn ambient?
  "True when `x` is an ambient name, which no side has to declare."
  [x]
  (and (keyword? x) (contains? ambient-namespaces (namespace x))))

(defn- read-by [{:keys [pre post]}]
  (into (set (expr/variables-in pre)) (expr/variables-in post)))

(defn state-of
  "The names `contract` treats as state: those of its `:frame`, and every `n`
   whose value before the call, `:old/n`, it reads."
  [{:keys [frame] :as contract}]
  (into (set frame)
        (comp (filter #(and (keyword? %) (= "old" (namespace %)))) (map (comp keyword name)))
        (read-by contract)))

(defn names-of
  "Every name `contract` declares as a parameter, treats as state or reads."
  [contract]
  (-> (state-of contract) (into (keys (:params contract))) (into (read-by contract))))

(defn- own-result
  "The name `contract` by itself seems to speak of its result by, or nil.

   It is a name its post reads and that is no parameter, no state and, unless it
   is `:result`, not read by its precondition: a reserved name, else the only
   one that is not ambient. Two such names are ambiguous and answer nil."
  [{:keys [params pre post] :as contract}]
  (let [elsewhere (-> (state-of contract)
                      (into (keys params))
                      (into (remove #{:result}) (expr/variables-in pre)))
        free (into #{} (remove elsewhere) (expr/variables-in post))
        only (remove ambient? free)]
    (or (some free result-names)
        (when (= 1 (count only)) (first only)))))

(defn- results
  "`[caller's provider's]` name of the result, each nil when there is none. A
   name that seems one, but stands for something else on the other side, is not."
  [required provided param-map]
  (let [image #(get param-map % %)
        r (own-result required)
        p (own-result provided)]
    [(when-not (contains? (disj (names-of provided) p) (image r)) r)
     (when-not (contains? (into #{} (map image) (disj (names-of required) r)) p) p)]))

(defn- with-result
  "`contract` with its result, called `found`, called `:result`."
  [contract found]
  (if (contains? #{nil :result} found)
    contract
    (update contract :post expr/substitute {found [:var :result]})))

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
   `:result`, whatever name each uses, so the two compare on one vocabulary."
  [required provided param-map]
  (let [[r p] (results required provided param-map)]
    [(with-result required r) (with-result provided p) (canonical-map param-map r p)]))
