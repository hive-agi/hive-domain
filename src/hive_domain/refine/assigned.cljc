(ns hive-domain.refine.assigned
  "Definite assignment over a refinement tree: which variables a tree writes,
   and which reads of them can come before the write.

   A read is one the lowered code performs (a right side, a guard, an argument,
   what the effect of a called contract reads, the result), the variant of a
   loop, or what the `:result` of a contract called with `:into` reads. P, Q,
   midpoints and invariants are proof data and are not reads."
  (:require [clojure.set :as set]
            [hive-domain.examples.refine :as refine]
            [hive-domain.expr :as expr]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- statement-writes [[tag x _ _ target]]
  (case tag
    :assign (keys x)
    :call (when target [target])
    nil))

(defn writes
  "The variables the statements of `triple` write themselves: assignment
   targets and `:into` targets."
  [triple]
  (into #{} (mapcat (comp statement-writes :stmt)) (refine/statements-with-paths triple)))

(defn effect-writes
  "The variables the effects of the contracts `triple` calls write."
  [triple contracts]
  (into #{} (mapcat #(keys (:effect (get contracts %)))) (refine/called-ops triple)))

(defn- contract-reads
  "The state a call reads through its contract: its effect, and with `:into`
   its `:result`, without the contract's parameters."
  [{:keys [params effect result]} target]
  (remove (set params)
          (mapcat expr/variables-in (cond-> (vec (vals effect)) target (conj result)))))

(defn- missing
  "`[{:path :vars}]` for the variables `names` reads at `path` that are tracked
   and not in `written`, or []."
  [{:keys [tracked]} written path names]
  (let [vars (into (sorted-set) (comp (filter tracked) (remove written)) names)]
    (if (seq vars) [{:path path :vars vars}] [])))

(defn- read-by [expressions] (mapcat expr/variables-in expressions))

(declare visit)

(defn- visit-nothing [_ written _ _] {:written written :reads []})

(defn- visit-assign [env written [_ bindings] path]
  {:written (into written (keys bindings))
   :reads (missing env written path (read-by (vals bindings)))})

(defn- visit-seq [env written [_ s1 _ s2] path]
  (let [one (visit env written s1 (conj path 1))
        two (visit env (:written one) s2 (conj path 3))]
    {:written (:written two) :reads (into (:reads one) (:reads two))}))

(defn- visit-case
  "Written after a case is what every arm writes."
  [env written [_ & branches] path]
  (let [arms (map-indexed (fn [i [_ s]] (visit env written s (conj path (inc i)))) branches)]
    {:written (if (seq arms) (reduce set/intersection (map :written arms)) written)
     :reads (into (missing env written path (read-by (map first branches)))
                  (mapcat :reads) arms)}))

(defn- visit-loop
  "The body may run no time at all, so nothing it writes counts afterwards."
  [env written [_ {:keys [guard variant body]}] path]
  {:written written
   :reads (into (missing env written path (read-by [guard variant]))
                (:reads (visit env written body (conj path :body))))})

(defn- visit-call [{:keys [contracts] :as env} written [_ op args _ target] path]
  (let [contract (get contracts op)]
    {:written (cond-> (into written (keys (:effect contract))) target (conj target))
     :reads (missing env written path
                     (concat (read-by (vals args)) (contract-reads contract target)))}))

(defn- visit-wrapped [env written [_ _ s] path]
  (visit env written s (conj path 2)))

(def ^:private visitors
  {:hole visit-nothing :skip visit-nothing :assign visit-assign :seq visit-seq
   :case visit-case :loop visit-loop :call visit-call
   :weaken visit-wrapped :strengthen visit-wrapped})

(defn- visit
  "`{:written :reads}` of `stmt` from a state where `written` are written."
  [env written stmt path]
  ((get visitors (first stmt)) env written stmt path))

(defn early-reads
  "Every read of one of the variables `tracked` that can come before its write
   in `triple`, as `{:path :vars}` in the order of the tree; the path of the
   triple's result is `[:result]`. `contracts` is op -> contract."
  [{:keys [stmt result]} contracts tracked]
  (let [env {:contracts contracts :tracked (set tracked)}
        {:keys [written reads]} (visit env #{} stmt [])]
    (into reads (missing env written [:result] (expr/variables-in result)))))
