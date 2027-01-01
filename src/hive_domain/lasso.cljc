(ns hive-domain.lasso
  "Which temporal laws one endless run breaks. A run is a lasso: its `:states`
   in order, and `:loop-to`, the index of the state the last one goes back to.

   TLC finds the run, and recife does not pass on which law it refutes. Every
   law named here is false on that run."
  (:require [hive-domain.expr :as expr]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- ahead
  "The states the run visits at `index` or later."
  [states loop-to index]
  (subvec states (min index loop-to)))

(defn- broken?
  [{:keys [kind expression antecedent]} states loop-to]
  (let [never? (fn [visited] (not-any? #(expr/holds? expression {:state %}) visited))]
    (case kind
      (nil :liveness) (never? states)
      :always-eventually (never? (subvec states loop-to))
      :leads-to (boolean (some (fn [index]
                                 (and (expr/holds? antecedent {:state (nth states index)})
                                      (never? (ahead states loop-to index))))
                               (range (count states))))
      false)))

(defn broken-laws
  "The ids of the `laws` (maps with `:id`, `:kind`, `:expression` and, for a
   response law, `:antecedent`) that the run breaks, in order. Empty when the
   run has no loop."
  [laws {:keys [states loop-to]}]
  (let [states (vec states)]
    (if (and (int? loop-to) (< -1 loop-to (count states)))
      (into [] (comp (filter #(broken? % states loop-to)) (map :id)) laws)
      [])))

(defn refuted-laws
  "`broken-laws` for a recife `counterexample`, whose states hold the machine
   state under `:hive-domain/state`."
  [laws counterexample]
  (broken-laws laws (update counterexample :states (partial mapv :hive-domain/state))))

(m/=> broken-laws [:=> [:cat [:maybe [:sequential :map]] [:maybe :map]] [:vector :keyword]])
(m/=> refuted-laws [:=> [:cat [:maybe [:sequential :map]] [:maybe :map]] [:vector :keyword]])
