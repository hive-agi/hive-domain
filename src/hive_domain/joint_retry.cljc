(ns hive-domain.joint-retry
  "Prove the invariants of a machine again without the ones that failed.

   `hive-domain.induction/settle` says which invariants are tried again and when
   to stop. Here are the obligations it needs, stated again from a compiled
   artifact, and the proving of them through a function of the caller."
  (:require [hive-domain.induction :as induction]
            [hive-domain.lower.inductive :as inductive]
            [hive-domain.premise :as premise]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def default-limit
  "How many obligations of one machine are attempted beyond the first round."
  1000)

(defn restating
  "`hive-domain.lower.inductive/restating` over the machines and laws of the
   compiled `artifact`."
  [{:keys [domain] :as artifact}]
  (inductive/restating (:types domain) (:machines domain)
                       #(premise/marked-in artifact %)))

(defn- retrying
  "`(fn [kept wanted])` answering the results `prove` gives for the steps of the
   invariants `wanted` of `machine-id`, each stated under `kept` alone."
  [restate prove machine-id]
  (fn [kept wanted]
    (into {}
          (comp (filter (fn [[_ {:keys [invariant kind]}]]
                          (and (= :inductive-step kind) (contains? wanted invariant))))
                (map (fn [[id obligation]] [id (prove obligation)])))
          (restate machine-id kept))))

(defn settled
  "`results` (obligation id -> result) of the compiled `artifact` with the steps
   that assume an unproven invariant proven again without it, machine by
   machine, each machine in at most `limit` attempts. `prove` answers the result
   of one obligation. A result that is about no invariant is left as it is."
  [artifact prove limit results]
  (let [restate (restating artifact)]
    (into results
          (mapcat (fn [[machine-id found]]
                    (induction/settle (into {} found)
                                      (retrying restate prove machine-id)
                                      limit)))
          (group-by (comp :machine val) (filter (comp :invariant val) results)))))

(m/=> restating [:=> [:cat :map] ifn?])
(m/=> settled [:=> [:cat :map ifn? [:map-of :keyword :map]] [:map-of :keyword :map]])
