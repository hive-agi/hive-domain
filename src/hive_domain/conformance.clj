(ns hive-domain.conformance
  "Intake of a conformance result: the verdict of replaying a machine's
   transitions against its generated record, taken as PLAIN DATA.

   A result is `{:status :tested|:failed :seeds [int ...] :traces n :steps n
   :bounds {...} :uncovered [...] :failure {...}}`; whatever produces it
   (hive-test.conformance, an exploration, recife traces) is not a dependency.
   The intake is defensive by construction: a result is `:tested` ONLY when its
   status is `:tested` AND it replayed traces AND steps. Zero traces is the
   failure `:no-traces`, zero steps `:no-steps`; anything else is `:failed` with
   its reason, never `:tested`. Traces from exploration carry no seed and are
   still evidence, so `:seeds` may be empty. Extra keys (`:bounds`,
   `:uncovered`) are copied when present, and every map here is open, so the
   producer can grow its result without breaking the intake."
  (:require [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def reasons
  "The failure reasons a conformance entry can carry."
  #{:mismatch :error :no-traces :no-steps :bad-trace :nondeterministic-trace})

(def Failure
  "The replayable defect of a failed run. `:trace` and `:seed` reproduce it."
  [:map
   [:reason :keyword]
   [:step {:optional true} :int]
   [:command {:optional true} :qualified-keyword]
   [:input {:optional true} :any]
   [:expected {:optional true} :any]
   [:actual {:optional true} :any]
   [:error {:optional true} :map]
   [:trace {:optional true} :map]
   [:seed {:optional true} :int]])

(def Entry
  "What a bundle records for one machine."
  [:map
   [:status [:enum :tested :failed]]
   [:seeds [:vector :int]]
   [:traces nat-int?]
   [:steps nat-int?]
   [:bounds {:optional true} :any]
   [:uncovered {:optional true} :any]
   [:failure {:optional true} Failure]])

(def ^:private copied-keys [:bounds :uncovered])

(def ^:private failure-keys
  [:reason :step :command :input :expected :actual :error :trace :seed])

(defn- counted
  [result]
  (merge {:seeds (into [] (filter int?) (:seeds result))
          :traces (if (nat-int? (:traces result)) (:traces result) 0)
          :steps (if (nat-int? (:steps result)) (:steps result) 0)}
         (select-keys result copied-keys)))

(defn- tested?
  [result {:keys [traces steps]}]
  (and (= :tested (:status result)) (pos-int? traces) (pos-int? steps)))

(defn- failure-reason
  "Why a result that is not `:tested` failed: the reason it names, else the one
   its counts show, else `:error`."
  [result {:keys [traces steps]}]
  (let [named (get-in result [:failure :reason])]
    (cond
      (and (= :failed (:status result)) (contains? reasons named)) named
      (not (pos-int? traces)) :no-traces
      (not (pos-int? steps)) :no-steps
      :else :error)))

(defn- failure-of
  [reason result]
  (merge (select-keys (:failure result) failure-keys) {:reason reason}))

(defn entry
  "The bundle entry of conformance `result`. `:tested` only for status `:tested`
   with positive `:traces` and `:steps` (`:seeds` may be empty); otherwise
   `:failed` with the reason of `failure-reason` and the replayable `:failure`
   the result carried."
  [result]
  (let [counts (counted result)]
    (if (tested? result counts)
      (assoc counts :status :tested)
      (assoc counts :status :failed
             :failure (failure-of (failure-reason result counts) result)))))

(defn entries
  "`entry` applied to each machine id -> result of `results`, in id order."
  [results]
  (into (sorted-map) (map (fn [[id result]] [id (entry result)])) results))

(m/=> entry [:=> [:cat :map] Entry])
(m/=> entries [:=> [:cat [:map-of :qualified-keyword :map]] [:map-of :qualified-keyword Entry]])
