(ns hive-domain.emit.go.claims
  "Which claims the generated header makes, decided as DATA before any text.

   The header of a generated package is a proof carrier, so a claim is never
   printed by default: `decide` answers the claims that hold for one export,
   and `hive-domain.emit.go/header-lines` only prints them. Every claim rests
   on an EXHAUSTIVE export: a prefix of the cases establishes nothing about the
   check scope and no order claim, so `decide` refuses a non-exhaustive export
   (:go/export-not-exhaustive) before it looks at a single case."
  (:require [hive-domain.case-export :as case-export]
            [hive-domain.emit.go.order :as order]
            [hive-domain.emit.go.types :refer [refuse!]]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn require-exhaustive!
  "`export` when its header says `:exhaustive? true`, else the refusal
   :go/export-not-exhaustive naming the machine and the case count."
  [{:keys [header] :as export}]
  (when-not (true? (:exhaustive? header))
    (refuse! :go/export-not-exhaustive
             {:machine (:machine header) :cases (:count header)
              :exhaustive? (:exhaustive? header)}))
  export)

(def established
  "The claims every rendered package makes, in header order. They hold for
   any machine the plan accepts once the export is exhaustive."
  [:replays-every-case-of-the-check-scope
   :same-expression-for-every-value-of-the-type
   :no-int64-overflow-over-the-type
   :type-is-the-contract])

(defn- read-transition
  "What the emitter reads of one transition declaration."
  [declaration]
  (select-keys declaration [:state :input :guard :updates :input-domain :state-domain]))

(defn model-essence
  "Everything the emitter read to write the package: the record models (the
   neutral TYPES, bounds included), the initial state, the state domain,
   every transition and the refusal table. Two machines that differ in any of
   it give different Go text, so they must give different hashes."
  [compiled machine-id go-plan refusals]
  (let [machine (get-in compiled [:machines machine-id])
        initial (or (:initial machine) (get-in machine [:hive-test.stateful :initial]))]
    {:machine machine-id
     :records (mapv #(select-keys % [:type-id :fields]) (:records go-plan))
     :initial initial
     :state-domain (:state-domain machine)
     :transitions (into (sorted-map) (map (fn [[id d]] [id (read-transition d)]))
                        (:transitions machine))
     :refusals (into (sorted-map) refusals)
     :invariants (mapv :id (:invariants go-plan))}))

(defn model-hash
  "Canonical SHA-256 of `model-essence`: the identity of what the emitter
   read, unlike the case-table hash of `case-export/spec-hash`, which leaves
   out the types and the initial state."
  [compiled machine-id go-plan refusals]
  (case-export/sha256 (case-export/canonical-form
                       (model-essence compiled machine-id go-plan refusals))))

(defn- transition-claim
  "The claims of one transition plan `t` over its cases."
  [machine t cases]
  {:id (:id t)
   :cases cases
   :order (order/order-clause (get-in machine [:transitions (:id t)]) t cases)})

(defn decide
  "The claims for machine `machine-id` of `compiled`, its plan, its export
   and the `refusals` table it was exported with: `{:machine :header
   :model-hash :established [...] :transitions [{:id :cases :order}]}`.
   Refuses a non-exhaustive export first."
  [compiled machine-id {:keys [go-plan export refusals]}]
  (require-exhaustive! export)
  (let [machine (get-in compiled [:machines machine-id])
        by-transition (group-by :transition (:cases export))]
    {:machine machine-id
     :header (:header export)
     :model-hash (model-hash compiled machine-id go-plan refusals)
     :established established
     :transitions (mapv #(transition-claim machine % (get by-transition (:id %)))
                        (:transitions go-plan))}))
