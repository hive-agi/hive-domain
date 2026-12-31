(ns hive-domain.evidence.listed
  "The one status of an invariant that machines list: the weakest its rows on
   those machines have.

   Such a law has a row under `:laws` and one under each machine. A proof by
   induction on a machine covers the states of that machine and no others, so
   the law row may say `:proven` without a certificate of its own, and the row
   of a machine where the law is open keeps the law row open."
  (:require [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn weakest
  "The weakest status in `statuses`, `:failed` below all; nil when none."
  [statuses]
  (some (set statuses) [:failed :unproven :tested :model-checked :proven]))

(defn rows
  "Machine id -> its row for `law-id`, for each machine of `machines` (machine
   id -> its entries) that lists the law as an invariant."
  [machines law-id]
  (into (sorted-map)
        (keep (fn [[machine-id {:keys [invariants]}]]
                (some->> (get invariants law-id) (vector machine-id))))
        machines))

(defn claiming-own-proofs
  "`bundle` with the law row of each invariant that a machine of `spec` lists
   claiming what its own certificate claims: `:proven` when it names one. The
   status of such a row rests on its machine rows, which are judged as such; a
   certificate it names still has to state the law."
  [spec bundle]
  (reduce (fn [found id]
            (cond-> found
              (get-in found [:laws id])
              (update-in [:laws id] #(assoc % :status (if (:certificate %) :proven :unproven)))))
          bundle
          (into #{} (mapcat :invariants) (vals (:machines spec)))))

(m/=> weakest [:=> [:cat [:maybe [:sequential :keyword]]] [:maybe :keyword]])
(m/=> rows [:=> [:cat [:maybe :map] :keyword] [:map-of :keyword :map]])
(m/=> claiming-own-proofs [:=> [:cat :map :map] :map])
