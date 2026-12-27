(ns hive-domain.induction
  "Which invariants a set of proven obligations really establishes.

   The step of an invariant is proven from hypotheses that include sibling
   invariants. That is sound only as one simultaneous induction: there is a set
   S of invariants, each proven at the initial state and at every step, whose
   steps assume members of S alone. An invariant whose own obligations are all
   proven but which assumes an invariant outside S may be false."
  (:require [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def Claim
  "One invariant: whether its initial obligation and every step are proven, and
   the invariants those proofs assumed. `:assumes` is nil when a proof does not
   say what it assumed, and such a claim is never established."
  [:map
   [:proven? :boolean]
   [:assumes [:maybe [:set :keyword]]]])

(defn assumed
  "The union of `records`, one vector of assumed invariant ids per obligation,
   or nil when there is none or one of them is missing."
  [records]
  (when (and (seq records) (every? some? records))
    (into #{} cat records)))

(defn established
  "The largest set S of the invariants in `claims` (id -> Claim) in which every
   member is proven and assumes members of S alone."
  [claims]
  (loop [kept (into #{}
                    (keep (fn [[id {:keys [proven? assumes]}]]
                            (when (and proven? (some? assumes)) id)))
                    claims)]
    (let [closed (into #{} (filter #(every? kept (:assumes (get claims %)))) kept)]
      (if (= closed kept) kept (recur closed)))))

(defn unproven-assumptions
  "The invariants `id` rests on, through any chain of assumptions, whose own
   obligations are not all proven or do not say what they assume, sorted: the
   cause when a proven `id` is not `established`, and never a sibling that is
   itself open only because of them."
  [claims id]
  (loop [seen #{id} frontier [id]]
    (if (seq frontier)
      (let [fresh (into #{} (comp (mapcat #(:assumes (get claims %))) (remove seen))
                        frontier)]
        (recur (into seen fresh) fresh))
      (vec (sort (remove #(let [{:keys [proven? assumes]} (get claims %)]
                            (or (= id %) (and proven? (some? assumes))))
                         seen))))))

(m/=> assumed [:=> [:cat [:maybe [:sequential [:maybe [:sequential :keyword]]]]]
               [:maybe [:set :keyword]]])
(m/=> established [:=> [:cat [:map-of :keyword Claim]] [:set :keyword]])
(m/=> unproven-assumptions
  [:=> [:cat [:map-of :keyword Claim] :keyword] [:vector :keyword]])
