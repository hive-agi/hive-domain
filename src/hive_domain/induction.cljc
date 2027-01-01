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

(defn claims
  "Invariant id -> Claim, from the `results` of the obligations of one machine:
   maps with `:invariant`, `:status` and the `:assumes` record."
  [results]
  (update-vals (group-by :invariant results)
               (fn [found]
                 {:proven? (every? #(= :proven (:status %)) found)
                  :assumes (assumed (map :assumes found))})))

(defn- proven
  "The invariants all of whose `results` are proven, whatever those assume."
  [results]
  (into #{} (keep (fn [[id claim]] (when (:proven? claim) id)))
        (claims (vals results))))

(defn- step-count
  "How many steps the invariants in `ids` have among `results`."
  [results ids]
  (count (filter #(and (= :inductive-step (:kind %)) (contains? ids (:invariant %)))
                 (vals results))))

(defn- marked
  "`results`, those of the invariants in `ids` with `why` under
   `:retry-stopped`."
  [results ids why]
  (update-vals results #(cond-> % (contains? ids (:invariant %)) (assoc :retry-stopped why))))

(defn settle
  "`results` (obligation id -> result) of one machine, with the steps of the
   proven invariants proven again without the invariants that failed, until the
   proven ones assume each other alone (the Houdini algorithm).

   `(retry kept wanted)` answers the results of every step of the invariants in
   the set `wanted`, each assuming members of `kept` alone. An invariant whose
   retry is not proven keeps its earlier results, whose `:assumes` still names
   what it rests on, and is dropped from the next round. One that is
   `established` is never tried again, so no round can lose it. Each round has
   fewer invariants than the one before, so m invariants with s steps each take
   at most s * m * (m - 1) / 2 attempts beyond the first round.

   A round that would bring those attempts above `limit` is not started. The
   results of the invariants it was for then say why under `:retry-stopped`:
   `:reason` `:retry-limit`, the `:limit`, the attempts `:spent` and those the
   round `:needed`.

   This only looks for more proofs. Which invariants are proven is still what
   `established` answers for the results returned."
  [results retry limit]
  (loop [results results kept (proven results) spent 0]
    (let [done (established (claims (vals results)))
          wanted (reduce disj kept done)
          needed (step-count results wanted)]
      (cond
        (empty? wanted) results
        (< limit (+ spent needed)) (marked results wanted
                                           {:reason :retry-limit :limit limit
                                            :spent spent :needed needed})
        :else
        (let [retried (retry kept wanted)
              passed (proven retried)]
          (recur (into results (filter #(passed (:invariant (val %)))) retried)
                 (into passed done)
                 (+ spent needed)))))))

(m/=> assumed [:=> [:cat [:maybe [:sequential [:maybe [:sequential :keyword]]]]]
               [:maybe [:set :keyword]]])
(m/=> established [:=> [:cat [:map-of :keyword Claim]] [:set :keyword]])
(m/=> claims [:=> [:cat [:maybe [:sequential :map]]] [:map-of :keyword Claim]])
(m/=> settle [:=> [:cat [:map-of :keyword :map] ifn? nat-int?] [:map-of :keyword :map]])
(m/=> unproven-assumptions
  [:=> [:cat [:map-of :keyword Claim] :keyword] [:vector :keyword]])
