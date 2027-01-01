(ns hive-domain.liveness-graph-test
  (:require [clojure.set :as set]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.liveness-ownership-test :refer [with-kernel]]
            [hive-domain.proof :as proof]
            [hive-domain.liveness-test :refer [tank machine law entry m n]]
            [hive-domain.evidence :as evidence]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- reachable [edges starts]
  (let [successors (group-by first edges)]
    (loop [seen starts todo starts]
      (if (seq todo)
        (let [next (into #{} (comp (mapcat successors) (map peek) (remove seen)) todo)]
          (recur (into seen next) next))
        seen))))

(defn- fair-trap?
  "Search reachable recurrent components that avoid Q, starting at the
   graph's initial P state. A nonstuttering fair edge on a closed walk
   suffices for WF and SF. With no fair edge, a WF walk needs a disabled
   vertex; an SF walk must stay entirely disabled. Disabled states also
   admit infinite stuttering."
  [{:keys [mode initial edges]}]
  (let [pending? #(pos? (first %))
        nonstutter (remove (fn [[a _ b]] (= a b)) edges)
        fair? (fn [[_ action _]] (or (= mode :default) (= :witness action)))
        enabled (set (map first (filter fair? nonstutter)))
        safe (into [] (filter (fn [[a _ b]] (and (pending? a) (pending? b)))) nonstutter)
        pending (reachable safe #{initial})
        recurrent? (fn [[a _ b]] (contains? (reachable safe #{b}) a))]
    (boolean
     (or (seq (set/difference pending enabled))
         (some #(and (pending (first %)) (fair? %) (recurrent? %)) safe)))))

(defn- generated-graphs
  "Deterministically generate edge subsets and permutations over a 2x2 pending
   box. Include descending chains, diamonds/shortcuts, horizontal SCCs, and
   reachable disabled sinks; each is translated from its raw graph, not from
   obligations or from the transition evaluator."
  []
  (let [rng (java.util.Random. 1221)
        pending [[1 0] [1 1] [2 0] [2 1]]]
    (for [mode [:default :weak :strong]
          topology [:chain :branches :ring :sink]
          :let [flip (.nextInt rng 2)
                pick #(.nextBoolean rng)
                base (for [[level lane :as node] pending
                           :when (not (and (= topology :sink) (= node [2 flip])))]
                       [node (if (= mode :default) :next :witness) [(dec level) lane]])
                extra (case topology
                        :chain []
                        :branches (for [[level lane :as node] pending
                                        :when (or (= node [2 flip]) (pick))]
                                    [node :other [0 (- 1 lane)]])
                        :ring (for [lane [0 1]] [[2 lane] :other [2 (- 1 lane)]])
                        :sink [])]]
      {:mode mode :topology topology :initial [2 flip] :edges (vec (concat base extra))})))

(defn- at [[level lane]] [:and [:= m level] [:= n lane]])

(defn- as-spec [{:keys [mode topology initial edges]}]
  (let [template (get-in tank [:machines machine :transitions :tank/move])
        groups (group-by second edges)
        moves (into {}
                    (map-indexed
                     (fn [i [a _ [level lane]]]
                       (let [id (keyword "tank" (str "edge-" i))]
                         [id (assoc template :id id :guard (at a) :updates {:m level :n lane})])))
                    (if (= mode :default) (remove #(= :next (second %)) edges)
                        (remove #(= :witness (second %)) edges)))
        witness (get groups (if (= mode :default) :next :witness))
        moves (cond-> moves
                (seq witness) (assoc :tank/witness
                                     (cond-> (assoc template :id :tank/witness
                                                   :guard (if (= :sink topology)
                                                            [:and [:> m 0] [:not (at initial)]]
                                                            [:> m 0])
                                                   :updates {:m [:- m 1]})
                                       (not= :default mode) (assoc :fairness mode))))]
    (-> tank
        (assoc :types {:tank/state [:map {:closed true}
                                    [:m [:int {:min 0 :max 2}]] [:n [:int {:min 0 :max 1}]]]
                       :tank/input [:map {:closed true} [:by [:= 1]]]})
        (update :laws select-keys [law])
        (update-in [:laws law] assoc :kind :leads-to :when [:> m 0])
        (assoc-in [:machines machine :invariants] [])
        (assoc-in [:machines machine :terminal]
                  (if (= :sink topology) [:or [:= m 0] (at initial)] [:= m 0]))
        (assoc-in [:machines machine :initial] (zipmap [:m :n] initial))
        (assoc-in [:machines machine :transitions] moves))))

(deftest ^:kernel varied-explicit-graphs-agree-with-live-ranking-on-this-family
  (with-kernel
    (fn [backend _]
      (doseq [{:keys [mode topology initial edges] :as graph} (generated-graphs)]
        (testing (pr-str [mode topology initial edges])
          (let [artifact (domain/compile-domain (as-spec graph))
                proven (proof/prove! artifact backend)
                b (evidence/bundle proven {:module "graphs"})
                proven? (= :proven (get-in b (conj entry :status)))
                counterexample? (fair-trap? graph)]
            (is (= (or (= topology :sink) (and (= mode :default) (= topology :ring))) counterexample?))
            (is (= (not counterexample?) proven?)
                (pr-str (map #(select-keys % [:kind :status :error :counterexample])
                             (remove #(= :proven (:status %)) (vals (:proofs proven))))))
            (let [checked (evidence/verify artifact backend b)]
              (is (= (if proven? :verified :nothing-established) (:reason checked))))))))))
