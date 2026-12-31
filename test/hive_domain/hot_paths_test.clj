(ns hive-domain.hot-paths-test
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.check-machine :as check-machine]
            [hive-domain.core :as domain]
            [hive-domain.deadlock :as deadlock]
            [hive-domain.evidence :as evidence]
            [hive-domain.mutate :as mutate]
            [hive-domain.prove :as prove]
            [hive-domain.stateful :as stateful]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- generated-spec [seed]
  (let [rng (java.util.Random. (+ 4187 (* 1297 seed)))
        size (+ 3 (.nextInt rng 5))
        cap (inc (.nextInt rng (- size 2)))
        start (.nextInt rng size)
        stride (+ 1 (.nextInt rng 2))
        n [:get [:var :state] :n]
        up [:+ n stride]
        transition (fn [id guard update]
                     {:id id :state :hot-paths/state :input :hot-paths/input
                      :input-domain [{}] :guard guard :updates {:n update}})]
    {:domain/id :hot-paths/v1 :domain/version "0.1.0"
     :types {:hot-paths/state [:map {:closed true} [:n [:int {:min 0 :max (dec size)}]]]
             :hot-paths/input [:map {:closed true}]}
     :machines
     {:hot-paths/machine
      {:state :hot-paths/state :initial {:n start}
       :terminal [:or [:>= n cap] [:> up (dec size)]]
       :transitions
       {:hot-paths/advance (transition :hot-paths/advance [:and [:<= up (dec size)] [:< n cap]] up)
        :hot-paths/wait (transition :hot-paths/wait [:>= n cap] n)}}}}))

(defn- scanning-dead-end [machine _indexes]
  (partial deadlock/dead-end? machine))

(defn- outcome [artifact]
  (let [machine (get-in artifact [:machines :hot-paths/machine])
        explore (ns-resolve 'hive-domain.mutate 'explore)
        mutants (mutate/guard-mutants machine)
        exploration (explore (stateful/machine machine))]
    {:exploration exploration
     :verdicts (mapv #(mutate/check-mutant machine (:machine %)) mutants)
     :bundle (evidence/bundle artifact
                             (assoc (prove/gather artifact {:mutants mutate/unjustified} {})
                                    :module "generated"))}))

(deftest generated-machines-match-the-scan-and-the-recomputed-report
  (doseq [seed (range 40)]
    (testing (str "seed " seed)
      (let [spec (generated-spec seed)
            old (domain/compile-unchecked (domain/validate! spec))
            fast (domain/compile-domain spec)]
        (is (= (:report old) (:report fast)))
        (is (= (with-redefs [deadlock/dead-end-predicate scanning-dead-end]
                 (outcome old))
               (outcome fast)))))))

(defn- generated-law-spec
  "A machine with an invariant and a step law, a field that is true, false or
   nil, three inputs of which the guard refuses one, a conjunct no law needs and,
   for an odd `seed`, a step that leaves the state domain."
  [seed]
  (let [rng (java.util.Random. (+ 911 (* 7919 seed)))
        size (+ 4 (.nextInt rng 4))
        cap (- size 1 (.nextInt rng 2))
        n [:get [:var :state] :n]
        by [:get [:var :input] :by]
        guard [:and [:< 0 by] [:<= [:+ n by] cap] [:>= n 0]]
        transition (fn [id guard inputs updates]
                     {:id id :state :hot-paths/state :input :hot-paths/input
                      :input-domain inputs :guard guard :updates updates})]
    {:domain/id :hot-paths/v2 :domain/version "0.1.0"
     :types {:hot-paths/state [:map {:closed true}
                               [:n [:int {:min 0 :max (dec size)}]]
                               [:flag [:maybe :boolean]]]
             :hot-paths/input [:map {:closed true}
                               [:by [:int {:min 0 :max 2}]]
                               [:flag [:maybe :boolean]]]}
     :laws {:hot-paths/capped {:kind :invariant :params {:state :hot-paths/state}
                               :assert [:<= n cap]}
            :hot-paths/moves {:kind :relation
                              :params {:state :hot-paths/state :input :hot-paths/input}
                              :assert [:< 0 by]
                              :checked-on {:transition :hot-paths/advance}}}
     :machines
     {:hot-paths/machine
      {:state :hot-paths/state :initial {:n 0 :flag nil}
       :state-domain (vec (for [n (range size) flag [nil false true]] {:n n :flag flag}))
       :invariants [:hot-paths/capped]
       :terminal [:>= n cap]
       :transitions
       (cond-> {:hot-paths/advance
                (transition :hot-paths/advance guard
                            [{:by 0 :flag true} {:by 1 :flag false} {:by 2 :flag nil}]
                            {:n [:+ n by] :flag [:get [:var :input] :flag]})}
         (odd? seed)
         (assoc :hot-paths/leave
                (transition :hot-paths/leave [:= n cap] [{:by 1 :flag true}] {:n size})))}}}))

(defn- explored-verdicts
  "What `machine` explores, bare and seeded, and the verdict on each mutant."
  [machine]
  (let [explore (ns-resolve 'hive-domain.mutate 'explore)]
    {:bare (explore (stateful/machine machine))
     :seeded (explore (stateful/machine machine nil {:boundary-seeds? true}))
     :exits (mutate/domain-exits machine)
     :verdicts (mapv #(mutate/check-mutant machine (:machine %)) (mutate/guard-mutants machine))}))

(deftest generated-machines-with-laws-match-the-scan
  (let [found (for [seed (range 40)
                    :let [machine (get-in (domain/compile-unchecked
                                           (domain/normalize (generated-law-spec seed)))
                                          [:machines :hot-paths/machine])
                          fast (explored-verdicts machine)]]
                (do (testing (str "seed " seed)
                      (is (= (with-redefs [deadlock/domain-indexes (constantly {})]
                               (explored-verdicts machine))
                             fast))
                      (is (= (odd? seed) (boolean (seq (:exits (:exits fast)))))))
                    fast))
        found (doall found)
        verdicts (mapcat :verdicts found)]
    (testing "the machines ask what the comparison is for"
      (is (some :refuted? verdicts) "no mutant is refuted")
      (is (some (complement :refuted?) verdicts) "no mutant survives")
      (is (some #(seq (:invariant-violations %)) verdicts))
      (is (some #(seq (:relation-violations %)) verdicts))
      (is (some #(seq (:left-domain %)) verdicts))
      (is (= #{nil false}
             (set (map :flag (vals (:states (:bare (first found)))))))
          "both falsy values are reached, and the refused input sets no flag"))))

(deftest checked-compilation-builds-the-bounded-report-once
  (let [calls (atom 0) report check-machine/report]
    (with-redefs [check-machine/report (fn [& args] (swap! calls inc) (apply report args))]
      (domain/compile-domain (generated-spec 0)))
    (is (= 1 @calls))))
