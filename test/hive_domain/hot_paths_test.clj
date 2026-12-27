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

(deftest checked-compilation-builds-the-bounded-report-once
  (let [calls (atom 0) report check-machine/report]
    (with-redefs [check-machine/report (fn [& args] (swap! calls inc) (apply report args))]
      (domain/compile-domain (generated-spec 0)))
    (is (= 1 @calls))))
