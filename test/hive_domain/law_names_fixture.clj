(ns hive-domain.law-names-fixture
  "The review's reproduction of the law-name collision: one tank machine with
   two invariants of the same short name, `:tank/low` (false: n reaches 3) and
   `:other/low` (true). State keys are namespaced so recife can run it.")

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def machine :tank/machine)

(defn spec
  "A tank whose invariants are `laws`, a vector of `[law-id bound]`, each
   asserting n <= bound."
  [laws]
  (let [n [:get [:var :state] :tank/n]
        m [:get [:var :state] :tank/m]
        by [:get [:var :input] :by]]
    {:domain/id :tank/v1
     :domain/version "0.1.0"
     :types {:tank/state [:map {:closed true}
                          [:tank/n [:int {:min 0 :max 3}]]
                          [:tank/m [:int {:min 0 :max 3}]]]
             :tank/input [:map {:closed true} [:by [:int {:min 1 :max 1}]]]}
     :operations {}
     :laws (into {} (map (fn [[id bound]]
                           [id {:kind :invariant
                                :params {:state :tank/state}
                                :assert [:<= n bound]
                                :targets #{:recife}}]))
                 laws)
     :machines {machine
                {:state :tank/state
                 :initial {:tank/n 0 :tank/m 3}
                 ;; The tank is drained: the intended end, not a deadlock.
                 :terminal [:= m 0]
                 :commands {}
                 :invariants (mapv first laws)
                 :liveness []
                 :transitions
                 {:tank/move {:id :tank/move
                              :state :tank/state
                              :input :tank/input
                              :input-domain [{:by 1}]
                              :guard [:> m 0]
                              :updates {:tank/n [:+ n by] :tank/m [:- m by]}}}}}}))

(def two-lows
  "`:tank/low` is false, `:other/low` is true; same short name."
  (spec [[:tank/low 2] [:other/low 3]]))
