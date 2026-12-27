(ns hive-domain.emit.go-fixtures
  "Machines the Go core emitter is tested on.

   HORIZON is the worked example: the watermark decision of a job that
   follows a journal, in the variant where holes older than a time limit are
   dead, the watermark may pass them, and they go to the reconcile list. The
   set-valued parts of the Quint model (settledPosition, densePrefix,
   deadHoles) stay with the adapter; the decision reads their answers:

   - `settled`: the highest visible id older than the settle window;
   - `fence`: the dense prefix of the visible ids together with the dead
     holes (ids passable because they are visible or dead);
   - `last-read`, `exhausted`: how far the pass read and whether it read all;
   - `budget-spent`: the pass stopped at its page budget.

   The pass is saved only when it is exhausted or out of budget, and never
   with `last-read` behind the watermark: two named refusals. The saved
   watermark is `max(watermark, capped)`, `capped` = `min(settled, fence)`,
   cut to `last-read` when the pass stopped early. Every dead hole at or below
   the saved watermark goes to the reconcile list, so the watermark is also
   the reconcile boundary: the set itself is the adapter's (Quint `saveWatermark`).

   Types are WIDE (0 .. int64 max: the run-time contract), domains SMALL
   (0..3: the check scope). No integer literal and no arithmetic, so the
   emitter can claim `exhaustive up to order`.

   COUNTER is the wrong twin of the order clause: an enum, an integer literal
   and `+`, with an invariant and three named refusals."
  (:require [hive-domain.case-export :as cases]
            [hive-domain.core :as domain]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def int64-max Long/MAX_VALUE)

(defn- state [k] [:get [:var :state] k])
(defn- input [k] [:get [:var :input] k])

(def horizon-guard
  (cases/named-guard
   [[:horizon/pass-still-reading [:or (input :exhausted) (input :budget-spent)]]
    [:horizon/last-read-behind-watermark [:<= (state :watermark) (input :last-read)]]]))

(def horizon-target
  "The saved watermark: `nextLegacyWatermark` over the horizon's settled
   position, `min(settled, fence)`."
  (let [capped [:min (input :settled) (input :fence)]]
    [:max (state :watermark)
     [:if (input :exhausted) capped [:min capped (input :last-read)]]]))

(def horizon-refusals
  {:horizon/save [:horizon/pass-still-reading :horizon/last-read-behind-watermark]})

(def ^:private scope (range 4))

(def ^:private wide [:int {:min 0 :max int64-max}])

(defn horizon-spec
  "The horizon decision as a one-transition DomainSpec machine; `target`
   replaces the update, so a test can state a mutant of the model."
  ([] (horizon-spec horizon-target))
  ([target]
   {:domain/id :horizon/v1
    :domain/version "0.1.0"
    :laws {}
    :types {:horizon/state [:map {:closed true} [:watermark wide]]
            :horizon/pass [:map {:closed true}
                           [:settled wide] [:fence wide] [:last-read wide]
                           [:exhausted :boolean] [:budget-spent :boolean]]}
    :machines
    {:horizon/follower
     {:state :horizon/state
      :initial {:watermark 0}
      :state-domain (mapv #(hash-map :watermark %) scope)
      :transitions
      {:horizon/save
       {:id :horizon/save :state :horizon/state :input :horizon/pass
        :input-domain (vec (for [s scope f scope l scope e [false true] b [false true]]
                             {:settled s :fence f :last-read l :exhausted e :budget-spent b}))
        :guard (:guard horizon-guard)
        :updates {:watermark target}}}}}}))

(defn horizon []
  ;; the watermark stops at 3 and that dead end is not declared: check refuses
  ;; it, and the emitter is studied on the lowering, which keeps the golden
  ;; bytes unchanged (a declared :terminal would change the model hash)
  (domain/compile-unchecked (domain/normalize (horizon-spec))))

(def counter-refusals
  {:counter/bump [:counter/closed :counter/at-limit :counter/positive-step]})

(defn counter-spec []
  {:domain/id :counter/v1
   :domain/version "1.2.3"
   :types {:counter/status [:enum :open :closed]
           :counter/state [:map {:closed true}
                           [:status :counter/status]
                           [:count [:int {:min 0 :max 2}]]]
           :counter/bump-input [:map {:closed true} [:step [:int {:min 0 :max 1}]]]}
   :laws {:counter/never-over-two
          {:kind :invariant :params {:state :counter/state}
           :assert [:<= (state :count) 2]}}
   :machines
   {:counter/m
    {:state :counter/state
     :initial {:status :open :count 0}
     :state-domain (vec (for [s [:open :closed] n (range 3)] {:status s :count n}))
     :invariants [:counter/never-over-two]
     :transitions
     {:counter/close {:id :counter/close :state :counter/state :input :counter/bump-input
                      :input-domain [{:step 0}]
                      :guard [:= (state :status) :open]
                      :updates {:status [:literal :closed]}}
      :counter/bump {:id :counter/bump :state :counter/state :input :counter/bump-input
                     :input-domain [{:step 0} {:step 1}]
                     :guard [:and [:= (state :status) :open] [:< (state :count) 2]
                             [:< 0 (input :step)]]
                     :updates {:count [:+ (state :count) (input :step)]}}}}}})

(defn counter []
  ;; the wrong twin's closed states are undeclared dead ends, so check refuses
  ;; it; the emitter is studied on the lowering
  (domain/compile-unchecked (domain/normalize (counter-spec))))
