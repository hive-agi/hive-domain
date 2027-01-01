(ns hive-domain.liveness-test
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.emit.recife :as recife]
            [hive-domain.evidence :as evidence]
            [hive-domain.evidence-test :as fixture]
            [hive-domain.kernel-skip :as kernel-skip]
            [hive-domain.proof :as proof]
            [hive-domain.tools :as tools]
            [hive-domain.transition :as transition]
            [hive-domain.expr :as expr]
            [hive-domain.emit.recife.fairness :as fairness]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def m [:get [:var :state] :m])
(def n [:get [:var :state] :n])
(def law :tank/eventually-drained)
(def machine :tank/machine)
(def tank (assoc-in fixture/spec [:laws law :variant] m))
(def entry [:machines machine :liveness law])
(def move [:machines machine :transitions :tank/move])

(defn- ranks [spec]
  (->> (domain/compile-domain spec) proof/machine-obligations vals
       (filter #(= law (:liveness %)))))

(defn- countdown [amount kind]
  (let [toggle (assoc (get-in tank move) :id :tank/toggle :updates {:n [:- 3 n]})]
    (-> tank
        (update-in [:laws law] assoc :kind kind :when [:> m 0] :helpful #{:tank/move})
        (assoc-in [:machines machine :invariants] [])
        (assoc-in (conj move :fairness) :weak)
        (assoc-in (conj move :updates) {:m [:max 0 [:- m amount]]})
        (assoc-in [:machines machine :transitions :tank/toggle] toggle))))

(deftest fairness-matches-recife-processes
  (let [explicit (countdown 1 :leads-to)
        fair (fn [spec]
               (let [plan (get-in (domain/compile-domain spec) [:machines machine :recife :plan])
                     forms (recife/process-support-forms 'ranking.model plan)
                     strengths (into {} (for [[op _ _ move strength] forms
                                              :when (= `fairness/defmove-fairness op)]
                                          [move strength]))]
                 (for [[op process _ move] forms
                       :when (= `recife/deftransition-process op)]
                   (or (meta process) (strengths move)))))]
    (is (= [{:fair true}] (fair tank)))
    (is (= [:weak nil] (fair explicit)))
    (testing "WF(Next) cannot justify a proper subset or a per-input disjunction"
      (doseq [spec [(update-in explicit move dissoc :fairness)
                    (assoc-in explicit (conj move :input-domain) [{:by 1} {:by 1}])]]
        (is (= :no-fair-witness (:reason (first (ranks spec)))))))))

(defn- can-return? [successors start end]
  (loop [seen #{} wave #{start}]
    (cond (wave end) true
          (empty? wave) false
          :else (let [visited (into seen wave)]
                  (recur visited (into #{} (remove visited) (mapcat successors wave)))))))

(defn- fair-violation?
  "Exhaust every pending state, not just the initial one. A fair infinite
   suffix avoiding zero either stutters where the sole fair action is
   disabled, or contains a cycle with a nonstuttering fair edge."
  [{:keys [state-domain transitions]}]
  (let [pending (set (filter #(pos? (:m %)) state-domain))
        step #(transition/step (transitions %1) %2 {:by 1})
        successors (fn [s] (keep #(pending (step % s)) (keys transitions)))]
    (some (fn [s]
            (let [next-state (step :tank/move s)]
              (or (nil? next-state) (= s next-state)
                  (and (pending next-state) (can-return? successors next-state s)))))
          pending)))

(deftest exhaustive-weak-fairness-agrees-with-the-ranking-rule
  (doseq [amount [1 2] kind [:leads-to :always-eventually] offset [0 1 3]]
    (let [spec (assoc-in (countdown amount kind) [:laws law :variant] [:+ m offset])
          compiled (domain/compile-domain spec)
          model (get-in compiled [:machines machine])
          obs (vals (proof/machine-obligations compiled))]
      (is (= 7 (count obs)))
      (is (every? #(= :ready-to-lower (:status %)) obs))
      (is (every? true? (for [s (:state-domain model) ob obs]
                          (expr/evaluate (:expression ob) {:state s}))))
      (is (not (fair-violation? model)))
      (is (some :counterexample (ranks (assoc-in spec [:laws law :variant] offset))))
      (is (fair-violation? (assoc-in model [:transitions :tank/move :updates] {}))))))

(deftest ^:kernel ranking-is-certified-and-still-emitted
  (let [dir (.toFile (java.nio.file.Files/createTempDirectory
                      "tank-wf" (make-array java.nio.file.attribute.FileAttribute 0)))]
    (if-let [ports (tools/ansatz-ports dir)]
      (let [backend (proof/ansatz-backend ports)
            compiled (domain/compile-domain tank)
            art (proof/prove! compiled backend)
            bundle (evidence/bundle art {:module "tank" :model-checks
                                         {machine {:verdict :ok :distinct-states 4 :laws [law]}}})
            {:keys [status obligations model-checked]} (get-in bundle entry)]
        (is (= :proven status))
        (is (= :proven (get-in bundle [:laws law :status])))
        (is (seq obligations))
        (is (= 4 (:distinct-states model-checked)))
        (is (= 'rh/eventually (-> compiled :machines (get machine) :recife :plan
                                  :liveness first recife/property-form last first)))
        (is (evidence/valid? bundle))
        (is (not (evidence/valid? (assoc-in bundle (conj entry :bogus) true))))
        (is (empty? (evidence/audit bundle)))
        (is (:ok? (evidence/verify compiled backend bundle)))
        (doseq [id obligations]
          (is (seq (evidence/audit (update bundle :certificates dissoc id)))))
        (is (seq (evidence/audit (assoc-in bundle (conj entry :obligations)
                                           (vec (rest obligations)))))))
      (kernel-skip/skip! "ranking certificates"))))

(deftest ^:kernel ranking-manifest-round-trips-and-is-not-the-claimants-choice
  (let [dir (.toFile (java.nio.file.Files/createTempDirectory
                      "rank" (make-array java.nio.file.attribute.FileAttribute 0)))]
    (if-let [ports (tools/ansatz-ports dir)]
      (doseq [kind [:leads-to :always-eventually]]
        (let [compiled (domain/compile-domain (countdown 1 kind))
              backend (proof/ansatz-backend ports)
              art (proof/prove! compiled backend)
              bundle (evidence/bundle art {:module "rank"})
              file (evidence/write! (java.io.File. dir "rank.edn") bundle)
              stored (evidence/read file)
              forged (-> stored
                         (assoc-in [:ranking law machine] 1)
                         (update-in (conj entry :obligations) subvec 0 5)
                         (update-in [:laws law :obligations] subvec 0 5))]
          (is (= :proven (get-in stored (conj entry :status))))
          (is (:ok? (evidence/verify compiled backend stored)))
          (is (= :unsupported (:reason (evidence/verify compiled backend forged))))
          (is (= :unsupported (evidence/run-verdict compiled forged)))
          (is (= :failed (get-in (evidence/bundle art {:module "rank" :model-checks
                                                       {machine {:verdict :violated :laws [law]
                                                                 :violated [law]}}})
                                 (conj entry :status))))))
      (kernel-skip/skip! "ranking manifest"))))

(deftest bad-rank-disabled-and-stuttering-witnesses
  ;; Legal terminal dead ends still need a progress witness until Q holds.
  (doseq [[spec kind terminal]
          [[(assoc-in tank [:laws law :variant] 0) :ranking-progress [:= m 0]]
           [(assoc-in tank (conj move :guard) [:> m 1]) :ranking-enabled [:<= m 1]]
           [(assoc-in tank (conj move :updates) {}) :ranking-progress [:= m 3]]]]
    (let [compiled (domain/compile-domain (assoc-in spec [:machines machine :terminal] terminal))
          results (proof/discharge compiled {} (fn [_ ob] (= kind (:kind ob))))
          bad (first (vals results))]
      (is (= :refuted (:status bad)))
      (is (pos-int? (get-in bad [:counterexample :state :m]))))))

(deftest alternating-guards-do-not-give-a-continuously-enabled-action
  (let [step (assoc (get-in tank move) :fairness :weak :updates {:m [:- m 1]})
        spec (-> tank
                 (update-in [:laws law] assoc :kind :leads-to :when [:> m 0]
                            :helpful #{:tank/a :tank/b})
                 (assoc-in [:machines machine :invariants] [])
                 (assoc-in [:machines machine :transitions]
                           {:tank/a (assoc step :id :tank/a :guard [:and [:> m 0] [:= n 0]])
                            :tank/b (assoc step :id :tank/b :guard [:and [:> m 0] [:not= n 0]])
                            :tank/toggle (-> step (dissoc :fairness)
                                             (assoc :id :tank/toggle :updates {:n [:- 3 n]}))}))]
    ;; toggle forever at m=3: each fair action is disabled every other turn.
    (is (= :no-fair-witness (:reason (first (ranks spec)))))
    (is (some :counterexample (ranks (assoc-in spec [:laws law :helpful] #{:tank/a}))))))
