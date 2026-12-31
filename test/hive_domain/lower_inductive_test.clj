(ns hive-domain.lower-inductive-test
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.test.check.generators :as gen]
            [hive-domain.core :as domain]
            [hive-domain.lower.ansatz :as ansatz]
            [hive-domain.lower.inductive :as inductive]
            [hive-domain.proof :as proof]
            [hive-test.trifecta :refer [deftrifecta]]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private n-read [:get [:var :state] :n])
(def ^:private m-read [:get [:var :state] :m])
(def ^:private by-read [:get [:var :input] :by])

(def tank
  "Two integers that trade one unit per move. `:tank/conserved` is inductive.
   `:tank/low` holds at the initial state and is broken by the third move."
  {:domain/id :tank/v1
   :domain/version "1.0.0"
   :types {:tank/state {:schema [:map {:closed true}
                                 [:n [:int {:min 0 :max 3}]]
                                 [:m [:int {:min 0 :max 3}]]]}
           :tank/input {:schema [:map {:closed true}
                                 [:by [:int {:min 1 :max 1}]]]}}
   :operations {}
   :laws {:tank/conserved {:kind :invariant
                           :params {:state :tank/state}
                           :assert [:= [:+ n-read m-read] 3]
                           :targets #{:ansatz}}
          :tank/low {:kind :invariant
                     :params {:state :tank/state}
                     :assert [:<= n-read 2]
                     :targets #{:ansatz}}}
   :machines {:tank/machine
              {:state :tank/state
               :initial {:n 0 :m 3}
               :commands {}
               :invariants [:tank/conserved :tank/low]
               :liveness []
               :terminal [:= m-read 0]
               :transitions
               {:tank/move {:id :tank/move
                            :state :tank/state
                            :input :tank/input
                            :input-domain [{:by 1}]
                            :guard [:> m-read 0]
                            :updates {:n [:+ n-read by-read]
                                      :m [:- m-read by-read]}}}}}})

(def ^:private compiled (delay (domain/compile-domain tank)))

(def ^:private low-step
  (inductive/obligation-id :tank/machine :tank/low ["step" :tank/move 1]))
(def ^:private conserved-step
  (inductive/obligation-id :tank/machine :tank/conserved ["step" :tank/move 1]))
(def ^:private conserved-init
  (inductive/obligation-id :tank/machine :tank/conserved ["init"]))

(def ^:private step-hypotheses
  "What every step of the tank assumes, outermost first: the bounds of the
   state type on the current state, both invariants, the guard, and the bounds
   of the state type on the two fields the move computes."
  '[(>= Int state_n 0)
    (<= Int state_n 3)
    (>= Int state_m 0)
    (<= Int state_m 3)
    (= Int (+ state_n state_m) 3)
    (<= Int state_n 2)
    (> Int state_m 0)
    (>= Int (- state_m 1) 0)
    (<= Int (- state_m 1) 3)
    (>= Int (+ state_n 1) 0)
    (<= Int (+ state_n 1) 3)])

(defn- assuming
  [goal]
  (reduce (fn [consequent hypothesis] (list '=> hypothesis consequent))
          goal
          (reverse step-hypotheses)))

(defn- lowered
  [obligation-id]
  (select-keys (ansatz/lower (get (proof/machine-obligations @compiled)
                                  obligation-id))
               [:status :theorem :params :prop]))

(deftest a-machine-carries-one-initial-and-one-step-obligation-per-move
  (let [declared (proof/machine-obligations @compiled)]
    (is (= [conserved-init
            conserved-step
            (inductive/obligation-id :tank/machine :tank/low ["init"])
            low-step]
           (keys declared)))
    (is (every? #(= :ready-to-lower (:status %)) (vals declared)))
    (testing "a step names the machine, invariant, transition and input it is about"
      (is (= {:machine :tank/machine
              :invariant :tank/low
              :kind :inductive-step
              :transition :tank/move
              :input {:by 1}}
             (select-keys (get declared low-step)
                          [:machine :invariant :kind :transition :input]))))
    (testing "the law obligations are the laws alone"
      (is (= #{:tank/conserved :tank/low} (set (keys (proof/obligations @compiled))))))))

(deftest the-initial-obligation-is-the-invariant-at-the-initial-state
  (is (= {:status :lowered
          :theorem (ansatz/theorem-symbol conserved-init)
          :params []
          :prop '(= Int 3 3)}
         (lowered conserved-init)))
  (is (= '(<= Int 0 2) (:prop (lowered (inductive/obligation-id :tank/machine :tank/low ["init"]))))))

(deftest a-step-states-the-invariant-of-the-next-state-over-the-current-one
  (testing "each updated field is read through its update, the input through its value"
    (is (= {:status :lowered
            :theorem (ansatz/theorem-symbol conserved-step)
            :params '[state_n :- Int state_m :- Int]
            :prop (assuming '(= Int (+ (+ state_n 1) (- state_m 1)) 3))}
           (lowered conserved-step)))
    (is (= (assuming '(<= Int (+ state_n 1) 2)) (:prop (lowered low-step))))))

(defn- believing-all-but
  "A stub backend whose kernel accepts every theorem except `refused`."
  [refused]
  {:prove (fn [{:keys [law] :as lowered}]
            (if (contains? refused law)
              {:status :error :error "omega failed"}
              (assoc (select-keys lowered [:theorem :params :prop :tactics])
                     :status :proven)))
   :verify (fn [_] true)})

(deftest an-invariant-is-inductive-only-when-every-obligation-is-proven
  (let [result (proof/prove! @compiled (believing-all-but #{low-step}))
        report (get-in result [:report :assurance :inductive :tank/machine])]
    (testing "the other is proven again without assuming it"
      (is (= {:status :proven :obligations 2} (:tank/conserved report)))
      (is (= [:tank/conserved]
             (get-in result [:proofs conserved-step :certificate :assumes]))))
    (testing "the invariant that is not inductive names the transition that breaks it"
      (is (= {:status :open
              :obligations 2
              :failing [{:law low-step
                         :kind :inductive-step
                         :transition :tank/move
                         :input {:by 1}
                         :status :error
                         ;; the kernel gave no verdict (a stub rejection is
                         ;; an error): named as one, never as a refusal
                         :reason :kernel-error}]}
             (:tank/low report))))
    (testing "inductive obligations never enter the law buckets"
      (is (= [:tank/conserved :tank/low] (get-in result [:report :assurance :proven])))
      (is (empty? (get-in result [:report :assurance :proof-obligations]))))
    (testing "a proven obligation is indexed and re-verified like a law"
      (let [index (proof/certificate-index result)]
        (is (contains? index conserved-step))
        (is (not (contains? index low-step)))
        (is (= :valid
               (get (proof/reverify @compiled (believing-all-but #{}) index)
                    conserved-step)))))))

(deftest a-domain-without-transitions-reports-nothing-inductive
  (let [spec (update-in tank [:machines :tank/machine] dissoc :transitions)
        result (proof/prove! (domain/compile-domain spec) (believing-all-but #{}))]
    (is (empty? (proof/machine-obligations (domain/compile-domain spec))))
    (is (not (contains? (get-in result [:report :assurance]) :inductive)))))

(def ^:private types (:types (domain/normalize tank)))

(defn- obligations-of
  "The tank's obligations with `change` applied to its machine and laws."
  [change]
  (let [{:keys [machine laws]}
        (change {:machine (get-in tank [:machines :tank/machine])
                 :laws {:tank/conserved {:kind :invariant
                                         :expression [:= [:+ n-read m-read] 3]}
                        :tank/low {:kind :invariant
                                   :expression [:<= n-read 2]}}})]
    (inductive/obligations types :tank/machine machine laws)))

(deftrifecta obligations-are-keyed-by-their-own-id
  obligations-of
  {:gen (gen/return identity)
   :pred (fn [found] (and (= 4 (count found))
                          (every? (fn [[id obligation]] (= id (:law obligation)))
                                  found)))
   :num-tests 1})

(deftest what-cannot-be-stated-exactly-is-refused-with-a-reason
  (testing "an invariant that reads the state as a whole"
    (let [found (obligations-of
                 #(assoc-in % [:laws :tank/low :expression]
                            [:= [:var :state] [:literal {:n 0 :m 3}]]))]
      (is (= {:status :unsupported :reason :whole-state-read :part :invariant}
             (select-keys (get found low-step) [:status :reason :part])))
      (testing "and it is not assumed by the steps of the other invariants"
        (is (= :ready-to-lower (:status (get found conserved-step)))))))
  (testing "an update that reads the state as a whole"
    (let [found (obligations-of
                 #(assoc-in % [:machine :transitions :tank/move :updates :n]
                            [:get [:var :state] [:var :input]]))]
      (is (= {:status :unsupported :reason :whole-state-read :part [:update :n]}
             (select-keys (get found low-step) [:status :reason :part])))))
  (testing "an initial state that leaves a field the invariant reads unset"
    (let [found (obligations-of #(assoc-in % [:machine :initial] {:m 3}))]
      (is (= {:status :unsupported
              :reason :initial-leaves-paths-unbound
              :paths [[:state :n]]}
             (select-keys (get found (inductive/obligation-id :tank/machine :tank/low ["init"]))
                          [:status :reason :paths])))))
  (testing "a law that is not an invariant"
    (let [found (obligations-of #(assoc-in % [:laws :tank/low :kind] :liveness))]
      (is (= {:status :unsupported :reason :not-an-invariant :law-kind :liveness}
             (select-keys (get found (inductive/obligation-id :tank/machine :tank/low ["init"]))
                          [:status :reason :law-kind])))
      (is (not (contains? found low-step)))))
  (testing "a refused obligation reaches the report with its reason, unattempted"
    (let [attempted (atom [])
          result (proof/attempt {:prove (fn [lowered] (swap! attempted conj lowered)
                                          {:status :proven})
                                 :verify (fn [_] true)}
                                (get (obligations-of
                                      #(assoc-in % [:machine :initial] {:m 3}))
                                     (inductive/obligation-id :tank/machine :tank/low ["init"])))]
      (is (= :unsupported (:status result)))
      (is (= :initial-leaves-paths-unbound (get-in result [:refusal :reason])))
      (is (empty? @attempted)))))

(deftest successor-substitutes-simultaneously
  (testing "a swap reads both fields from the current state"
    (is (= [:< m-read n-read]
           (inductive/successor [:< n-read m-read] {:n m-read :m n-read} nil))))
  (testing "a field no update assigns is unchanged"
    (is (= [:< [:+ n-read 1] m-read]
           (inductive/successor [:< n-read m-read] {:n [:+ n-read 1]} nil)))))
