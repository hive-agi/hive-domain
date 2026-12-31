(ns hive-domain.examples-refine-test
  "The refinement layer on the proving ground: side conditions per rule, the
   integer division tree, one refuted tree per rule, rule soundness over a
   bounded integer domain, and a kill check with wrong rule sets as data."
  (:require [clojure.set]
            [clojure.test :refer [deftest is testing]]
            [clojure.test.check.generators :as gen]
            [hive-domain.expr :as expr]
            [hive-domain.examples.refine :as rf]
            #?(:clj [hive-domain.proof :as proof])
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(deftest subst-is-simultaneous
  (is (= [:and [:= [:var :y] [:var :x]] [:literal [:var :x]]]
         (rf/subst [:and [:= [:var :x] [:var :y]] [:literal [:var :x]]]
                   {:x [:var :y] :y [:var :x]})))
  (is (m/validate rf/Stmt [:case [true [:skip]] [false [:hole :h]]]))
  (is (not (m/validate rf/Stmt [:case]))))

(def small (range -2 4))

(defn- refuted
  "Side conditions of `triple` that fail on `small`, each with the state."
  ([triple] (refuted triple {}))
  ([triple opts]
   (keep (fn [{:keys [id expression]}]
           (when-let [state (rf/counterexample expression small)]
             {:id id :state state}))
         (rf/side-conditions triple opts))))

(def x>=0 [:>= [:var :x] 0])
(def x>=1 [:>= [:var :x] 1])

(deftest skip-states-pre-implies-post
  (is (= [{:id :refine/s.skip :rule :skip :path []
           :expression [:implies x>=1 x>=0]}]
         (rf/side-conditions {:pre x>=1 :post x>=0 :frame #{} :stmt [:skip]})))
  (testing "refuted: skip cannot establish x >= 1 from x >= 0"
    (is (= [{:id :refine/s.skip :state {:x 0}}]
           (refuted {:pre x>=0 :post x>=1 :frame #{} :stmt [:skip]})))))

(deftest assign-substitutes-into-the-postcondition
  (let [t {:pre x>=0 :post x>=1 :frame #{:x} :stmt [:assign {:x [:+ [:var :x] 1]}]}]
    (is (= [[:implies x>=0 [:>= [:+ [:var :x] 1] 1]]]
           (map :expression (rf/side-conditions t))))
    (is (empty? (refuted t)))
    (testing "refuted: x := x - 1"
      (is (= [{:id :refine/s.assign :state {:x 0}}]
             (refuted (assoc t :stmt [:assign {:x [:- [:var :x] 1]}])))))
    (testing "an assignment outside the frame is refused"
      (is (= {:reason :outside-frame :vars #{:x}}
             (:refusal (second (rf/side-conditions (assoc t :frame #{})))))))))

(deftest seq-splits-at-the-intermediate-condition
  (let [t {:pre x>=0 :post [:>= [:var :x] 2] :frame #{:x}
           :stmt [:seq [:assign {:x [:+ [:var :x] 1]}] x>=1
                  [:assign {:x [:+ [:var :x] 1]}]]}]
    (is (= [:refine/s.1.assign :refine/s.3.assign]
           (map :id (rf/side-conditions t))))
    (is (empty? (refuted t)))
    (testing "refuted: an intermediate condition the first step cannot reach"
      (is (= [{:id :refine/s.1.assign :state {:x 0}}]
             (refuted (assoc-in t [:stmt 2] [:>= [:var :x] 2])))))))

(def abs-post [:and [:>= [:var :y] 0] [:or [:= [:var :y] [:var :x]]
                                         [:= [:var :y] [:- 0 [:var :x]]]]])

(deftest case-needs-coverage-and-each-branch
  (let [t {:pre true :post abs-post :frame #{:y}
           :stmt [:case [x>=0 [:assign {:y [:var :x]}]]
                  [[:<= [:var :x] 0] [:assign {:y [:- 0 [:var :x]]}]]]}]
    (is (= [:refine/s.coverage :refine/s.1.assign :refine/s.2.assign]
           (map :id (rf/side-conditions t))))
    (is (empty? (refuted t)))
    (testing "a missing guard fails the coverage condition"
      (is (= [{:id :refine/s.coverage :state {:x -2}}]
             (refuted (update t :stmt pop)))))
    (testing "refuted: a branch that breaks the postcondition"
      (is (= [{:id :refine/s.2.assign :state {:x -2}}]
             (refuted (assoc-in t [:stmt 2 1] [:assign {:y [:var :x]}])))))))

(defn- var* [x] [:var x])

(def div-pre [:and [:>= (var* :a) 0] [:> (var* :b) 0]])
(def div-post [:and [:= (var* :a) [:+ [:* (var* :q) (var* :b)] (var* :r)]]
               [:>= (var* :r) 0] [:< (var* :r) (var* :b)]])
(def div-inv-plan
  "The invariant the plan states; the variant condition also needs b > 0."
  [:and [:= (var* :a) [:+ [:* (var* :q) (var* :b)] (var* :r)]] [:>= (var* :r) 0]])
(def div-inv (conj div-inv-plan [:> (var* :b) 0]))

(defn division
  "Integer division as a refinement tree; M, the intermediate condition, is
   the loop invariant."
  [inv]
  {:pre div-pre :post div-post :frame #{:q :r}
   :stmt [:seq [:assign {:q 0 :r (var* :a)}] inv
          [:loop {:guard [:>= (var* :r) (var* :b)] :inv inv :variant (var* :r)
                  :body [:assign {:q [:+ (var* :q) 1] :r [:- (var* :r) (var* :b)]}]}]]})

(deftest loop-on-integer-division
  (is (= [:refine/s.1.assign :refine/s.3.init :refine/s.3.exit :refine/s.3.bound
          :refine/s.3.inv.assign :refine/s.3.dec.assign]
         (map :id (rf/side-conditions (division div-inv)))))
  (is (empty? (refuted (division div-inv))))
  (testing "the plan's invariant without b > 0 cannot show the variant decreases"
    (is (= [{:id :refine/s.3.dec.assign
             :state {:a -2 :b -2 :q 1 :r 0 :refine/v0.s.3 0}}]
           (refuted (division div-inv-plan)))))
  (testing "refuted: a body that does not decrease the variant"
    (is (= [{:id :refine/s.3.inv.assign :state {:a -2 :b 2 :q -2 :r 2}}
            {:id :refine/s.3.dec.assign :state {:a -2 :b 2 :q -2 :r 2 :refine/v0.s.3 2}}]
           (refuted (assoc-in (division div-inv) [:stmt 3 1 :body]
                              [:assign {:q [:+ (var* :q) 1]}]))))))

(def inc-by
  "x := x + n, for n >= 0, as a contract."
  {:params [:n] :pre [:>= (var* :n) 0]
   :post [:= (var* :x) [:+ (var* :old/x) (var* :n)]]
   :frame #{:x} :effect {:x [:+ (var* :x) (var* :n)]}})

(def contracts {:contracts {:inc-by inc-by}})

(def call-triple
  {:pre [:and x>=0 [:>= (var* :y) 0]] :post [:and x>=1 [:>= (var* :y) 0]]
   :frame #{:x} :stmt [:call :inc-by {:n [:+ (var* :y) 1]}]})

(deftest call-by-contract
  (is (= [{:id :refine/s.pre :rule :call :path []
           :expression [:implies (:pre call-triple) [:>= [:+ (var* :y) 1] 0]]}
          {:id :refine/s.post :rule :call :path []
           :expression [:implies [:and [:and [:>= (var* :old/x) 0] [:>= (var* :y) 0]]
                                  [:= (var* :x) [:+ (var* :old/x) [:+ (var* :y) 1]]]]
                        (:post call-triple)]}]
         (rf/side-conditions call-triple contracts)))
  (is (empty? (refuted call-triple contracts)))
  (testing "refuted: an argument that breaks the precondition"
    (is (= [{:id :refine/s.pre :state {:x 0 :y 0}}
            {:id :refine/s.post :state {:x -1 :y 0 :old/x 0}}]
           (refuted (assoc call-triple :stmt [:call :inc-by {:n [:- 0 1]}]) contracts))))
  (testing "refused, never approximated"
    (is (= [{:reason :unknown-operation :op :inc-by}
            {:reason :missing-arguments :op :inc-by :params [:n]}
            {:reason :outside-frame :vars #{:x}}]
           (map :refusal
                [(first (rf/side-conditions call-triple))
                 (first (rf/side-conditions (assoc-in call-triple [:stmt 2] {}) contracts))
                 (last (rf/side-conditions (assoc call-triple :frame #{}) contracts))])))))

(deftest weaken-and-strengthen
  (let [t {:pre [:>= (var* :x) 2] :post x>=0 :frame #{:x}
           :stmt [:weaken x>=1 [:strengthen x>=1 [:skip]]]}]
    (is (= [:refine/s.weaken :refine/s.2.strengthen :refine/s.2.2.skip]
           (map :id (rf/side-conditions t))))
    (is (empty? (refuted t)))
    (testing "refuted: a weakened precondition the real one does not imply"
      (is (= [{:id :refine/s.weaken :state {:x -2}}]
             (refuted (assoc t :pre true)))))
    (testing "refuted: a strengthened postcondition that does not imply the real one"
      (is (= [{:id :refine/s.strengthen :state {:x -2}}]
             (refuted (assoc t :stmt [:strengthen true [:skip]])))))))

(def b1
  "Review B1: a user variable named like the rule's old value."
  {:pre [:= (var* :old/x) 3] :post [:= (var* :x) 3] :frame #{:x}
   :stmt [:call :inc-by {:n 0}]})

(def b2
  "Review B2: a user variable named like the loop's variant snapshot."
  {:pre [:and [:= (var* :refine/v0.s) -1] x>=0] :post [:<= (var* :x) 0] :frame #{:x}
   :stmt [:loop {:guard [:> (var* :x) 0] :inv [:and [:= (var* :refine/v0.s) -1] x>=0]
                 :variant (var* :x) :body [:skip]}]})

(defn- refusals [triple opts]
  (keep :refusal (rf/side-conditions triple opts)))

(deftest reserved-names-are-refused
  (is (= [{:reason :reserved-name :vars #{:old/x}}] (refusals b1 contracts)))
  (is (= [{:reason :reserved-name :vars #{:refine/v0.s}}] (refusals b2 {})))
  (testing "every place a variable is written"
    (doseq [stmt [[:assign {:old/y 1}] [:assign {:x (var* :refine/z)}]
                  [:seq [:skip] [:= (var* :old/y) 0] [:skip]]
                  [:case [[:= (var* :old/y) 0] [:skip]]]
                  [:call :inc-by {:n (var* :old/y)}]
                  [:weaken [:= (var* :old/y) 0] [:skip]]
                  [:strengthen [:= (var* :old/y) 0] [:skip]]]]
      (is (= :reserved-name (:reason (first (refusals {:pre true :post true :frame #{:x}
                                                         :stmt stmt}
                                                        contracts))))
          (pr-str stmt)))
    (is (= [{:reason :reserved-name :vars #{:old/y}}]
           (refusals {:pre true :post true :frame #{:x :old/y} :stmt [:skip]} {})))))

(deftest reserved-names-in-a-contract
  (let [t (assoc call-triple :stmt [:call :c {:n 1}])
        c (fn [k e] {:contracts {:c (assoc inc-by k e)}})]
    (is (empty? (refusals t (c :pre true))))
    (is (= [{:reason :reserved-name :op :c :vars #{:old/y}}]
           (refusals t (c :post [:= (var* :x) (var* :old/y)]))))
    (is (= [{:reason :reserved-name :op :c :vars #{:refine/k}}]
           (refusals t (c :pre [:= (var* :refine/k) 0]))))
    (is (= [{:reason :reserved-name :op :c :vars #{:old/n}}]
           (refusals (assoc t :stmt [:call :c {:old/n 1}])
                     (c :params [:old/n]))))))

(def zero
  "Review B3: a contract whose parameter is named like its frame variable."
  {:params [:x] :pre true :post [:= (var* :x) 0] :frame #{:x} :effect {:x 0}})

(def b3 {:pre true :post [:= (var* :x) 3] :frame #{:x} :stmt [:call :zero {:x 1}]})

(deftest parameters-never-meet-state
  (is (= [{:reason :param-shadows-state :op :zero :params #{:x}}]
         (refusals b3 {:contracts {:zero zero}})))
  (testing "a parameter named like a variable of the caller's P, Q or frame"
    (let [by-y (assoc inc-by :params [:y] :pre [:>= (var* :y) 0]
                      :post [:= (var* :x) [:+ (var* :old/x) (var* :y)]])
          t (assoc call-triple :stmt [:call :c {:y 1}])]
      (is (= [{:reason :param-shadows-state :op :c :params #{:y}}]
             (refusals t {:contracts {:c by-y}})))
      (is (= [{:reason :param-shadows-state :op :c :params #{:y}}]
             (refusals (assoc t :pre true :post true :frame #{:x :y})
                       {:contracts {:c by-y}})))))
  (testing "a parameter named like a variable the contract reads as old state"
    (is (= [{:reason :param-shadows-state :op :c :params #{:z}}]
           (refusals {:pre true :post true :frame #{:x :z} :stmt [:call :c {:z 1}]}
                     {:contracts {:c {:params [:z] :pre true :frame #{:x :z}
                                      :post [:= (var* :x) (var* :old/z)]}}}))))
  (testing "inc-by still refines"
    (is (empty? (refusals call-triple contracts)))
    (is (empty? (refuted call-triple contracts)))))

(def b4
  "Review B4: hole-free, but the body assigns x outside the empty frame."
  {:pre [:= (var* :x) 2] :post [:= (var* :x) 0] :frame #{}
   :stmt [:loop {:guard [:> (var* :x) 0] :inv [:>= (var* :x) 0] :variant (var* :x)
                 :body [:assign {:x [:- (var* :x) 1]}]}]})

(deftest holes-and-completeness
  (let [open (-> (division div-inv)
                 (assoc-in [:stmt 1] [:hole :init])
                 (assoc-in [:stmt 3 1 :body] [:hole :step]))]
    (is (= [{:hole :init :path [1]} {:hole :step :path [3 :body]}] (rf/holes open)))
    (is (not (rf/hole-free? open)))
    (is (not (rf/complete? open)))
    (is (rf/hole-free? (division div-inv)))
    (is (rf/complete? (division div-inv)))
    (testing "a hole states no side condition of its own"
      (is (= [:refine/s.3.init :refine/s.3.exit :refine/s.3.bound]
             (map :id (rf/side-conditions open)))))
    (testing "a refusal leaves a hole-free tree incomplete"
      (is (rf/hole-free? b4))
      (is (not (rf/complete? b4)))
      (is (not (rf/complete? b3 {:contracts {:zero zero}})))
      (is (not (rf/complete? call-triple)) "the contract is missing")
      (is (rf/complete? call-triple contracts)))))

(def domain
  {:types {:refine/small {:schema [:int {:min -2 :max 3}]}}
   :vars {:a :refine/small :b :refine/small :q :refine/small :r :refine/small
          :x :refine/small :y :refine/small}})

(def refuting-backend
  "A backend that refutes everything: enough to see `proof/attempt` accept
   the obligation shape and lower it, without a kernel."
  {:prove (fn [lowered] {:status :refuted :counterexample {:theorem (:theorem lowered)}})
   :verify (constantly true)})

;; hive-domain.proof is JVM only.
#?(:clj
   (deftest obligations-in-the-proof-shape
     (let [obs (rf/obligations domain (division div-inv))
           init (get obs :refine/s.1.assign)
           frameless (rf/obligations domain (assoc (division div-inv) :frame #{}))]
       (is (= (map :id (rf/side-conditions (division div-inv))) (keys obs)))
       (is (= {:law :refine/s.1.assign :kind :refinement :rule :assign :path [1]
               :status :ready-to-lower
               :binders {:a :refine/small :b :refine/small}
               :bounds {[:a] {:min -2 :max 3} [:b] {:min -2 :max 3}}}
              (select-keys init [:law :kind :rule :path :status :binders :bounds])))
       (testing "proof/attempt takes a refinement obligation unchanged"
         (is (= {:law :refine/s.1.assign :status :refuted
                 :counterexample {:theorem (:theorem-name init)}}
                (proof/attempt refuting-backend init))))
       (testing "the theorem name is the decision's hash, then the condition"
         (is (re-matches #"refine_[0-9a-f]{12}_s_1_assign" (str (:theorem-name init)))))
       (testing "two decisions never share a theorem name"
         (let [names (fn [obs] (set (keep :theorem-name (vals obs))))
               other (rf/obligations domain (assoc (division div-inv) :pre [:> (var* :b) 1]))]
           (is (= (count obs) (count (names obs))) "one name per side condition")
           (is (empty? (clojure.set/intersection (names obs) (names other))))
           (is (empty? (clojure.set/intersection (names obs) (names frameless))))
           (is (= (names obs) (names (rf/obligations domain (division div-inv))))
               "the same decision keeps its names")))
       (testing "a variant snapshot is an unbounded integer"
         (is (= :int (get-in obs [:refine/s.3.dec.assign :binders :refine/v0.s.3]))))
       (testing "q * b is outside the Ansatz subset: stated with its binders, refused
                 with the reason, never sent to the backend, nothing is approximated"
         (is (= {:status :unsupported :reason :outside-the-ansatz-subset
                 :refusal {:reason :nonlinear-product :operator :*}}
                (select-keys (get obs :refine/s.3.dec.assign) [:status :reason :refusal])))
         (is (= {:law :refine/s.3.dec.assign :status :unsupported
                 :reason :outside-the-ansatz-subset
                 :refusal {:reason :nonlinear-product :operator :*}}
                (select-keys (proof/attempt refuting-backend (get obs :refine/s.3.dec.assign))
                             [:law :status :reason :refusal]))))
       (testing "refusals are obligations with a reason, and stay unsupported"
         (is (= [:untyped-variables :outside-frame]
                [(:reason (get (rf/obligations (assoc domain :vars {}) (division div-inv))
                               :refine/s.1.assign))
                 (:reason (get frameless :refine/s.1.frame))]))
         (is (= :unsupported
                (:status (proof/attempt refuting-backend (get frameless :refine/s.1.frame)))))))))

(deftest the-interpreter
  (is (= {:a 7 :b 3 :q 2 :r 1} (rf/run (:stmt (division div-inv)) {:a 7 :b 3})))
  (is (= {:x 4 :y 1} (rf/run [:call :inc-by {:n [:+ (var* :y) 1]}] {:x 2 :y 1} contracts)))
  (is (= {:x 1 :z 2} (rf/run [:assign {:z 2}] {:x 1})) "assigning declares")
  (testing "faults are data"
    (is (= [:no-guard :call-pre :out-of-fuel :hole]
           (map rf/fault
                [(rf/run [:case [[:> (var* :x) 0] [:skip]]] {:x 0})
                 (rf/run [:call :inc-by {:n -1}] {:x 2} contracts)
                 (rf/run [:loop {:guard true :inv true :variant 0 :body [:skip]}] {} {:fuel 3})
                 (rf/run [:seq [:skip] true [:hole :h]] {})]))))
  (testing "reading an undeclared variable is a fault, not an exception"
    (doseq [stmt [[:assign {:x [:+ (var* :z) 1]}]
                  [:case [[:> (var* :z) 0] [:skip]]]
                  [:case [[:= (var* :z) 0] [:skip]] [true [:skip]]]
                  [:loop {:guard [:> (var* :z) 0] :inv true :variant 0 :body [:skip]}]
                  [:call :inc-by {:n (var* :z)}]
                  [:seq [:skip] true [:assign {:x (var* :z)}]]]]
      (is (= {:refine/fault :unbound-variable :vars #{:z}} (rf/run stmt {:x 1} contracts))
          (pr-str stmt)))
    (is (= {:refine/fault :unbound-variable :vars #{:x}}
           (rf/run [:call :inc-by {:n 1}] {} contracts))
        "the contract's effect reads x")))

;; Rule soundness. Values range over 0..3 and every generated expression is
;; closed over that range (min, max, 3 - e), so checking a side condition on
;; the whole bounded domain is exact for every state a run can reach.

(def tiny (range 0 4))

(def wide
  "Values of x for loop cases. Loop expressions compare x with constants in
   -5..6 (k in -2..3, P up to 3 past k), and a body moves x by at most 2, so
   every side condition compares x with constants in -7..8. -8 and 9 stand
   for every value below and above: checking on `wide` is exact although a
   run can leave it."
  (range -8 10))

(def snapshot-range
  "Values of a variant snapshot: every value a loop variant takes on `wide`."
  (range -11 12))

(defn- domain-of
  "Variable -> the values a side condition or a run ranges over in `kase`."
  [kase]
  (fn [x]
    (cond (= "refine" (namespace x)) snapshot-range
          (:dom kase) (:dom kase)
          (:loop? kase) wide
          :else tiny)))

(defn- states-over [vars dom]
  (reduce (fn [acc x] (for [s acc d (dom x)] (assoc s x d))) [{}] (sort vars)))

(defn- counterexample*
  "The first state over `dom` (variable -> values) where `expression` fails."
  [expression dom]
  (first (remove #(true? (expr/evaluate expression %))
                 (states-over (expr/variables-in expression) dom))))

(def gen-term
  (gen/one-of [(gen/elements [(var* :x) (var* :y)]) (gen/elements tiny)]))

(def gen-expr
  (gen/frequency
   [[3 gen-term]
    [2 (gen/let [op (gen/elements [:max :min]) a gen-term b gen-term] [op a b])]
    [1 (gen/fmap (fn [t] [:- 3 t]) gen-term)]]))

(def gen-atom
  (gen/let [op (gen/elements [:< :<= := :>= :>]) a gen-term b gen-term] [op a b]))

(def gen-pred
  (gen/frequency
   [[4 gen-atom]
    [2 (gen/let [op (gen/elements [:and :or]) a gen-atom b gen-atom] [op a b])]
    [1 (gen/fmap (fn [a] [:not a]) gen-atom)]
    [1 (gen/return true)]]))

(def gen-assign
  (gen/let [xs (gen/elements [[:x] [:y] [:x :y]]) es (gen/vector gen-expr 2)]
    [:assign (zipmap xs es)]))

(def gen-stmt
  "Statements per rule; the children are assignments. Loops have their own
   generator, `gen-loop-case`."
  {:skip (gen/return [:skip])
   :assign gen-assign
   :seq (gen/let [s1 gen-assign m gen-pred s2 gen-assign] [:seq s1 m s2])
   :case (gen/one-of
          [(gen/let [bs (gen/vector (gen/tuple gen-pred gen-assign) 1 2)] (into [:case] bs))
           (gen/let [g gen-atom s1 gen-assign s2 gen-assign] [:case [g s1] [[:not g] s2]])])
   :call (gen/let [a gen-expr] [:call :op {:n a}])
   :weaken (gen/let [p gen-pred s gen-assign] [:weaken p s])
   :strengthen (gen/let [q gen-pred s gen-assign] [:strengthen q s])})

(def gen-x-atom
  "x compared with a constant: the shape of a counter's guard and invariant."
  (gen/let [op (gen/elements [:< :<= := :>= :>]) k (gen/elements small)]
    [op (var* :x) k]))

(def gen-loop-pred
  (gen/frequency
   [[4 gen-x-atom]
    [2 (gen/let [a gen-x-atom b gen-x-atom] [:and a b])]
    [1 gen-atom]
    [1 (gen/return true)]]))

(defn- counter-guard
  "The guard that bounds a counter moving by `step` toward `k`."
  [step k]
  (if (= :- step) [:> (var* :x) k] [:< (var* :x) k]))

(defn- counter
  "The parts of a counter that moves x toward k by `d` (1 or 2), by `step`:
   guard, an invariant `slack` past the bound, variant, a precondition inside
   the invariant at offsets `lo`..`hi` from k (a point when equal), the exit
   and the body. With d = 2 and slack 0 the body leaves I from x = k +- 1."
  [step k d slack [lo hi]]
  (let [x (var* :x) down? (= :- step)
        b (if down? (- k slack) (+ k slack))
        at (fn [o] (if down? (+ k o) (- k o)))]
    {:guard (if down? [:> x k] [:< x k])
     :inv (if down? [:>= x b] [:<= x b])
     :variant (if down? [:- x k] [:- k x])
     :pre (cond (= lo hi) [:= x (at lo)]
                down? [:and [:>= x (at lo)] [:<= x (at hi)]]
                :else [:and [:<= x (at lo)] [:>= x (at hi)]])
     :post (if down? [:and [:>= x b] [:<= x k]] [:and [:<= x b] [:>= x k]])
     :body [step x d]}))

(defn- either
  "The counter's own `part` most of the time, otherwise a random one."
  [part noise]
  (gen/frequency [[3 (gen/return part)] [1 noise]]))

(defn- gen-around
  "A loop triple around the counter `c` moving by `step`; the body sometimes
   moves away from the bound, stalls or takes the other step size."
  [step c]
  (let [[_ x d] (:body c)]
    (gen/let [g (either (:guard c) (gen/one-of [gen-x-atom (gen/return true)]))
              i (either (:inv c) gen-loop-pred)
              vr (either (:variant c) (gen/fmap (fn [t] [:- (var* :x) t]) (gen/elements small)))
              p (either (:pre c) gen-loop-pred)
              q (either (:post c) gen-loop-pred)
              e (either (:body c)
                        (gen/elements [[({:- :+ :+ :-} step) x d] [:+ x 0] [step x (- 3 d)]]))]
      {:pre p :post q :frame #{:x :y}
       :stmt [:loop {:guard g :inv i :variant vr :body [:assign {:x e}]}]})))

(def gen-loop-case
  "A loop triple built around a counter; each part is the counter's own or,
   now and then, random, so the rules meet loops that are wrong somewhere.
   Steps of 1 and 2, and P a point or a sub-range inside I (rule 5a)."
  (gen/let [step (gen/elements [:- :+]) k (gen/elements small) d (gen/elements [1 2])
            slack (gen/elements [0 0 1]) lo (gen/elements [0 1 2 3]) w (gen/elements [0 0 1 2])
            t (gen-around step (counter step k d slack [lo (min 3 (+ lo w))]))]
    t))

(def gen-contract
  "A contract that its own effect satisfies: post is x = effect[x := old x]."
  (gen/let [pre gen-pred e gen-expr]
    (let [e (rf/subst e {:y (var* :n)})]
      {:params [:n] :pre (rf/subst pre {:y (var* :n)}) :frame #{:x} :effect {:x e}
       :post [:= (var* :x) (rf/subst e {:x (var* :old/x)})]})))

(def gen-into-contract
  "A contract with a result, which its own `:result` and effect satisfy:
   pure (frame #{}, post ret = e) or writing x (post x = e1[old x] and
   ret = e2[old x]). Every Expr is built from `gen-expr`, so a result and an
   effect stay in `tiny` (gen-expr is closed over 0..3: max, min and 3 - t)."
  (gen/let [pure? gen/boolean pre gen-pred e1 gen-expr e2 gen-expr]
    (let [n #(rf/subst % {:y (var* :n)}) old #(rf/subst % {:x (var* :old/x)})
          r (n e2) ret (var* rf/ret-var)]
      (if pure?
        {:params [:n] :pre (n pre) :frame #{} :result r :post [:= ret r]}
        {:params [:n] :pre (n pre) :frame #{:x} :effect {:x (n e1)} :result r
         :post [:and [:= (var* :x) (old (n e1))] [:= ret (old r)]]}))))

(def gen-into-case
  "A [:call :op {:n a} :into t] case: t is y when the op writes x."
  (gen/let [p gen-pred q gen-pred a gen-expr c gen-into-contract tx (gen/elements [:x :y])]
    (let [t (if (empty? (:frame c)) tx :y)]
      {:triple {:pre p :post q :frame #{:x :y} :stmt [:call :op {:n a} :into t]}
       :contracts {:op c}})))

(def gen-cond-case
  "A cond of 1 to 3 clauses, with or without :else, made a :case by cond->case."
  (gen/let [p gen-pred q gen-pred cls (gen/vector (gen/tuple gen-pred gen-assign) 1 3)
            else? gen/boolean e gen-assign]
    (let [cls (cond-> cls else? (conj [:else e]))]
      {:triple {:pre p :post q :frame #{:x :y} :stmt (rf/cond->case cls)} :clauses cls})))

(def new-form-seed
  "Their own seeds, so the stream of the existing rules does not move."
  {:into 100000 :cond 200000})

(defn sample
  "Generated case number `i` of `rule`: seed i, offset for the new forms."
  [gen-of rule i]
  (gen/generate (gen-of rule) 20 (+ i (new-form-seed rule 0))))

(declare gen-case*)

(defn gen-case [rule]
  (case rule
    :into gen-into-case
    :cond gen-cond-case
    (gen-case* rule)))

(defn- gen-case* [rule]
  (if (= :loop rule)
    (gen/fmap (fn [t] {:triple t :loop? true}) gen-loop-case)
    (gen/let [p gen-pred q gen-pred s (gen-stmt rule) c gen-contract]
      {:triple {:pre p :post q :frame #{:x :y} :stmt s} :contracts {:op c}})))

(defn- discharged?
  "Every side condition is stated and holds on the whole bounded domain."
  [kase conditions]
  (every? #(and (:expression %) (nil? (counterexample* (:expression %) (domain-of kase))))
          conditions))

(defn- runs
  "Every run of the case's statement from a P-state, as `{:from :to}`."
  [{{:keys [pre stmt]} :triple :as kase}]
  (for [state (states-over #{:x :y} (domain-of kase))
        :when (true? (expr/evaluate pre state))]
    {:from state :to (rf/run stmt state kase)}))

(defn- broken-run?
  "Total correctness: a run that faults (out of fuel included) or misses Q."
  [post {:keys [to]}]
  (or (rf/fault to) (not (true? (expr/evaluate post to)))))

(defn- violation
  "A P-state from which running the statement faults or misses Q, or nil."
  [kase]
  (first (filter #(broken-run? (get-in kase [:triple :post]) %) (runs kase))))

(defn- changes-state? [kase]
  (some (fn [{:keys [from to]}] (and (not (rf/fault to)) (not= from to))) (runs kase)))

(defn- iterates?
  "Some P-state enters the loop: the body runs at least once."
  [{{:keys [stmt]} :triple :as kase}]
  (some #(true? (expr/evaluate (:guard (second stmt)) (:from %))) (runs kase)))

(defn- leaves-p?
  "Rule 5a: some state reached at the loop head during a run from P satisfies
   I and G but not P, so {P and G} S {I} and {I and G} S {I} can differ."
  [{{:keys [pre stmt]} :triple :as kase}]
  (let [{:keys [guard inv body]} (second stmt)
        holds? (fn [e s] (true? (expr/evaluate e s)))]
    (some (fn [{:keys [from]}]
            (some #(and (holds? inv %) (holds? guard %) (not (holds? pre %)))
                  (take-while #(and (map? %) (not (rf/fault %)))
                              (take 30 (iterate #(when (holds? guard %) (rf/run body %))
                                                from)))))
          (runs kase))))

(defn soundness
  "Runs `samples` generated cases of `rule` under `rule-set`: how many had
   every side condition discharged, how many of those change the state, how
   many loops of those iterate, and the first discharged case (by sample
   index) whose run broke the triple."
  [rule-set rule samples]
  (let [cases (map-indexed (fn [i _] (assoc (sample gen-case rule i) :run i))
                           (range samples))
        applicable (filter #(discharged? % (rf/side-conditions (:triple %)
                                                               (assoc % :rules rule-set)))
                           cases)]
    {:applicable (count applicable)
     :changing (count (filter changes-state? applicable))
     :iterating (when (= :loop rule) (count (filter iterates? applicable)))
     :leaving (when (= :loop rule) (count (filter leaves-p? applicable)))
     :broken (some (fn [k] (when-let [v (violation k)]
                             (assoc v :triple (:triple k) :run (:run k))))
                   applicable)}))

(def rule-names [:skip :assign :seq :case :loop :call :weaken :strengthen])

(def minimum
  "Discharged cases a rule must reach: that change the state, or, for the
   loop, whose body runs at least once."
  20)

(deftest every-rule-is-sound-on-the-bounded-domain
  (doseq [rule rule-names]
    (let [{:keys [changing iterating leaving broken]} (soundness rf/rules rule 300)]
      (testing (str rule)
        (when (not= :skip rule)
          (is (<= minimum changing) "enough discharged cases change the state"))
        (when (= :loop rule)
          (is (<= minimum iterating) "enough discharged loops run their body")
          (is (<= minimum leaving) "enough discharged loops reach an I and G state outside P"))
        (is (nil? broken))))))

(defn- constants-in [e]
  (cond (number? e) [e] (vector? e) (mapcat constants-in (rest e)) :else []))

(defn- case-constants
  "Every integer constant of a generated case's side conditions and statement.
   With them all in 0..3 and every Expr closed over 0..3 (max, min, 3 - t),
   no run leaves `tiny`, so the bounded check is exact (review round 4, N1)."
  [{:keys [triple contracts]}]
  (constants-in (into [(:pre triple) (:post triple) (:stmt triple)]
                      (keep :expression (rf/side-conditions triple {:contracts contracts})))))

(deftest the-new-forms-are-sound-on-the-bounded-domain
  (doseq [rule [:into :cond]]
    (let [{:keys [applicable changing broken]} (soundness rf/rules rule 300)]
      (testing (str rule)
        (is (<= minimum changing) "enough discharged cases change the state")
        (is (nil? broken))
        (is (every? #(<= 0 % 3) (mapcat case-constants (map #(sample gen-case rule %) (range 300))))
            "N1: every constant stays in tiny = 0..3, so the check on tiny is exact")
        (println rule "applicable" applicable "changing" changing)))))

(def b5-bound
  "Review B5: passes every loop condition but :bound, and never ends from x < 0."
  {:pre true :post true :frame #{:x}
   :stmt [:loop {:guard true :inv true :variant (var* :x)
                 :body [:assign {:x [:- (var* :x) 1]}]}]})

(def b5-inv
  "Review B5: passes every loop condition but the invariant premise."
  {:pre [:= (var* :x) 2] :post [:= (var* :x) 2] :frame #{:x}
   :stmt [:loop {:guard [:> (var* :x) 0] :inv [:= (var* :x) 2] :variant (var* :x)
                 :body [:assign {:x [:- (var* :x) 1]}]}]})

(def n1
  "Review round 2, N1: P is a point inside I and the body steps by 2, so the
   run leaves I from x = 1, an I-state outside P. Ends at x = -1."
  {:pre [:= (var* :x) 3] :post [:= (var* :x) 0] :frame #{:x}
   :stmt [:loop {:guard [:> (var* :x) 0] :inv [:>= (var* :x) 0] :variant (var* :x)
                 :body [:assign {:x [:- (var* :x) 2]}]}]})

(deftest the-loop-rule-refutes-review-b5
  (is (= [{:id :refine/s.bound :state {:x -2}}] (refuted b5-bound)))
  (is (= [{:id :refine/s.inv.assign :state {:x 2}}] (refuted b5-inv)))
  (testing "and both are really wrong"
    (is (= :out-of-fuel (rf/fault (:to (violation {:triple b5-bound :loop? true})))))
    (is (= {:from {:x 2 :y -8} :to {:x 0 :y -8}}
           (violation {:triple b5-inv :loop? true})))))

(deftest the-loop-rule-refutes-review-n1
  (is (= [{:id :refine/s.inv.assign :state {:x 1}}] (refuted n1)))
  (testing "and it is really wrong: from x = 3 the loop ends at x = -1"
    (is (= {:x -1} (rf/run (:stmt n1) {:x 3})))
    (is (= {:from {:x 3 :y -8} :to {:x -1 :y -8}} (violation {:triple n1 :loop? true})))))

(def seq-body-limit
  "Amendment rule 9, a stated limit: a loop body that is a :seq. The midpoint
   M may not name the snapshot :refine/v0.s, so V < v0 cannot cross it."
  {:pre [:>= (var* :x) 0] :post [:= (var* :x) 0] :frame #{:x}
   :stmt [:loop {:guard [:> (var* :x) 0] :inv [:>= (var* :x) 0] :variant (var* :x)
                 :body [:seq [:skip] [:> (var* :x) 0] [:assign {:x [:- (var* :x) 1]}]]}]})

(deftest known-limit-a-seq-loop-body-cannot-pass-dec
  (testing "KNOWN LIMIT (rule 9): fails :dec although no run from P breaks"
    (is (= [{:id :refine/s.dec.3.assign :state {:x 1 :refine/v0.s -2}}]
           (refuted seq-body-limit)))
    (is (nil? (violation {:triple seq-body-limit :loop? true})))))

(defn- without
  "The rule `tag` of `rf/rules` with its own side condition `kind` dropped."
  [tag kind]
  (fn [rules ctx stmt path]
    (vec (remove #(= (rf/condition-id path kind) (:id %))
                 ((get rf/rules tag) rules ctx stmt path)))))

(defn- assign-without-substitution [_ {:keys [pre post]} _ path]
  [{:id (rf/condition-id path :assign) :rule :assign :path path
    :expression (rf/implies pre post)}])

(defn- assign-sequential
  "x := E1, y := E2 substituted one after the other, in `order`."
  [order]
  (fn [_ {:keys [pre post]} [_ bindings] path]
    [{:id (rf/condition-id path :assign) :rule :assign :path path
      :expression (rf/implies pre (reduce (fn [q x] (if-let [e (get bindings x)]
                                                      (rf/subst q {x e})
                                                      q))
                                          post order))}]))

(defn- replace-condition
  "The rule `tag` of `rf/rules` with the expression of its condition `kind`
   replaced by `(f ctx stmt)`."
  [tag kind f]
  (fn [rules ctx stmt path]
    (mapv #(if (= (rf/condition-id path kind) (:id %))
             (assoc % :expression (f ctx stmt))
             %)
          ((get rf/rules tag) rules ctx stmt path))))

(defn- loop-without-premise
  "The loop rule without the sub-triple stated at child `k` (:inv or :dec)."
  [k]
  (fn [rules ctx stmt path]
    (vec (remove #(= (conj path k) (subvec (:path %) 0 (min (count (:path %)) (inc (count path)))))
                 ((get rf/rules :loop) rules ctx stmt path)))))

(defn- call-post
  "A wrong call :post condition. `:olds?` false keeps P on the new state,
   `:p?` false drops P, `:args-new?` reads the arguments in the new state."
  [{:keys [olds? p? args-new?]}]
  (fn [{:keys [pre post contracts]} [_ op args]]
    (let [{cpost :post frame :frame params :params} (get contracts op)
          olds (into {} (map (fn [x] [x [:var (rf/old-var x)]])) frame)
          actuals (select-keys args params)
          before (if args-new? actuals (update-vals actuals #(rf/subst % olds)))]
      (rf/implies (rf/conjunction (if p? (rf/subst pre (if olds? olds {})) true)
                            (rf/subst cpost before))
                  post))))

(defn- seq-s2-from-p [rules {:keys [pre post] :as ctx} [_ s1 mid s2] path]
  (into (rf/conditions rules (assoc ctx :post mid) s1 (conj path 1))
        (rf/conditions rules (assoc ctx :pre pre :post post) s2 (conj path 3))))

(defn- case-first-guard
  "Coverage over the real guards, every branch checked under the first one."
  [rules {:keys [pre post] :as ctx} [_ & branches] path]
  (let [g (ffirst branches)]
    (into [{:id (rf/condition-id path :coverage) :rule :case :path path
            :expression (rf/implies pre (apply rf/disjunction (map first branches)))}]
          (mapcat (fn [i [_ s]]
                    (rf/conditions rules (assoc ctx :pre (rf/conjunction pre g) :post post)
                                   s (conj path (inc i))))
                  (range) branches))))

(defn- loop-with-dec
  "The loop rule with its :dec premise replaced by {I and G and pin} S {post},
   `(f variant v0)` giving `[pin post]`."
  [f]
  (fn [rules ctx [_ {:keys [guard inv variant body]} :as stmt] path]
    (let [[pin post] (f variant [:var (rf/variant-var path)])]
      (into ((loop-without-premise :dec) rules ctx stmt path)
            (rf/conditions rules (assoc ctx :pre (rf/conjunction inv guard pin) :post post)
                           body (conj path :dec))))))

(defn- loop-inv-from-p
  "Review round 2, N1: the invariant premise stated as {P and G} S {I}
   instead of {I and G} S {I}."
  [rules {:keys [pre] :as ctx} [_ {:keys [guard inv body]} :as stmt] path]
  (into ((loop-without-premise :inv) rules ctx stmt path)
        (rf/conditions rules (assoc ctx :pre (rf/conjunction pre guard) :post inv)
                       body (conj path :inv))))

(def review-r2-wrong-rules
  "The reviewer's seven wrong rules of round 2, so the next round starts from
   them (amendment 1, rule 6a)."
  {:loop/init-reversed
   [:loop (replace-condition :loop :init (fn [{:keys [pre]} [_ {:keys [inv]}]]
                                           (rf/implies inv pre)))]
   :loop/exit-with-guard
   [:loop (replace-condition :loop :exit (fn [{:keys [post]} [_ {:keys [inv guard]}]]
                                           (rf/implies (rf/conjunction inv guard) post)))]
   :loop/bound-at-exit
   [:loop (replace-condition :loop :bound (fn [_ [_ {:keys [inv guard variant]}]]
                                            (rf/implies (rf/conjunction inv [:not guard])
                                                        [:>= variant 0])))]
   :loop/dec-v-not-v0
   [:loop (loop-with-dec (fn [vr v0] [[:= vr v0] [:not [:= vr v0]]]))]
   :case/coverage-reversed
   [:case (replace-condition :case :coverage (fn [{:keys [pre]} [_ & branches]]
                                               (rf/implies (apply rf/disjunction (map first branches))
                                                           pre)))]
   :seq/s1-against-q
   [:seq (fn [rules {:keys [post] :as ctx} [_ s1 mid s2] path]
           (into (rf/conditions rules (assoc ctx :post post) s1 (conj path 1))
                 (rf/conditions rules (assoc ctx :pre mid :post post) s2 (conj path 3))))]
   :assign/first-binding-only
   [:assign (fn [_ {:keys [pre post]} [_ bindings] path]
              [{:id (rf/condition-id path :assign) :rule :assign :path path
                :expression (rf/implies pre (rf/subst post (into {} [(first bindings)])))}])]})

(def wrong-rules-0caa183
  "The kill list of contract rule 6, as data: wrong-rule name -> [rule
   replacement]."
  {:skip/no-condition [:skip (without :skip :skip)]
   :assign/no-substitution [:assign assign-without-substitution]
   :assign/sequential-x-then-y [:assign (assign-sequential [:x :y])]
   :assign/sequential-y-then-x [:assign (assign-sequential [:y :x])]
   :seq/s1-only [:seq (fn [rules ctx [_ s1 mid] path]
                        (rf/conditions rules (assoc ctx :post mid) s1 (conj path 1)))]
   :seq/s2-from-p [:seq seq-s2-from-p]
   :case/no-coverage [:case (without :case :coverage)]
   :case/first-guard-everywhere [:case case-first-guard]
   :loop/no-exit [:loop (without :loop :exit)]
   :loop/no-bound [:loop (without :loop :bound)]
   :loop/no-init [:loop (without :loop :init)]
   :loop/no-inv-premise [:loop (loop-without-premise :inv)]
   :loop/no-dec [:loop (loop-without-premise :dec)]
   :loop/non-strict-dec [:loop (loop-with-dec (fn [vr v0] [[:= vr v0] [:<= vr v0]]))]
   :loop/dec-without-snapshot [:loop (loop-with-dec (fn [vr _] [true [:< vr [:+ vr 1]]]))]
   :call/no-pre [:call (without :call :pre)]
   :call/no-old-values [:call (replace-condition :call :post (call-post {:p? true}))]
   :call/post-op-implies-q-only [:call (fn [rules ctx stmt path]
                                         (vec (remove #(= (rf/condition-id path :pre) (:id %))
                                                      ((replace-condition :call :post (call-post {}))
                                                       rules ctx stmt path))))]
   :call/args-in-new-state [:call (replace-condition :call :post
                                                     (call-post {:olds? true :p? true :args-new? true}))]
   :weaken/no-condition [:weaken (without :weaken :weaken)]
   :weaken/p'-implies-p [:weaken (replace-condition :weaken :weaken
                                                    (fn [{:keys [pre]} [_ p' _]] (rf/implies p' pre)))]
   :strengthen/no-condition [:strengthen (without :strengthen :strengthen)]
   :strengthen/q-implies-q' [:strengthen (replace-condition :strengthen :strengthen
                                                            (fn [{:keys [post]} [_ q' _]] (rf/implies post q')))]})

(def wrong-rules
  "The kill list, as data: wrong-rule name -> [rule replacement]. Rule 6a:
   per premise, the premise dropped and the premise stated over the wrong
   assertion, with the reviewer's round 2 rules."
  (merge wrong-rules-0caa183
         review-r2-wrong-rules
         {:loop/inv-from-p [:loop loop-inv-from-p]}))

;; The kill check of these rows (every one broken by a discharged case of the
;; first stream, at a pinned run) is part of the kill-matrix test, which
;; computes the same harness once: see `first-stream-kills`.

;; Amendment 2 (rules 6b, 6c, 6d). The loop rule rebuilt from five premise
;; builders, so a wrong loop rule is one premise replaced or dropped.

(def loop-premises
  "The premises of the loop rule over the parts {:P :Q :G :I :V :v0}: :init,
   :exit and :bound give an implication, :inv and :dec give [pre post] of the
   sub-triple over the body."
  {:init (fn [{:keys [P I]}] (rf/implies P I))
   :exit (fn [{:keys [Q G I]}] (rf/implies (rf/conjunction I [:not G]) Q))
   :bound (fn [{:keys [G I V]}] (rf/implies (rf/conjunction I G) [:>= V 0]))
   :inv (fn [{:keys [G I]}] [(rf/conjunction I G) I])
   :dec (fn [{:keys [G I V v0]}] [(rf/conjunction (rf/conjunction I G) [:= V v0]) [:< V v0]])})

(defn loop-from
  "The loop rule from `loop-premises` with `overrides` merged in; a premise
   overridden by nil is dropped. (loop-from {}) states what rf/loop-rule states."
  [overrides]
  (let [ps (merge loop-premises overrides)]
    (fn [rules {:keys [pre post] :as ctx} [_ {:keys [guard inv variant body]}] path]
      (let [parts {:P pre :Q post :G guard :I inv :V variant
                   :v0 [:var (rf/variant-var path)]}]
        (vec (concat
              (for [k [:init :exit :bound] :let [f (get ps k)] :when f]
                {:id (rf/condition-id path k) :rule :loop :path path :expression (f parts)})
              (mapcat (fn [k] (when-let [f (get ps k)]
                                (let [[p q] (f parts)]
                                  (rf/conditions rules (assoc ctx :pre p :post q)
                                                 body (conj path k)))))
                      [:inv :dec])))))))

(def x* (var* :x))
(def y* (var* :y))

(defn witness-facts
  "Rule 6c: the three facts of `triple` as a witness against the wrong rule
   `[rule wrong]`, on the test's own domain. :discharged, every condition of
   the wrong rule holds; :refuted, the real rule's conditions that fail, each
   with its state (or its refusal); :violation, the first run from a P-state
   that misses Q or faults, out of fuel included."
  ([wrong-rule triple] (witness-facts wrong-rule triple {:op inc-by}))
  ([[rule wrong] triple contracts]
   (let [kase {:triple triple :loop? (= :loop rule) :contracts contracts}
         dom (domain-of kase)]
     {:discharged (discharged? kase (rf/side-conditions
                                     triple (assoc kase :rules (assoc rf/rules rule wrong))))
      :refuted (vec (keep (fn [{:keys [id expression refusal]}]
                            (if refusal
                              {:id id :refusal refusal}
                              (when-let [s (counterexample* expression dom)] {:id id :state s})))
                          (rf/side-conditions triple kase)))
      :violation (violation kase)})))

(defn witness?
  "The three checks of rule 6c on `witness-facts`."
  [{:keys [discharged refuted violation]}]
  (boolean (and discharged (seq refuted) violation)))

(def review-r3
  "Review round 3: three wrong loop rules that survive the harness, each a
   premise replaced in `loop-premises`, with the reviewer's hand triple."
  {:loop/bound-p
   {:premise {:bound (fn [{:keys [P G V]}] (rf/implies (rf/conjunction P G) [:>= V 0]))}
    :triple {:pre [:= x* 0] :post [:= x* 0] :frame #{:x}
             :stmt [:loop {:guard true :inv true :variant x* :body [:assign {:x [:- x* 1]}]}]}}
   :loop/dec-p-for-i
   {:premise {:dec (fn [{:keys [P G V v0]}] [(rf/conjunction (rf/conjunction P G) [:= V v0]) [:< V v0]])}
    :triple {:pre [:= x* 3] :post [:= x* 0] :frame #{:x}
             :stmt [:loop {:guard [:> x* 0] :inv [:and [:>= x* 0] [:<= x* 4]] :variant x*
                           :body [:assign {:x [:- 4 x*]}]}]}}
   :loop/inv-post-q
   {:premise {:inv (fn [{:keys [Q G I]}] [(rf/conjunction I G) Q])}
    :triple {:pre [:= x* 2] :post [:<= x* -1] :frame #{:x}
             :stmt [:loop {:guard [:not [:= x* 0]] :inv [:>= x* 1] :variant x*
                           :body [:assign {:x [:- 0 x*]}]}]}}})

(def witnesses
  "Rule 6c: a witness triple per wrong rule that the harness breaks on fewer
   than 3 samples of 300. The review round 3 triples, and four shrunk by hand
   from the harness's own broken sample: bound-at-exit and bound-reversed
   from run 284 (pre y < 0, guard and inv true, variant x + 1, body x - 1),
   seq/s2-from-p from run 200, assign/sequential-y-then-x from run 150."
  (merge (update-vals review-r3 :triple)
         {:loop/bound-at-exit (get-in review-r3 [:loop/bound-p :triple])
          :loop/bound-reversed (get-in review-r3 [:loop/bound-p :triple])
          :seq/s2-from-p {:pre [:>= x* 1] :post [:>= x* 1] :frame #{:x :y}
                          :stmt [:seq [:assign {:x 0}] true [:assign {:y y*}]]}
          :assign/sequential-y-then-x {:pre true :post [:= y* x*] :frame #{:x :y}
                                       :stmt [:assign {:x y* :y x*}]}}))

(def more-witnesses
  "Rule 6c for the matrix rows the harness breaks on fewer than 3 samples
   that are not in `witnesses`; each shrunk by hand from a broken sample."
  {:loop/init-p-implies-q {:pre [:= x* 0] :post [:= x* 0] :frame #{:x}
                           :stmt [:loop {:guard true :inv false :variant x*
                                         :body [:assign {:x [:- x* 1]}]}]}
   :assign/sequential-x-then-y (witnesses :assign/sequential-y-then-x)
   :seq/s1-against-q {:pre true :post [:= x* 0] :frame #{:x :y}
                      :stmt [:seq [:assign {:x 0}] [:= x* 1] [:assign {:x [:- x* 1]}]]}
   :call/args-in-new-state {:pre [:= x* 1] :post [:= x* 3] :frame #{:x :y}
                            :stmt [:call :op {:n x*}]}
   :call/pre-from-q {:pre true :post [:<= x* 1] :frame #{:x :y}
                     :stmt [:call :op {:n [:- 1 x*]}]}})

(def witness-refutations
  "Per witness row: the real rule's refuted condition and state, and the run
   that breaks. Pinned by the kill-matrix test (it held the two tests
   review-r3-wrong-rules-are-unsound and thin-rows-have-witnesses until item 8
   of the emitter folded them in)."
  (let [fuel {:refine/fault :out-of-fuel}
        bound {:refuted [{:id :refine/s.bound :state {:x -8}}] :violation {:from {:x 0 :y -8} :to fuel}}]
    {:loop/bound-p bound :loop/bound-at-exit bound :loop/bound-reversed bound
     :loop/dec-p-for-i {:refuted [{:id :refine/s.dec.assign :state {:x 1 :refine/v0.s 1}}]
                        :violation {:from {:x 3 :y -8} :to fuel}}
     :loop/inv-post-q {:refuted [{:id :refine/s.inv.assign :state {:x 1}}]
                       :violation {:from {:x 2 :y -8} :to fuel}}
     :loop/init-p-implies-q {:refuted [{:id :refine/s.init :state {:x 0}}]
                             :violation {:from {:x 0 :y -8} :to fuel}}
     :seq/s2-from-p {:refuted [{:id :refine/s.3.assign :state {:x 0}}]
                     :violation {:from {:x 1 :y 0} :to {:x 0 :y 0}}}
     :seq/s1-against-q {:refuted [{:id :refine/s.1.assign :state {}}]
                        :violation {:from {:x 0 :y 0} :to {:x -1 :y 0}}}
     :assign/sequential-y-then-x {:refuted [{:id :refine/s.assign :state {:x 0 :y 1}}]
                                  :violation {:from {:x 0 :y 1} :to {:x 1 :y 0}}}
     :assign/sequential-x-then-y {:refuted [{:id :refine/s.assign :state {:x 0 :y 1}}]
                                  :violation {:from {:x 0 :y 1} :to {:x 1 :y 0}}}
     :call/args-in-new-state {:refuted [{:id :refine/s.post :state {:x 2 :old/x 1}}]
                              :violation {:from {:x 1 :y 0} :to {:x 2 :y 0}}}
     :call/pre-from-q {:refuted [{:id :refine/s.pre :state {:x 2}}]
                       :violation {:from {:x 2 :y 0} :to {:refine/fault :call-pre}}}}))

(def first-stream-kills
  "The kill table of the first stream at cc038ca, as printed by
   kill-check-every-wrong-rule-is-caught: row -> first broken run of 300.
   Rule 6d's second generator must leave it unchanged row for row."
  (sorted-map
   :assign/first-binding-only 40 :assign/no-substitution 40 :assign/sequential-x-then-y 112
   :assign/sequential-y-then-x 150 :call/args-in-new-state 98 :call/no-old-values 11 :call/no-pre 4
   :call/post-op-implies-q-only 8 :case/coverage-reversed 16 :case/first-guard-everywhere 0
   :case/no-coverage 16 :loop/bound-at-exit 284 :loop/dec-v-not-v0 3 :loop/dec-without-snapshot 3
   :loop/exit-with-guard 4 :loop/init-reversed 0 :loop/inv-from-p 55 :loop/no-bound 98 :loop/no-dec 3
   :loop/no-exit 4 :loop/no-init 0 :loop/no-inv-premise 5 :loop/non-strict-dec 7 :seq/s1-against-q 26
   :seq/s1-only 9 :seq/s2-from-p 200 :skip/no-condition 0 :strengthen/no-condition 11
   :strengthen/q-implies-q' 11 :weaken/no-condition 3 :weaken/p'-implies-p 3))

(def premise-builders
  "Rule 6b: the premises of every rule but the loop (see `loop-premises`)
   over named parts. P and Q; E the bindings; M the midpoint; Gs the guards
   and G one guard; P' and Q' the weakened and strengthened assertions; for
   a call, P-old (P on the old state), pre-args and post-old-args."
  {:skip {:skip (fn [{:keys [P Q]}] (rf/implies P Q))}
   :assign {:assign (fn [{:keys [P Q E]}] (rf/implies P (rf/subst Q E)))}
   :seq {:s1 (fn [{:keys [P M]}] [P M]) :s2 (fn [{:keys [M Q]}] [M Q])}
   :case {:coverage (fn [{:keys [P Gs]}] (rf/implies P (apply rf/disjunction Gs)))
          :branch (fn [{:keys [P Q G]}] [(rf/conjunction P G) Q])}
   :call {:pre (fn [{:keys [P pre-args]}] (rf/implies P pre-args))
          :post (fn [{:keys [P-old post-old-args Q]}]
                  (rf/implies (rf/conjunction P-old post-old-args) Q))}
   :weaken {:weaken (fn [{:keys [P P']}] (rf/implies P P')) :sub (fn [{:keys [P' Q]}] [P' Q])}
   :strengthen {:strengthen (fn [{:keys [Q Q']}] (rf/implies Q' Q))
                :sub (fn [{:keys [P Q']}] [P Q'])}})

(defn- frame-refusal [tag path frame assigned]
  (when-let [out (seq (remove (set frame) assigned))]
    [{:id (rf/condition-id path :frame) :rule tag :path path
      :refusal {:reason :outside-frame :vars (set out)}}]))

(defn- call-parts
  "The parts of a call's premises, or the call's refusal as [reason details]."
  [{:keys [pre post contracts] :as ctx} [_ op args]]
  (or (@#'rf/call-refusal ctx op args)
      (let [c (get contracts op)
            olds (into {} (map (fn [x] [x [:var (rf/old-var x)]])) (:frame c))
            actuals (into {} (map (fn [p] [p (get args p)])) (:params c))]
        {:P pre :Q post :P-old (rf/subst pre olds) :frame (:frame c)
         :pre-args (rf/subst (:pre c) actuals)
         :post-old-args (rf/subst (:post c) (update-vals actuals #(rf/subst % olds)))})))

(defn rule-from
  "The rule `tag` from `premise-builders` (the loop from `loop-premises`) with
   `overrides` merged in; a premise overridden by nil is dropped. With no
   overrides it states what rf/rules states."
  [tag overrides]
  (if (= :loop tag)
    (loop-from overrides)
    (let [ps (merge (premise-builders tag) overrides)
          cnd (fn [k path parts]
                (when-let [f (ps k)]
                  [{:id (rf/condition-id path k) :rule tag :path path :expression (f parts)}]))
          sub (fn [k rules ctx parts s path]
                (when-let [f (ps k)]
                  (let [[p q] (f parts)]
                    (rf/conditions rules (assoc ctx :pre p :post q) s path))))]
      (fn [rules {:keys [pre post frame] :as ctx} stmt path]
        (let [base {:P pre :Q post}]
          (vec
           (case tag
             :skip (cnd :skip path base)
             :assign (concat (cnd :assign path (assoc base :E (second stmt)))
                             (frame-refusal :assign path frame (keys (second stmt))))
             :seq (let [[_ s1 m s2] stmt parts (assoc base :M m)]
                    (concat (sub :s1 rules ctx parts s1 (conj path 1))
                            (sub :s2 rules ctx parts s2 (conj path 3))))
             :case (let [bs (rest stmt)]
                     (concat (cnd :coverage path (assoc base :Gs (map first bs)))
                             (mapcat (fn [i [g s]]
                                       (sub :branch rules ctx (assoc base :G g) s (conj path (inc i))))
                                     (range) bs)))
             (:weaken :strengthen)
             (let [[_ a s] stmt parts (assoc base (if (= :weaken tag) :P' :Q') a)]
               (concat (cnd tag path parts) (sub :sub rules ctx parts s (conj path 2))))
             :call (let [parts (call-parts ctx stmt)]
                     (if (vector? parts)
                       [{:id (rf/condition-id path :call) :rule :call :path path
                         :refusal (apply merge {:reason (first parts)} (rest parts))}]
                       (concat (cnd :pre path parts) (cnd :post path parts)
                               (frame-refusal :call path frame (:frame parts))))))))))))

(deftest every-rule-rebuilt-from-its-premises-states-the-same
  (doseq [r rule-names]
    (testing (str r)
      (is (every? #(= (rf/side-conditions (:triple %) %)
                      (rf/side-conditions (:triple %) (assoc % :rules (assoc rf/rules r (rule-from r {})))))
                  (map #(gen/generate (gen-case r) 20 %) (range 300)))))))

;; Rule 6b: the kill matrix, one row per (rule, premise, kind).

(def kinds
  "The fixed list of mis-statements of amendment 2, rule 6b."
  [:dropped :reversed :wrong-assertion :hypothesis-dropped])

(defn- row
  "One matrix row. `wrong` is an override map for `rule-from` or a rule
   function; `verdict` is :unsound, or the argument of a :sound row."
  [rule premise kind name wrong verdict]
  (merge {:rule rule :premise premise :kind kind :name name
          :wrong (if (map? wrong) (rule-from rule wrong) wrong)}
         (if (string? verdict) {:verdict :sound :argument verdict} {:verdict :unsound})))

(defn- old
  "The wrong rule of the kill table at 0f2e756 named `k`."
  [k]
  (second (wrong-rules k)))

(def ^:private imp rf/implies)
(def ^:private cj rf/conjunction)

(defn- case-first-branch-only
  "The case rule checking the first branch only."
  [rules ctx stmt path]
  (vec (remove #(let [p (:path %)]
                  (and (> (count p) (count path)) (not= 1 (nth p (count path)))))
               ((rule-from :case {}) rules ctx stmt path))))

(def ^:private weaker-pre "a weaker precondition of the same sub-triple")

(def matrix-loop
  [(row :loop :init :dropped :loop/no-init (old :loop/no-init) :unsound)
   (row :loop :init :reversed :loop/init-reversed (old :loop/init-reversed) :unsound)
   (row :loop :init :wrong-assertion :loop/init-p-implies-g {:init (fn [{:keys [P G]}] (imp P G))} :unsound)
   (row :loop :init :wrong-assertion :loop/init-p-implies-q {:init (fn [{:keys [P Q]}] (imp P Q))} :unsound)
   (row :loop :init :hypothesis-dropped :loop/init-without-p {:init (fn [{:keys [I]}] (imp true I))}
        "I everywhere implies P => I")
   (row :loop :exit :dropped :loop/no-exit (old :loop/no-exit) :unsound)
   (row :loop :exit :reversed :loop/exit-reversed {:exit (fn [{:keys [Q G I]}] (imp Q (cj I [:not G])))} :unsound)
   (row :loop :exit :wrong-assertion :loop/exit-with-guard (old :loop/exit-with-guard) :unsound)
   (row :loop :exit :wrong-assertion :loop/exit-p-not-g {:exit (fn [{:keys [P Q G]}] (imp (cj P [:not G]) Q))} :unsound)
   (row :loop :exit :hypothesis-dropped :loop/exit-without-i {:exit (fn [{:keys [Q G]}] (imp [:not G] Q))}
        "not G => Q implies I and not G => Q")
   (row :loop :exit :hypothesis-dropped :loop/exit-without-not-g {:exit (fn [{:keys [Q I]}] (imp I Q))}
        "I => Q implies I and not G => Q")
   (row :loop :bound :dropped :loop/no-bound (old :loop/no-bound) :unsound)
   (row :loop :bound :reversed :loop/bound-reversed {:bound (fn [{:keys [G I V]}] (imp [:>= V 0] (cj I G)))} :unsound)
   (row :loop :bound :wrong-assertion :loop/bound-at-exit (old :loop/bound-at-exit) :unsound)
   (row :loop :bound :wrong-assertion :loop/bound-p (get-in review-r3 [:loop/bound-p :premise]) :unsound)
   (row :loop :bound :hypothesis-dropped :loop/bound-without-g {:bound (fn [{:keys [I V]}] (imp I [:>= V 0]))}
        "I => V >= 0 implies I and G => V >= 0")
   (row :loop :bound :hypothesis-dropped :loop/bound-without-i {:bound (fn [{:keys [G V]}] (imp G [:>= V 0]))}
        "G => V >= 0 implies I and G => V >= 0")
   (row :loop :inv :dropped :loop/no-inv-premise (old :loop/no-inv-premise) :unsound)
   (row :loop :inv :reversed :loop/inv-reversed {:inv (fn [{:keys [G I]}] [I (cj I G)])}
        "{I} S {I and G} implies {I and G} S {I}: a weaker precondition and a stronger postcondition")
   (row :loop :inv :wrong-assertion :loop/inv-from-p (old :loop/inv-from-p) :unsound)
   (row :loop :inv :wrong-assertion :loop/inv-not-g {:inv (fn [{:keys [G I]}] [(cj I [:not G]) I])} :unsound)
   (row :loop :inv :wrong-assertion :loop/inv-p-no-g {:inv (fn [{:keys [P I]}] [P I])} :unsound)
   (row :loop :inv :wrong-assertion :loop/inv-post-q (get-in review-r3 [:loop/inv-post-q :premise]) :unsound)
   (row :loop :inv :wrong-assertion :loop/inv-post-p {:inv (fn [{:keys [P G I]}] [(cj I G) P])}
        "with init P => I, {I and G} S {P} implies {I and G} S {I}")
   (row :loop :inv :hypothesis-dropped :loop/inv-without-g {:inv (fn [{:keys [I]}] [I I])} weaker-pre)
   (row :loop :inv :hypothesis-dropped :loop/inv-without-i {:inv (fn [{:keys [G I]}] [G I])} weaker-pre)
   (row :loop :dec :dropped :loop/no-dec (old :loop/no-dec) :unsound)
   (row :loop :dec :reversed :loop/dec-reversed
        {:dec (fn [{:keys [G I V v0]}] [(cj (cj I G) [:= V v0]) [:> V v0]])} :unsound)
   (row :loop :dec :reversed :loop/non-strict-dec (old :loop/non-strict-dec) :unsound)
   (row :loop :dec :wrong-assertion :loop/dec-v-not-v0 (old :loop/dec-v-not-v0) :unsound)
   (row :loop :dec :wrong-assertion :loop/dec-without-snapshot (old :loop/dec-without-snapshot) :unsound)
   (row :loop :dec :wrong-assertion :loop/dec-p-for-i (get-in review-r3 [:loop/dec-p-for-i :premise]) :unsound)
   (row :loop :dec :wrong-assertion :loop/dec-not-g
        {:dec (fn [{:keys [G I V v0]}] [(cj (cj I [:not G]) [:= V v0]) [:< V v0]])} :unsound)
   (row :loop :dec :wrong-assertion :loop/dec-post-bound
        {:dec (fn [{:keys [G I V v0]}] [(cj (cj I G) [:= V v0]) [:>= V 0]])} :unsound)
   (row :loop :dec :hypothesis-dropped :loop/dec-without-g
        {:dec (fn [{:keys [I V v0]}] [(cj I [:= V v0]) [:< V v0]])} weaker-pre)
   (row :loop :dec :hypothesis-dropped :loop/dec-without-i
        {:dec (fn [{:keys [G V v0]}] [(cj G [:= V v0]) [:< V v0]])} weaker-pre)])

(def matrix-straight
  [(row :skip :skip :dropped :skip/no-condition (old :skip/no-condition) :unsound)
   (row :skip :skip :reversed :skip/reversed {:skip (fn [{:keys [P Q]}] (imp Q P))} :unsound)
   (row :skip :skip :hypothesis-dropped :skip/without-p {:skip (fn [{:keys [Q]}] (imp true Q))}
        "Q everywhere implies P => Q")
   (row :assign :assign :dropped :assign/no-condition {:assign nil} :unsound)
   (row :assign :assign :reversed :assign/reversed {:assign (fn [{:keys [P Q E]}] (imp (rf/subst Q E) P))} :unsound)
   (row :assign :assign :wrong-assertion :assign/no-substitution (old :assign/no-substitution) :unsound)
   (row :assign :assign :wrong-assertion :assign/subst-pre {:assign (fn [{:keys [P Q E]}] (imp (rf/subst P E) Q))} :unsound)
   (row :assign :assign :wrong-assertion :assign/first-binding-only (old :assign/first-binding-only) :unsound)
   (row :assign :assign :wrong-assertion :assign/sequential-x-then-y (old :assign/sequential-x-then-y) :unsound)
   (row :assign :assign :wrong-assertion :assign/sequential-y-then-x (old :assign/sequential-y-then-x) :unsound)
   (row :assign :assign :hypothesis-dropped :assign/without-p {:assign (fn [{:keys [Q E]}] (imp true (rf/subst Q E)))}
        "Q[E] everywhere implies P => Q[E]")
   (row :seq :s1 :dropped :seq/s2-only {:s1 nil} :unsound)
   (row :seq :s1 :reversed :seq/s1-reversed {:s1 (fn [{:keys [P M]}] [M P])} :unsound)
   (row :seq :s1 :wrong-assertion :seq/s1-against-q (old :seq/s1-against-q) :unsound)
   (row :seq :s1 :wrong-assertion :seq/s1-from-m {:s1 (fn [{:keys [M]}] [M M])} :unsound)
   (row :seq :s1 :hypothesis-dropped :seq/s1-without-p {:s1 (fn [{:keys [M]}] [true M])} weaker-pre)
   (row :seq :s2 :dropped :seq/s1-only (old :seq/s1-only) :unsound)
   (row :seq :s2 :reversed :seq/s2-reversed {:s2 (fn [{:keys [M Q]}] [Q M])} :unsound)
   (row :seq :s2 :wrong-assertion :seq/s2-from-p (old :seq/s2-from-p) :unsound)
   (row :seq :s2 :wrong-assertion :seq/s2-to-m {:s2 (fn [{:keys [M]}] [M M])} :unsound)
   (row :seq :s2 :hypothesis-dropped :seq/s2-without-m {:s2 (fn [{:keys [Q]}] [true Q])} weaker-pre)
   (row :case :coverage :dropped :case/no-coverage (old :case/no-coverage) :unsound)
   (row :case :coverage :reversed :case/coverage-reversed (old :case/coverage-reversed) :unsound)
   (row :case :coverage :wrong-assertion :case/coverage-negated
        {:coverage (fn [{:keys [P Gs]}] (imp P [:not (apply rf/disjunction Gs)]))} :unsound)
   (row :case :coverage :hypothesis-dropped :case/coverage-without-p
        {:coverage (fn [{:keys [Gs]}] (imp true (apply rf/disjunction Gs)))} "some guard everywhere implies P => some guard")
   (row :case :branch :dropped :case/no-branch {:branch nil} :unsound)
   (row :case :branch :dropped :case/first-branch-only case-first-branch-only :unsound)
   (row :case :branch :reversed :case/branch-reversed {:branch (fn [{:keys [P Q G]}] [Q (cj P G)])} :unsound)
   (row :case :branch :wrong-assertion :case/branch-not-g {:branch (fn [{:keys [P Q G]}] [(cj P [:not G]) Q])} :unsound)
   (row :case :branch :wrong-assertion :case/branch-post-p {:branch (fn [{:keys [P G]}] [(cj P G) P])} :unsound)
   (row :case :branch :wrong-assertion :case/first-guard-everywhere (old :case/first-guard-everywhere) :unsound)
   (row :case :branch :hypothesis-dropped :case/branch-without-p {:branch (fn [{:keys [Q G]}] [G Q])} weaker-pre)
   (row :case :branch :hypothesis-dropped :case/branch-without-g {:branch (fn [{:keys [P Q]}] [P Q])} weaker-pre)])

(def matrix-call-weaken-strengthen
  [(row :call :pre :dropped :call/no-pre (old :call/no-pre) :unsound)
   (row :call :pre :reversed :call/pre-reversed {:pre (fn [{:keys [P pre-args]}] (imp pre-args P))} :unsound)
   (row :call :pre :wrong-assertion :call/pre-from-q {:pre (fn [{:keys [Q pre-args]}] (imp Q pre-args))} :unsound)
   (row :call :pre :hypothesis-dropped :call/pre-without-p {:pre (fn [{:keys [pre-args]}] (imp true pre-args))}
        "pre(op)[args] everywhere implies P => pre(op)[args]")
   (row :call :post :dropped :call/no-post {:post nil} :unsound)
   (row :call :post :reversed :call/post-reversed
        {:post (fn [{:keys [P-old post-old-args Q]}] (imp Q (cj P-old post-old-args)))} :unsound)
   (row :call :post :wrong-assertion :call/no-old-values (old :call/no-old-values) :unsound)
   (row :call :post :wrong-assertion :call/args-in-new-state (old :call/args-in-new-state) :unsound)
   (row :call :post :wrong-assertion :call/post-q-for-p
        {:post (fn [{:keys [Q post-old-args]}] (imp (cj Q post-old-args) Q))} :unsound)
   (row :call :post :hypothesis-dropped :call/post-op-implies-q-only (old :call/post-op-implies-q-only) :unsound)
   (row :call :post :hypothesis-dropped :call/post-without-op {:post (fn [{:keys [P-old Q]}] (imp P-old Q))}
        "P on the old state => Q implies the same with post(op) added to the left")
   (row :weaken :weaken :dropped :weaken/no-condition (old :weaken/no-condition) :unsound)
   (row :weaken :weaken :reversed :weaken/p'-implies-p (old :weaken/p'-implies-p) :unsound)
   (row :weaken :weaken :wrong-assertion :weaken/q-implies-p' {:weaken (fn [{:keys [Q P']}] (imp Q P'))} :unsound)
   (row :weaken :weaken :hypothesis-dropped :weaken/without-p {:weaken (fn [{:keys [P']}] (imp true P'))}
        "P' everywhere implies P => P'")
   (row :weaken :sub :dropped :weaken/no-sub {:sub nil} :unsound)
   (row :weaken :sub :reversed :weaken/sub-reversed {:sub (fn [{:keys [P' Q]}] [Q P'])} :unsound)
   (row :weaken :sub :wrong-assertion :weaken/sub-to-p' {:sub (fn [{:keys [P']}] [P' P'])} :unsound)
   (row :weaken :sub :hypothesis-dropped :weaken/sub-without-p' {:sub (fn [{:keys [Q]}] [true Q])} weaker-pre)
   (row :strengthen :strengthen :dropped :strengthen/no-condition (old :strengthen/no-condition) :unsound)
   (row :strengthen :strengthen :reversed :strengthen/q-implies-q' (old :strengthen/q-implies-q') :unsound)
   (row :strengthen :strengthen :wrong-assertion :strengthen/q'-implies-p
        {:strengthen (fn [{:keys [P Q']}] (imp Q' P))} :unsound)
   (row :strengthen :strengthen :hypothesis-dropped :strengthen/without-q' {:strengthen (fn [{:keys [Q]}] (imp true Q))}
        "Q everywhere implies Q' => Q")
   (row :strengthen :sub :dropped :strengthen/no-sub {:sub nil} :unsound)
   (row :strengthen :sub :reversed :strengthen/sub-reversed {:sub (fn [{:keys [P Q']}] [Q' P])} :unsound)
   (row :strengthen :sub :wrong-assertion :strengthen/sub-from-q' {:sub (fn [{:keys [Q']}] [Q' Q'])} :unsound)
   (row :strengthen :sub :hypothesis-dropped :strengthen/sub-without-p {:sub (fn [{:keys [Q']}] [true Q'])} weaker-pre)])

(def not-writable
  "(premise, kind) pairs of rule 6b that cannot be written, with the reason."
  (concat
   [{:rule :skip :premise :skip :kind :wrong-assertion
     :not-writable "P => Q names no I, G, midpoint or old state to put in the wrong place"}]
   (for [rule [:assign :call] kind kinds]
     {:rule rule :premise :frame :kind kind
      :not-writable (str "the frame is a refusal, not a soundness premise; pinned outside the matrix by"
                         " assign-outside-a-generated-frame-is-refused and"
                         " call-outside-a-generated-frame-is-refused")})))

(def matrix
  "Rule 6b and 6c: every row with its verdict; an :unsound row carries its
   witness triple when it has one, a :sound row its argument."
  (let [w (merge witnesses more-witnesses)]
    (mapv #(if-let [t (w (:name %))] (assoc % :witness t) %)
          (concat matrix-loop matrix-straight matrix-call-weaken-strengthen))))

(def premises
  "Every premise of every rule, as in `premise-builders` and `loop-premises`,
   with the frame of assign and call."
  (merge (update-vals premise-builders (comp set keys))
         {:loop (set (keys loop-premises))}
         {:assign #{:assign :frame} :call #{:pre :post :frame}}))

;; Rule 6d: loops whose body is not monotone, from a SECOND generator. It has
;; its own seed offset and its own sample count, so the first stream (`sample`
;; of `gen-case :loop`, seeds 0..299) and the kill table it gives do not move.
;; The first attempt added x := c - x to the one generator: 1 discharged case
;; under the real rule (20 required), and bound-at-exit and no-bound lost their
;; kills because the stream shifted.
;;
;; So every case is built to be dischargeable or to break one premise, not
;; hoped for: a shape fixes the invariant as a small set the body maps into
;; itself (or leaves on purpose), a guard that leaves it and a variant that
;; falls. Every shape reads and writes x only: a second variable multiplies the
;; states of every condition by 18 and the namespace time by about 15.

(defn- loop-triple [{:keys [pre post guard inv variant body]}]
  {:pre pre :post post :frame #{:x :y}
   :stmt [:loop {:guard guard :inv inv :variant variant :body [:assign body]}]})

(defn- two-points [k] [:or [:= x* (- k 1)] [:= x* (+ k 1)]])

(def ^:private sign-x
  "1 for x >= 0, -1 below, from min and max only."
  [:- [:* 2 [:min 1 [:max 0 [:+ x* 1]]]] 1])

(def ^:private abs-x [:max x* [:- 0 x*]])

(def nonmono-shapes
  "Shape -> (fn [k j] triple), k in `small`, j in 0..2. The body of every
   shape is a reflection about k or about 0. `real`: the real loop rule
   discharges it. `kills X`: every premise holds but the one row X states
   wrongly, so X discharges a case whose run breaks."
  {;; real: from k + 1 one reflection to k - 1, where the guard fails.
   :reflect-once (fn [k _] (loop-triple {:pre [:= x* (+ k 1)] :post [:= x* (- k 1)] :guard [:> x* k]
                                         :inv (two-points k) :variant [:- x* k]
                                         :body {:x [:- (* 2 k) x*]}}))
   ;; real: P is the whole two-point invariant; the variant is offset by j.
   :reflect-closed (fn [k j] (loop-triple {:pre (two-points k) :post (two-points k) :guard [:> x* k]
                                           :inv (two-points k) :variant [:- x* (- k j)]
                                           :body {:x [:- (* 2 k) x*]}}))
   ;; real: I is true; from k + 1 + j one reflection lands below k.
   :reflect-true (fn [k j] (loop-triple {:pre [:= x* (+ k 1 j)] :post [:<= x* k] :guard [:> x* k]
                                         :inv true :variant [:- x* k]
                                         :body {:x [:- (* 2 k) x*]}}))
   ;; real: x := -(x - sign x), a damped oscillation around 0; |x| falls by 1.
   :damped (fn [k j] (let [a (abs k)]
                       (loop-triple {:pre [:= x* ([a (- a) 0] j)] :post [:= x* 0]
                                     :guard [:not [:= x* 0]]
                                     :inv [:and [:>= x* (- a)] [:<= x* a]] :variant abs-x
                                     :body {:x [:- 0 [:+ [:max [:- x* 1] 0] [:min [:+ x* 1] 0]]]}})))
   ;; real, vacuous: P and I are empty. The only loop the inv-reversed row
   ;; ({I} S {I and G}) discharges in numbers, since every body here leaves
   ;; the guard's side.
   :vacuous (fn [k _] (loop-triple {:pre [:and [:> x* k] [:< x* k]] :post [:= x* k] :guard [:> x* k]
                                    :inv [:and [:> x* k] [:< x* k]] :variant [:- x* k]
                                    :body {:x [:- (* 2 k) x*]}}))
   ;; kills dec-p-for-i: V = x - k + 1 falls 2 -> 0 from P = k + 1 and rises
   ;; 0 -> 2 from k - 1, the other point of I. The run swaps forever.
   :oscillate (fn [k _] (loop-triple {:pre [:= x* (+ k 1)] :post true :guard [:not [:= x* k]]
                                      :inv (two-points k) :variant [:+ [:- x* k] 1]
                                      :body {:x [:- (* 2 k) x*]}}))
   ;; kills inv-post-q: {I and G} S {Q} holds (from x > k the reflection lands
   ;; below k), {I and G} S {I} does not. The run swaps forever.
   :mirror-q (fn [k j] (loop-triple {:pre [:= x* (+ k 1 (mod j 2))] :post [:<= x* (- k 1)]
                                     :guard [:not [:= x* k]] :inv [:>= x* (+ k 1)] :variant [:- x* k]
                                     :body {:x [:- (* 2 k) x*]}}))
   ;; kills the bound rows (bound-p, no-bound, bound-at-exit, bound-reversed):
   ;; x := -(x + sign x) escapes 0, 1, -2, 3, ...; V = j - |x| falls each step
   ;; and goes negative, so only a bound premise over I and G stops it.
   :escape (fn [_ j] (loop-triple {:pre [:= x* 0] :post true :guard true :inv true
                                   :variant [:- j abs-x] :body {:x [:- 0 [:+ x* sign-x]]}}))})

(def nonmono-shape-names (vec (sort (keys nonmono-shapes))))

(def ^:private gen-x-pred
  (gen/frequency [[3 gen-x-atom] [1 (gen/let [a gen-x-atom b gen-x-atom] [:and a b])]
                  [1 (gen/return true)]]))

(def gen-nonmono-case
  "A case of a uniformly drawn shape; one in five replaces one part (P, Q, G,
   I or V) with a random one, so the family is not discharged by construction."
  (gen/let [shape (gen/elements nonmono-shape-names) k (gen/elements small) j (gen/elements [0 1 2])
            noise (gen/frequency [[4 (gen/return nil)]
                                  [1 (gen/tuple (gen/elements [:pre :post :guard :inv :variant])
                                                gen-x-pred (gen/elements small))]])]
    (let [t ((nonmono-shapes shape) k j)
          t (if-let [[part p c] noise]
              (case part
                (:pre :post) (assoc t part p)
                :guard (assoc-in t [:stmt 1 :guard] p)
                :inv (assoc-in t [:stmt 1 :inv] p)
                :variant (assoc-in t [:stmt 1 :variant] [:- x* c]))
              t)]
      {:triple t :loop? true :shape shape :noise (first noise)})))

(def nonmono-seed
  "The second generator's seed offset: case i is seed 300000 + i, apart from
   the first stream (0..299) and the new forms (100000, 200000)."
  300000)

(def nonmono-samples
  "The second generator's own sample count."
  120)

(def nonmono-margin
  "Item 9: the constants the bounded check on `wide` is exact for (see `wide`)."
  [-5 6])

(defn sample-nonmono [i]
  (assoc (gen/generate gen-nonmono-case 20 (+ nonmono-seed i)) :run i))

(def nonmono-rows
  "The matrix rows the second generator is measured on: the bound and dec and
   inv rows it is built to kill, and the four :sound rows whose inclusion the
   first stream checks on 0 to 2 cases (item 6)."
  {:loop/bound-p :kills :loop/no-bound :kills :loop/bound-at-exit :kills
   :loop/bound-reversed :kills :loop/dec-p-for-i :kills :loop/inv-post-q :kills
   :loop/init-without-p :inclusion :loop/inv-reversed :inclusion
   :loop/inv-without-g :inclusion :loop/exit-without-not-g :inclusion})

(defn- pad
  "`x` as a string, padded with spaces to `n` (left-aligned when `n` < 0):
   the table's columns, without `format`, which ClojureScript lacks."
  [n x]
  (let [s (str x) fill (apply str (repeat (- (abs n) (count s)) " "))]
    (if (neg? n) (str s fill) (str fill s))))

(defn- stats-on
  "Row `r` on `cases`: how many its wrong rule discharges, the runs of those
   that break, and for a :sound row the runs the real rule does not discharge."
  [{:keys [rule wrong verdict]} cases]
  (let [rules (assoc rf/rules rule wrong)
        disc (filterv #(discharged? % (rf/side-conditions (:triple %) (assoc % :rules rules))) cases)]
    {:discharged (count disc)
     :broken (vec (keep #(when (violation %) (:run %)) disc))
     :not-real (when (= :sound verdict)
                 (vec (keep #(when-not (discharged? % (rf/side-conditions (:triple %) %)) (:run %))
                            disc)))}))

(defn matrix-table
  "Per row: verdict, discharged count, broken-sample count and first broken
   run on the first stream, the witness's facts, the inclusion count of a
   :sound row, and for `nonmono-rows` the same counts on the second generator."
  [samples]
  (let [nonmono (mapv sample-nonmono (range nonmono-samples))]
    (vec (for [{:keys [name rule verdict witness] :as r} matrix
               :let [{:keys [discharged broken not-real]}
                     (stats-on r (map #(assoc (sample gen-case rule %) :run %) (range samples)))
                     facts (when witness (witness-facts [rule (:wrong r)] witness))
                     nm (when (nonmono-rows name) (stats-on r nonmono))]]
           {:row name :verdict verdict :discharged discharged :broken (count broken)
            :first-broken (first broken)
            :witness (if witness (witness? facts) :none) :witness-facts facts
            :not-real (some-> not-real count)
            :nonmono (when nm (-> nm (update :broken count) (update :not-real #(some-> % count))))}))))

(deftest kill-matrix
  (let [table (matrix-table 300)
        by-row (into {} (map (juxt :row identity)) table)]
    (testing "(a) every premise of every rule has an entry for every kind"
      (is (empty? (for [[r ps] premises p ps k kinds
                        :when (not-any? #(= [r p k] [(:rule %) (:premise %) (:kind %)])
                                        (concat matrix not-writable))]
                    [r p k])))
      (is (= (count matrix) (count (set (map :name matrix)))))
      (is (every? (set (map :name matrix)) (keys wrong-rules)) "the 31 rows at 0f2e756"))
    (testing "(b) every :unsound row: 3 broken samples of 300, or a witness"
      (doseq [{:keys [row verdict broken witness]} table :when (= :unsound verdict)]
        (is (or (<= 3 broken) (true? witness)) (str row))))
    (testing "(c) every :sound row: discharged implies discharged by the real rule, no broken run"
      (doseq [{:keys [row verdict broken not-real]} table :when (= :sound verdict)]
        (is (= [0 0] [not-real broken]) (str row))))
    (testing "every witness passes its three checks"
      (doseq [{:keys [row witness]} table :when (not= :none witness)]
        (is (true? witness) (str row))))
    (testing "the witnesses refute at the premise their row states wrongly (folded in from
              review-r3-wrong-rules-are-unsound and thin-rows-have-witnesses, item 8)"
      (is (= witness-refutations
             (into {} (for [k (keys witness-refutations)]
                        [k (select-keys (:witness-facts (by-row k)) [:refuted :violation])])))))
    (testing "the first stream is the one at cc038ca: every row of the kill list is broken by
              a discharged case, at the same run as before (folded in from
              kill-check-every-wrong-rule-is-caught)"
      (let [kills (into (sorted-map) (for [k (keys wrong-rules)] [k (:first-broken (by-row k))]))]
        (println "kill table {wrong-rule first-broken-run}:" kills)
        (is (= first-stream-kills kills))
        (is (every? some? (vals kills)))))
    (testing "(e) item 3: bound-p, dec-p-for-i and inv-post-q survive the first stream; the
              second generator kills each on at least 3 cases, and the witness stays"
      (doseq [k [:loop/bound-p :loop/dec-p-for-i :loop/inv-post-q]
              :let [{:keys [broken witness nonmono]} (by-row k)]]
        (is (= [0 true] [broken witness]) (str k " survives the first stream, its witness kills it"))
        (is (<= 3 (:broken nonmono)) (str k " is killed by the second generator"))))
    (testing "(f) the second generator kills every row it is built for, on at least 3 cases"
      (doseq [[k aim] nonmono-rows :when (= :kills aim)]
        (is (<= 3 (get-in by-row [k :nonmono :broken])) (str k))))
    (testing "(g) item 6: the four thin :sound rows are checked for inclusion on at least 10
              cases of the second generator"
      (doseq [[k aim] nonmono-rows :when (= :inclusion aim)
              :let [{:keys [discharged broken not-real]} (:nonmono (by-row k))]]
        (is (<= 10 discharged) (str k))
        (is (= [0 0] [not-real broken]) (str k))))
    (println "(d) kill matrix: row verdict discharged broken-samples witness | second generator:"
             "discharged broken not-real")
    (doseq [{:keys [row verdict discharged broken witness nonmono]} table]
      (println (str "  " (pad -34 row) " " (pad -8 (clojure.core/name verdict)) " " (pad 4 discharged)
                    " " (pad 4 broken) " " (pad -3 (if (true? witness) "yes" "no"))
                    (if-let [{d :discharged b :broken n :not-real} nonmono]
                      (str " | " (pad 4 d) " " (pad 4 b) " " (if n n "-"))
                      ""))))
    (is (= 96 (count by-row)))))

(deftest the-second-generator-is-dischargeable-and-sound
  (let [cases (mapv sample-nonmono (range nonmono-samples))
        disc (filterv #(discharged? % (rf/side-conditions (:triple %) %)) cases)
        [lo hi] nonmono-margin]
    (println "second generator: samples" nonmono-samples "discharged" (count disc)
             "iterating and changing" (count (filter #(and (iterates? %) (changes-state? %)) disc))
             "by shape" (into (sorted-map) (frequencies (map :shape disc))))
    (testing "rule 6d, item 2: at least 20 discharged cases under the real rule that change
              the state and iterate; none broken"
      (is (<= minimum (count (filter #(and (iterates? %) (changes-state? %)) disc))))
      (is (empty? (keep violation disc))))
    (testing "every shape is drawn, and its body is not monotone: some discharged run moves
              x both up and down"
      (is (= (set nonmono-shape-names) (set (map :shape cases))))
      (is (some (fn [{{[_ {:keys [body]}] :stmt} :triple}]
                  (let [step #(rf/run body {:x %})]
                    (and (< (:x (step 2)) 2) (> (:x (step -2)) -2))))
                disc)))
    (testing "item 9: every constant stays inside the domain margin, and each discharged case
              stays discharged on a domain more than twice as wide"
      (is (every? #(<= lo % hi) (mapcat case-constants cases)))
      (let [wider (fn [x] (if (= "refine" (namespace x)) (range -25 26) (range -20 21)))]
        (is (every? (fn [k] (every? #(nil? (counterexample* (:expression %) wider))
                                    (rf/side-conditions (:triple k) k)))
                    disc))))))

(deftest the-bounded-check-is-a-tested-stamp-not-a-proof
  (testing "item 9, a stated limit: `discharged` is a check on a bounded domain, exact only
            while every constant stays inside the margin of `wide`. A triple with a
            constant outside it (9) is discharged by the REAL rule on -8..9, its run does
            not terminate, and on -40..40 it is refuted at the bound premise. A discharged
            case is evidence of the :tested kind, never :proven."
    (let [t {:pre [:= x* 0] :post true :frame #{:x :y}
             :stmt [:loop {:guard true :inv [:>= x* 0] :variant [:- 9 x*]
                           :body [:assign {:x [:+ x* 1]}]}]}
          kase {:triple t :loop? true}
          on (fn [xs] (fn [x] (if (= "refine" (namespace x)) snapshot-range xs)))]
      (is (some #(< 6 %) (case-constants kase)) "the constant 9 is past the margin")
      (is (discharged? kase (rf/side-conditions t)) "discharged on wide = -8..9")
      (is (= :out-of-fuel (rf/fault (:to (violation kase)))) "yet no run from P ends")
      (is (= [{:id :refine/s.bound :state {:x 10}}]
             (keep (fn [{:keys [id expression]}]
                     (when-let [s (counterexample* expression (on (range -40 41)))]
                       {:id id :state s}))
                   (rf/side-conditions t)))
          "refuted at :bound once the domain passes 9"))))

;; Frame refusals, outside the kill matrix (amendment 2): the frame is not a
;; soundness premise. A statement that writes a variable the triple's frame does
;; not name is refused, naming exactly the variables outside it.

(def ^:private gen-frame-case
  "Written variables W (1 to 3 of x, y, z) and a frame that misses at least one
   of them, plus variables W does not name."
  (gen/let [w (gen/fmap set (gen/not-empty (gen/vector (gen/elements [:x :y :z]) 1 3)))
            keep-n (gen/choose 0 (dec (count w)))
            extra (gen/fmap set (gen/vector (gen/elements [:a :b]) 0 2))
            order (gen/shuffle (sort w))]
    {:written w :frame (into extra (take keep-n order))}))

(defn- frame-cases [seed] (map #(gen/generate gen-frame-case 10 (+ seed %)) (range 40)))

(deftest assign-outside-a-generated-frame-is-refused
  (doseq [{:keys [written frame]} (frame-cases 400000)
          :let [t {:pre true :post true :frame frame :stmt [:assign (zipmap written (repeat 1))]}]]
    (testing (pr-str [written frame])
      (is (= [{:id :refine/s.frame :refusal {:reason :outside-frame :vars (apply disj written frame)}}]
             (map #(select-keys % [:id :refusal]) (filter :refusal (rf/side-conditions t)))))
      (is (not (rf/complete? t)))
      (is (empty? (filter :refusal (rf/side-conditions (update t :frame into written))))
          "the same statement with the frame grown to cover W is not refused"))))

(deftest call-outside-a-generated-frame-is-refused
  (doseq [{:keys [written frame]} (frame-cases 500000)
          :let [c {:params [:n] :pre true :frame written :effect (zipmap written (repeat (var* :n)))
                   :post (apply rf/conjunction (map #(vector := (var* %) (var* :n)) (sort written)))}
                opts {:contracts {:op c}}
                t {:pre true :post true :frame frame :stmt [:call :op {:n 1}]}]]
    (testing (pr-str [written frame])
      (is (= [{:id :refine/s.frame :refusal {:reason :outside-frame :vars (apply disj written frame)}}]
             (map #(select-keys % [:id :refusal]) (filter :refusal (rf/side-conditions t opts)))))
      (is (not (rf/complete? t opts)))
      (is (empty? (filter :refusal (rf/side-conditions (update t :frame into written) opts)))
          "the same call with the frame grown to cover the op's frame is not refused"))))

;; ---------------------------------------------- result variable, call :into

(def ret* (var* rf/ret-var))

(def add1
  "ret := n + 1; no state changes."
  {:params [:n] :pre true :post [:= ret* [:+ (var* :n) 1]] :frame #{} :result [:+ (var* :n) 1]})

(def bump
  "x := x + n, returning the new x."
  {:params [:n] :pre [:>= (var* :n) 0] :frame #{:x} :effect {:x [:+ x* (var* :n)]}
   :result [:+ x* (var* :n)]
   :post [:and [:= x* [:+ (var* :old/x) (var* :n)]] [:= ret* [:+ (var* :old/x) (var* :n)]]]})

(def ret-contracts {:contracts {:add1 add1 :bump bump :inc-by inc-by}})

(deftest the-result-variable-is-owned-by-the-rules
  (testing "Q may name the result when the triple has one: Q[ret := result]"
    (let [t {:pre [:= x* 0] :post [:= ret* 1] :frame #{:x} :result x*
             :stmt [:assign {:x [:+ x* 1]}]}]
      (is (= [[:implies [:= x* 0] [:= [:+ x* 1] 1]]] (map :expression (rf/side-conditions t))))
      (is (empty? (refuted t)))
      (is (= [{:id :refine/s.assign :state {:x 0}}] (refuted (assoc t :result [:+ x* 1]))))))
  (testing "capture attempts are refused as data, one per position"
    (let [ok {:pre true :post true :frame #{:x :y} :stmt [:skip]}]
      (doseq [[where t] {:post-without-result (assoc ok :post [:= ret* 0])
                         :pre (assoc ok :pre [:= ret* 0] :result x*)
                         :frame (assoc ok :frame #{:x rf/ret-var})
                         :result (assoc ok :result ret*)
                         :assign-target (assoc ok :stmt [:assign {rf/ret-var 1}])
                         :assign-value (assoc ok :stmt [:assign {:x ret*}] :result x*)
                         :call-argument (assoc ok :stmt [:call :add1 {:n ret*} :into :y])
                         :into-target (assoc ok :stmt [:call :add1 {:n 1} :into rf/ret-var])
                         :guard (assoc ok :stmt [:case [[:= ret* 0] [:skip]]] :result x*)
                         :midpoint (assoc ok :stmt [:seq [:skip] [:= ret* 0] [:skip]])
                         :invariant (assoc ok :stmt [:loop {:guard false :inv [:= ret* 0]
                                                            :variant 0 :body [:skip]}])
                         :weaken (assoc ok :stmt [:weaken [:= ret* 0] [:skip]])}]
        (is (= [{:reason :reserved-name :vars #{rf/ret-var}}] (refusals t ret-contracts))
            (str where))))
    (let [t {:pre true :post true :frame #{:x :y} :stmt [:call :c {:n 1}]}
          c (fn [k e] {:contracts {:c (assoc inc-by k e)}})]
      (doseq [[where opts] {:contract-pre (c :pre [:= ret* 0])
                            :contract-effect (c :effect {:x ret*})
                            :contract-result (c :result ret*)}]
        (is (= [{:reason :reserved-name :op :c :vars #{rf/ret-var}}] (refusals t opts))
            (str where))))))

(def into-triple
  {:pre [:>= x* 0] :post [:and [:= y* x*] [:>= x* 1]] :frame #{:x :y}
   :stmt [:call :bump {:n 1} :into :y]})

(deftest call-into-binds-the-result
  (testing "post(op) speaks of ret; the rule substitutes it to y, y gets its old value"
    (is (= [[:implies [:>= x* 0] [:>= 1 0]]
            [:implies [:and [:>= (var* :old/x) 0]
                       [:and [:= x* [:+ (var* :old/x) 1]] [:= y* [:+ (var* :old/x) 1]]]]
             (:post into-triple)]]
           (map :expression (rf/side-conditions into-triple ret-contracts))))
    (is (empty? (refuted into-triple ret-contracts)))
    (is (= {:x 3 :y 3} (rf/run (:stmt into-triple) {:x 2 :y 0} ret-contracts))))
  (testing "a pure op: x := n + 1 through :into, other variables untouched"
    (let [t {:pre [:= y* 2] :post [:and [:= x* 3] [:= y* 2]] :frame #{:x}
             :stmt [:call :add1 {:n y*} :into :x]}]
      (is (empty? (refuted t ret-contracts)))
      (is (rf/complete? t ret-contracts))
      (is (= {:x 3 :y 2} (rf/run (:stmt t) {:x 9 :y 2} ret-contracts)))))
  (testing "the old form is unchanged"
    (is (= (rf/side-conditions call-triple contracts)
           (rf/side-conditions call-triple ret-contracts))))
  (testing "refused as data"
    (is (= [{:reason :outside-frame :vars #{:y}}]
           (refusals (assoc into-triple :frame #{:x}) ret-contracts)) "into a variable outside the frame")
    (is (= [{:reason :into-op-frame :op :bump :var :x}]
           (refusals (assoc-in into-triple [:stmt 4] :x) ret-contracts)))
    (is (= [{:reason :result-not-bound :op :bump}]
           (refusals (update into-triple :stmt subvec 0 3) ret-contracts)))
    (is (= [{:reason :op-has-no-result :op :inc-by}]
           (refusals (assoc into-triple :stmt [:call :inc-by {:n 1} :into :y]) ret-contracts)))
    (is (= [{:reason :reserved-name :vars #{rf/ret-var}}]
           (refusals (assoc into-triple :post [:= ret* 0] :result y*
                            :stmt [:call :add1 {:n ret*} :into :y]) ret-contracts))
        "an argument that names the caller's result")))

(def old-name-contracts
  "Ops whose written variables include both :x and :a/x, which once had the one
   old name :old/x."
  {:contracts
   {:setax {:params [:n] :pre true :frame #{:a/x} :effect {:a/x (var* :n)} :result 1
            :post [:and [:= (var* :a/x) (var* :n)] [:= ret* 1]]}
    :setx {:params [:n] :pre true :frame #{:x} :effect {:x (var* :n)} :result 1
           :post [:and [:= x* (var* :n)] [:= ret* 1]]}
    :set2 {:params [:n] :pre true :frame #{:x :a/x} :effect {:x 1 :a/x (var* :n)}
           :post [:and [:= (var* :a/x) (var* :n)] [:= x* 1]]}}})

(def old-name-triples
  "Each was accepted before the refusal, and its only P-state runs to a state
   where Q is false."
  {:setax {:triple {:pre [:and [:= x* 0] [:= (var* :a/x) 5]] :post [:= x* 2] :frame #{:x :a/x}
                    :stmt [:call :setax {:n 7} :into :x]}
           :from {:x 0 :a/x 5} :to {:x 1 :a/x 7}}
   :setx {:triple {:pre [:and [:= x* 5] [:= (var* :a/x) 0]] :post [:= (var* :a/x) 2]
                   :frame #{:x :a/x} :stmt [:call :setx {:n 7} :into :a/x]}
          :from {:x 5 :a/x 0} :to {:x 7 :a/x 1}}
   :set2 {:triple {:pre [:and [:= x* 0] [:= (var* :a/x) 5]] :post [:= x* 2] :frame #{:x :a/x}
                   :stmt [:call :set2 {:n 7}]}
          :from {:x 0 :a/x 5} :to {:x 1 :a/x 7}}})

(deftest written-variables-never-share-an-old-name
  (testing "the :into target against the op's frame, both ways, and the plain call's own frame"
    (doseq [[op {:keys [triple from to]}] old-name-triples
            :let [refuted-ids (fn [t]
                                (set (keep (fn [{:keys [id expression]}]
                                             (when (rf/counterexample expression [0 1 2 5 7]) id))
                                           (rf/side-conditions t old-name-contracts))))]]
      (testing (str op)
        (is (= to (rf/run (:stmt triple) from old-name-contracts)) "the run really breaks Q")
        (is (empty? (refusals triple old-name-contracts)))
        (is (= #{:refine/s.post} (refuted-ids triple)) "and so does the condition")
        (is (= #{} (refuted-ids (assoc triple :post [:and [:= x* (:x to)]
                                                     [:= (var* :a/x) (:a/x to)]])))
            "a true Q is not refused for the names"))))
  (testing "distinct names are not refused"
    (is (empty? (refusals {:pre [:= (var* :a/y) 5] :post [:= x* 1] :frame #{:x :a/y}
                           :stmt [:call :setx {:n 7} :into :a/y]}
                          old-name-contracts)))))

(deftest into-needs-a-result-to-run
  (testing "review r1 fix 2: a post naming ret is no :result; the run would fault"
    (let [nr {:params [:n] :pre true :frame #{} :post [:= ret* [:+ (var* :n) 1]]}
          t {:pre [:= x* 0] :post [:= x* 2] :frame #{:x} :stmt [:call :nr {:n 1} :into :x]}]
      (is (= {:refine/fault :no-result} (rf/run (:stmt t) {:x 0} {:contracts {:nr nr}})))
      (is (= [{:reason :op-has-no-result :op :nr}] (refusals t {:contracts {:nr nr}})))
      (is (not (rf/complete? t {:contracts {:nr nr}})))
      (testing "with a :result the same triple is stated, holds and runs"
        (let [opts {:contracts {:nr (assoc nr :result [:+ (var* :n) 1])}}]
          (is (rf/complete? t opts))
          (is (empty? (refuted t opts)))
          (is (= {:x 2} (rf/run (:stmt t) {:x 0} opts)))
          (is (seq (refuted (assoc t :post [:= x* 3]) opts)) "a wrong Q is still refuted")))
      (testing "without :into it is refused as :result-not-bound"
        (is (= [{:reason :result-not-bound :op :nr}]
               (refusals (assoc t :stmt [:call :nr {:n 1}]) {:contracts {:nr nr}})))))))

(deftest cond-becomes-a-case
  (let [g1 [:> x* 0] g2 [:> y* 0] s1 [:assign {:x 1}] s2 [:assign {:x 2}] s3 [:assign {:x 3}]]
    ;; The connectives take any argument count (expr reads [:and x] as x and
    ;; [:or] as false), so a guard of one clause is stated as it is built.
    (is (= [:case [[:and g1] s1] [[:and [:not g1] g2] s2] [[:not [:or g1 g2]] s3]]
           (rf/cond->case [[g1 s1] [g2 s2] [:else s3]])))
    (is (= [:case [[:and g1] s1] [[:and [:not g1] g2] s2]] (rf/cond->case [[g1 s1] [g2 s2]])))
    (is (= [:case [[:not [:or]] s1]] (rf/cond->case [[:else s1]])))
    (is (= {:refine/refusal :empty-cond} (rf/cond->case [])))
    (is (= {:refine/refusal :else-not-last} (rf/cond->case [[:else s1] [g1 s2]])))
    (testing "coverage with :else is a tautology: it holds whatever P is"
      (is (nil? (rf/counterexample
                 (:expression (first (rf/side-conditions
                                      {:pre true :post true :frame #{:x}
                                       :stmt (rf/cond->case [[g1 s1] [g2 s2] [:else s3]])})))
                 small))))
    (testing "run agrees with clojure cond on every state"
      (doseq [x small y small]
        (is (= {:x (cond (> x 0) 1 (> y 0) 2 :else 3) :y y}
               (rf/run (rf/cond->case [[g1 s1] [g2 s2] [:else s3]]) {:x x :y y})))))))

;; ------------------------------------------------------- the premises table
;; `rule-premises` is documentation-as-data, for the lockstep parity check of
;; [CBC-RULES-PROOF-ANSATZ]. A table that drifts from the rules is worse than
;; none, so `premise-problems` holds the two together row by row and
;; `rule-premises-drifts-are-caught` shows twenty-five drifts of the table being
;; caught: every rule is in the table, the rule states exactly the premises the
;; table lists, and for each row its relation, its name, its antecedent and its
;; consequent are exactly what the rule emits. Rows are paired with the stated
;; conditions by `:position` -- the child index, `:inv`/`:dec` for a loop
;; sub-triple, one row per case branch -- never by their order in the vector;
;; `rule-premises-in-another-vector-order-match` shows correct rows in reversed
;; vector order passing. A `:sub` row's name is `sub-premise-name` of the rule
;; tag and the ordinal of the row's `:position` among the rule's sub-triple
;; positions, in the order the rule states them; a `:position` is on a `:sub`
;; row and nowhere else. A `:note` is a string and is allowed on a `:sub` row
;; as on an `:implies` row (`rule-premises-a-note-is-accepted-on-a-sub-row-and-on-an-implies-row`). A sub-triple's child is a
;; `[:skip]`: its post is stated literally and is comparable. The `:child`
;; problem guards that fixture, not the table.
;;
;; The part vocabulary is closed: an expression no part names is `[:unnamed e]`
;; and matches no row. `:formula` is not a wildcard.

(def ^:private row-required #{:premise :relation :antecedent :consequent})
(def ^:private row-fields (conj row-required :note))
(def ^:private sub-row-fields (conj row-fields :position))
(def ^:private sub-row-required (conj row-required :position))

(def ^:private P' [:>= x* 9])
(def ^:private Q' [:<= x* 9])

(def ^:private rule-triples
  "Rule tag -> a triple whose statement exercises the rule, with P, Q, the
   guard, the midpoint and the invariant fixed as bare symbols (`:p`, `:q`,
   `:m`, `:i`, `:g`), which keeps a premise's parts apart and keeps a part that
   crosses a child rule (`:assign` substitutes into its post, `:skip` does not)
   literal. Every sub-triple child is a `[:skip]`."
  {:hole   {:pre true :post true :frame #{:x} :stmt [:hole :h1]}
   :skip   {:pre :p :post :q :frame #{:x} :stmt [:skip]}
   :assign {:pre :p :post :q :frame #{:x} :stmt [:assign {:x [:+ x* 1]}]}
   :seq    {:pre :p :post :q :frame #{:x} :stmt [:seq [:skip] :m [:skip]]}
   :case   {:pre :p :post :q :frame #{:x}
            :stmt [:case [[:> x* 0] [:skip]] [[:> x* 1] [:skip]]]}
   :loop   {:pre :p :post :q :frame #{:x}
            :stmt [:loop {:guard [:< x* 0] :inv :i :variant x* :body [:skip]}]}
   :call   {:pre :p :post :q :frame #{:x} :stmt [:call :inc-by {:n 1}]}
   :weaken {:pre :p :post :q :frame #{:x} :stmt [:weaken P' [:skip]]}
   :strengthen {:pre :p :post :q :frame #{:x} :stmt [:strengthen Q' [:skip]]}})

(def ^:private premise-contracts
  "One operation, `:inc-by`, which the `:call` fixture calls. Its pre and
   post are bare symbols: they survive the substitution of the actuals and name
   a part."
  {:inc-by {:params [:n] :pre :pre-of-op :post :post-of-op :frame #{}}})

(defn- premise-roles
  "The table's part vocabulary for `tag`: P, Q, G, I, V, v0, P', Q', the
   midpoint and the op's pre and post."
  [tag]
  (let [{:keys [pre stmt]} (get rule-triples tag)
        base {:P pre :Q (rf/post-of (get rule-triples tag)) :P' P' :Q' Q'
              :M :m :op-pre :pre-of-op :op-post :post-of-op}]
    (if (= :loop (first stmt))
      (let [{:keys [guard inv variant]} (second stmt)]
        (assoc base :G guard :I inv :V variant :v0 [:var (rf/variant-var [])]))
      base)))

(defn- premise-roles-for
  "`premise-roles` with `:G` bound to the guard of the case branch at
   `position`, since a branch premise is stated over its own guard."
  [tag position]
  (assoc (premise-roles tag)
         :G (first (nth (:stmt (get rule-triples tag)) position))))

(defn- premise-parts
  "The table's part names `e` is made of, in order. The composed parts (a
   negated guard, a guard disjunction) are recognised before the plain pieces;
   an `:and` is walked; an expression no part names is `[:unnamed e]`."
  [roles e]
  (let [g (:G roles) V (:V roles) v0 (:v0 roles)]
    (cond
      (and (vector? e) (= :not (first e)) (= g (second e))) [:not-G]
      (and (some? g) (= e g)) [:G]
      (and (vector? e) (= :or (first e))) [:guard-disjunction]
      (and (some? (:I roles)) (= e (:I roles))) [:I]
      (and (some? (:Q roles)) (= e (:Q roles))) [:Q]
      (and (some? (:Q' roles)) (= e (:Q' roles))) [:Q']
      (and (some? (:P' roles)) (= e (:P' roles))) [:P']
      (and (some? (:P roles)) (= e (:P roles))) [:P]
      (and (some? V) (= e [:= V v0])) [:V-equals-v0]
      (and (some? V) (= e [:< V v0])) [:variant-below-v0]
      (and (some? V) (= e [:>= V 0])) [:variant-non-negative]
      (and (vector? e) (= :and (first e)))
      (vec (mapcat #(premise-parts roles %) (rest e)))
      :else
      (or (some (fn [[k v]] (when (= e v) [k])) (dissoc roles :G))
          [:unnamed e]))))

(defn- part-set [roles e] (set (premise-parts roles e)))

(defn- premise-name
  "The name a condition is stated under: its id's last segment. For an
   implication that is its own kind (`:init`, `:exit`, `:bound`, `:pre`,
   `:post`, `:weaken`); for a sub-triple it is the child rule's tag."
  [{:keys [id]}]
  (keyword (re-find #"[^.]+$" (name id))))

(defn- witness-path
  "The path of the condition that states `premise`: the child at `:position`
   (a branch index, or `:inv`/`:dec`; the rule conj's the position onto the
   path it was given), or `[]` for the rule's own whole-statement premise."
  [premise]
  (let [p (:position premise)]
    (if (some? p) [p] [])))

(defn- child-path
  "The path of the child statement a `:sub` premise recurses into."
  [premise]
  (let [p (:position premise)]
    (cond (int? p) [p]
          (some? p) [:body]
          :else [])))

(defn- child-tag
  "The tag of the child statement a `:sub` premise recurses into."
  [triple premise]
  (first (:stmt (first (filter #(= (child-path premise) (:path %))
                               (rf/statements-with-paths triple))))))

(defn- stated-at
  "The condition stating `premise`, and the names the rule states at its path.
   A row that carries a `:position` is found at that position, where the child
   rule states its own first condition; any other row is found by its name."
  [premise stated]
  (let [at-path (filter #(= (witness-path premise) (:path %)) stated)]
    [(if (some? (:position premise))
       (first at-path)
       (first (filter #(= (:premise premise) (premise-name %)) at-path)))
     (mapv premise-name at-path)]))

(defn- sub-premise-name
  "The name of sub-triple number `i` of `tag`, counting the rule's sub-triples
   in the order it states them: `:sub-1`/`:sub-2` on `:seq`,
   `:branch-1`/`:branch-2` on `:case`, `:inv` then `:dec` on `:loop`, `:sub` on
   `:weaken` and `:strengthen`."
  [tag i]
  (case tag
    :seq (keyword (str "sub-" i))
    :case (keyword (str "branch-" i))
    :loop (if (= 1 i) :inv :dec)
    :sub))

(defn- sub-positions
  "The positions of the rule's sub-triples, in the order the rule states them:
   the first path segment of each `stated` condition that has one, distinct."
  [stated]
  (vec (distinct (keep #(first (:path %)) stated))))

(defn- sub-ordinal
  "The ordinal of `row`'s sub-triple among the rule's sub-triples: 1 + the
   index of the row's `:position` in `positions`. Nil when the row has no
   `:position` or the rule states no sub-triple there."
  [positions row]
  (when (contains? row :position)
    (first (keep-indexed (fn [i p] (when (= p (:position row)) (inc i))) positions))))

(defn- row-problems
  "What is wrong with `row` of `tag` -- sub-triple number `n` of the tag --
   given the conditions the rule `stated` and the ones already paired. Empty
   when the row is what the rule emits. The `:child` problem is a guard on the
   `rule-triples` fixture, not on the table."
  [tag n row triple stated seen]
  (let [path (witness-path row)
        [w at-path] (stated-at row stated)
        sub? (some? (:position row))
        roles (if (and (= :case tag) (int? (:position row)))
                (premise-roles-for tag (:position row))
                (premise-roles tag))]
    (cond
      (some #{w} seen) [{:problem :duplicate :tag tag :premise (:premise row) :path path}]
      (nil? w) [{:problem :missing :tag tag :premise (:premise row) :path path
                 :stated at-path}]
      (:refusal w) [{:problem :refused :tag tag :premise (:premise row)
                     :refusal (:refusal w)}]
      :else
      (cond-> []
        (not= sub? (= :sub (:relation row)))
        (conj {:problem :relation :tag tag :premise (:premise row) :path path
               :declared (:relation row) :expected (if sub? :sub :implies)})
        (not= (:antecedent row) (part-set roles (second (:expression w))))
        (conj {:problem :antecedent :tag tag :premise (:premise row) :path path
               :declared (:antecedent row)
               :stated (part-set roles (second (:expression w)))})
        (not= (:consequent row) (part-set roles (nth (:expression w) 2)))
        (conj {:problem :consequent :tag tag :premise (:premise row) :path path
               :declared (:consequent row)
               :stated (part-set roles (nth (:expression w) 2))})
        (not= :implies (first (:expression w)))
        (conj {:problem :not-an-implication :tag tag :premise (:premise row)
               :expression (:expression w)})
        (and (some? n) (not= (:premise row) (sub-premise-name tag n)))
        (conj {:problem :name :tag tag :path path :declared (:premise row)
               :expected (sub-premise-name tag n)})
        (and (some? n) (not= :skip (child-tag triple row)))
        (conj {:problem :child :tag tag :premise (:premise row) :path path
               :expected :skip :stated (child-tag triple row)})
        (and (contains? row :note) (not (string? (:note row))))
        (conj {:problem :note :tag tag :premise (:premise row) :declared (:note row)})
        (or (not (every? (set (keys row)) (if sub? sub-row-required row-required)))
            (not (every? (if sub? sub-row-fields row-fields) (keys row))))
        (conj {:problem :fields :tag tag :premise (:premise row)
               :declared (set (keys row))
               :expected (if sub? sub-row-fields row-fields)})))))

(defn- tag-problems
  "What is wrong with the table's `premises` for `tag`."
  [tag premises]
  (let [triple (get rule-triples tag)
        stated (rf/side-conditions triple {:contracts premise-contracts})
        rows (vec premises)
        positions (sub-positions stated)
        [problems paired] (reduce (fn [[problems seen] row]
                                    (let [[w] (stated-at row stated)
                                          ps (row-problems tag (sub-ordinal positions row)
                                                           row triple stated seen)]
                                      [(into problems (map #(assoc % :row row) ps))
                                       (if w (conj seen w) seen)]))
                                  [[] #{}] rows)]
    (vec (concat
          (when (not= (count rows) (count stated))
            [{:problem :count :tag tag :rows (count rows) :stated (count stated)
              :stated-ids (mapv :id stated)}])
          (when (not= (count paired) (count stated))
            [{:problem :unpaired :tag tag
              :stated-ids (mapv :id (remove paired stated))}])
          problems))))

(defn- premise-problems
  "Every way `table` fails to match the conditions the rules state for the
   fixture triples, as a vector of problem maps; empty when the table matches."
  [table]
  (let [rules (set (keys rf/rules)) tags (set (keys table))]
    (vec (concat (map #(hash-map :problem :missing-rule :tag %) (sort (remove rules tags)))
                 (map #(hash-map :problem :extra-rule :tag %) (sort (remove tags rules)))
                 (mapcat (fn [tag] (tag-problems tag (get table tag))) (sort tags))))))

(deftest rule-premises-match-the-rules
  (is (empty? (premise-problems rf/rule-premises))
      (str "the table matches the rules: " (pr-str (premise-problems rf/rule-premises)))))

(deftest rule-premises-a-note-is-accepted-on-a-sub-row-and-on-an-implies-row
  (doseq [[label table]
          [["a :note string on a :sub row"
            (assoc-in rf/rule-premises [:seq 0 :note] "the first half")]
           ["a :note string on an :implies row"
            (assoc-in rf/rule-premises [:skip 0 :note] "P implies Q")]]]
    (let [problems (premise-problems table)]
      (is (empty? problems)
          (str label " is accepted; got " (pr-str (mapv #(dissoc % :row) problems))))))
  (testing "and a :note on a :sub row still has to be a string"
    (is (seq (premise-problems (assoc-in rf/rule-premises [:seq 0 :note] 42))))))

(deftest rule-premises-in-another-vector-order-match
  (doseq [[label table]
          [["CONTROL-a loop rows reversed in the vector"
            (update rf/rule-premises :loop (comp vec reverse))]
           ["CONTROL-b case rows reversed in the vector"
            (update rf/rule-premises :case (comp vec reverse))]]]
    (let [problems (premise-problems table)]
      (is (empty? problems)
          (str label " matches; got " (pr-str (mapv #(dissoc % :row) problems)))))))

(defn- drift-consequent [table where wrong] (assoc-in table where wrong))

(deftest rule-premises-drifts-are-caught
  (doseq [[label table]
          [["K1 seq row 1 consequent" (drift-consequent rf/rule-premises [:seq 0 :consequent] #{:Q})]
           ["K1 seq row 2 consequent" (drift-consequent rf/rule-premises [:seq 1 :consequent] #{:M})]
           ["K2 loop :inv consequent" (drift-consequent rf/rule-premises [:loop 3 :consequent] #{:Q})]
           ["K3 loop :dec consequent" (drift-consequent rf/rule-premises [:loop 4 :consequent] #{:Q})]
           ["K3 loop :dec consequent back to :formula"
            (drift-consequent rf/rule-premises [:loop 4 :consequent] #{:formula})]
           ["K4 case branch 1 consequent" (drift-consequent rf/rule-premises [:case 1 :consequent] #{:P})]
           ["K4 case branch 2 consequent" (drift-consequent rf/rule-premises [:case 2 :consequent] #{:P})]
           ["K5 weaken sub consequent" (drift-consequent rf/rule-premises [:weaken 1 :consequent] #{:P'})]
           ["K6 loop :init renamed :exit"
            (assoc-in rf/rule-premises [:loop 0 :premise] :exit)]
           ["K7 :seq positions swapped" (-> rf/rule-premises
                                           (assoc-in [:seq 0 :position] 3)
                                           (assoc-in [:seq 1 :position] 1))]
           ["K8 :exit antecedent without :not-G" (assoc-in rf/rule-premises [:loop 1 :antecedent] #{:I})]
           ["K9 :bound row dropped" (update rf/rule-premises :loop
                                           (fn [ps] (vec (concat (take 2 ps) (drop 3 ps)))))]
           ["K10 one extra row" (update rf/rule-premises :skip conj
                                       {:premise :extra :relation :implies
                                        :antecedent #{:P} :consequent #{:Q}})]
           ["K11 :dec antecedent without :V-equals-v0"
            (assoc-in rf/rule-premises [:loop 4 :antecedent] #{:I :G})]
           ["D7 seq :sub row :premise renamed"
            (assoc-in rf/rule-premises [:seq 0 :premise] :anything)]
           ["D8 loop :inv row :premise renamed :dec"
            (assoc-in rf/rule-premises [:loop 3 :premise] :dec)]
           ["D9 weaken :sub row :relation :implies"
            (assoc-in rf/rule-premises [:weaken 1 :relation] :implies)]
           ["D9b strengthen :sub row :relation :implies"
            (assoc-in rf/rule-premises [:strengthen 1 :relation] :implies)]
           ["D17 case branch row :premise renamed :coverage"
            (assoc-in rf/rule-premises [:case 2 :premise] :coverage)]
           ["D18 a :position added to an :implies row"
            (assoc-in rf/rule-premises [:loop 0 :position] :inv)]
           ["D19 an extra field on a row"
            (assoc-in rf/rule-premises [:skip 0 :extra] true)]
           ["E7 case branch positions swapped"
            (-> rf/rule-premises
                (assoc-in [:case 1 :position] 2)
                (assoc-in [:case 2 :position] 1))]
           ["E8 seq rows reversed in the vector and renamed to vector order"
            (assoc rf/rule-premises :seq
                   [(assoc (get-in rf/rule-premises [:seq 1]) :premise :sub-1)
                    (assoc (get-in rf/rule-premises [:seq 0]) :premise :sub-2)])]
           ["E9 loop :inv/:dec rows reversed in the vector and renamed to vector order"
            (assoc rf/rule-premises :loop
                   (conj (subvec (:loop rf/rule-premises) 0 3)
                         (assoc (get-in rf/rule-premises [:loop 4]) :premise :inv)
                         (assoc (get-in rf/rule-premises [:loop 3]) :premise :dec)))]
           ["N3 a :note that is not a string"
            (assoc-in rf/rule-premises [:call 1 :note] 42)]]]
    (let [problems (premise-problems table)]
      (is (seq problems)
          (str label " is caught; got " (pr-str (mapv #(dissoc % :row) problems)))))))

;; ------------------------------------------ acceptance: two real functions
;; Keywords, nil and booleans are integers of a small enum until keyword
;; literals lower. The bounded domain is the whole enum of each input, so the
;; check is exact: every constant of every guard is a value of the enum.

(defn- in-enum [x n] [:and [:>= (var* x) 0] [:<= (var* x) (dec n)]])

(def owner-key
  "hive-mcp.tools.kanban.claim/owner-key on owners already encoded as their
   key (0 is nil, 1 and 2 two distinct keys): the identity, as a contract."
  {:params [:o] :pre true :post [:= ret* (var* :o)] :frame #{} :result (var* :o)})

(def decide-enum
  "Inputs: owner, holder (0 nil, 1, 2), steal and lineage (0 false, 1 true),
   live (0 false, 1 true, 2 nil). Verdicts: skip 0, take 1, keep 2, steal 3,
   reclaim 4, refused 5."
  {:owner 3 :holder 3 :steal 2 :lineage 2 :live 3})

(defn- ne [x c] [:not [:= x c]])

(def decide-clauses
  "The cond of decide as an ordered clause list, over the bound keys k and h."
  (let [k (var* :k) h (var* :h) v #(vector :assign {:v %})]
    [[[:= k 0] (v 0)]
     [[:= h 0] (v 1)]
     [[:or [:= k h] [:= (var* :lineage) 1]] (v 2)]
     [[:= (var* :steal) 1] (v 3)]
     [[:= (var* :live) 0] (v 4)]
     [:else (v 5)]]))

(def decide-tree
  "The cond of hive-mcp.tools.kanban.claim/decide (claim.clj 67-84) as a tree:
   two calls bind the owner keys, then the cond as a :case of assignments."
  (let [k (var* :k) h (var* :h) v #(vector :assign {:v %})]
    {:pre (apply rf/conjunction (map (fn [[x n]] (in-enum x n)) decide-enum))
     :post (let [o (var* :owner) hd (var* :holder) both [:and (ne o 0) (ne hd 0)]
                 foreign [:and both (ne o hd) [:= (var* :lineage) 0]]]
             [:and [:implies [:= o 0] [:= ret* 0]]
              [:implies [:and (ne o 0) [:= hd 0]] [:= ret* 1]]
              [:implies [:and both [:or [:= o hd] [:= (var* :lineage) 1]]] [:= ret* 2]]
              [:implies [:and foreign [:= (var* :steal) 1]] [:= ret* 3]]
              [:implies [:and foreign [:= (var* :steal) 0] [:= (var* :live) 0]] [:= ret* 4]]
              [:implies [:and foreign [:= (var* :steal) 0] (ne (var* :live) 0)] [:= ret* 5]]])
     :result (var* :v) :frame #{:k :h :v}
     :stmt [:seq [:call :owner-key {:o (var* :owner)} :into :k] [:= k (var* :owner)]
            [:seq [:call :owner-key {:o (var* :holder)} :into :h]
             [:and [:= k (var* :owner)] [:= h (var* :holder)]]
             (rf/cond->case decide-clauses)]]}))

(defn decide-clj
  "The cond of decide as written in claim.clj, on keys, nil and booleans."
  [{:keys [owner holder steal? holder-live? same-lineage?]}]
  (cond (nil? owner) :skip (nil? holder) :take
        (or (= owner holder) same-lineage?) :keep steal? :steal
        (false? holder-live?) :reclaim :else :refused))

(def verdict-enum
  "want: present 0, absent 1. observed: ok 0, absent 1, fail 2, error 3, and
   4 for any other keyword. The result [status reason] is status * 8 + reason:
   status passed 0, failed 1; reason nil 0, expected-present-found-absent 1,
   expected-absent-found-present 2, absence-unconfirmed 3, observed-failure 4,
   observed-error 5, unsatisfied 6."
  {:want 2 :obs 5})

(def verdict-tree
  "hive-test.evidence/verdict-of (evidence.cljc 370-382) as a tree."
  (let [w (var* :want) o (var* :obs) r #(vector :assign {:status %1 :reason %2})]
    {:pre (rf/conjunction (in-enum :want 2) (in-enum :obs 5))
     :post (let [p? [:= w 0] a? [:= w 1]]
             [:and [:implies [:and p? [:= o 0]] [:= ret* 0]]
              [:implies [:and a? [:= o 1]] [:= ret* 0]]
              [:implies [:and p? [:= o 1]] [:= ret* 9]]
              [:implies [:and a? [:= o 0]] [:= ret* 10]]
              [:implies [:and a? [:in o #{2 3}]] [:= ret* 11]]
              [:implies [:and p? [:= o 2]] [:= ret* 12]]
              [:implies [:and p? [:= o 3]] [:= ret* 13]]
              [:implies [:= o 4] [:= ret* 14]]])
     :result [:+ [:* 8 (var* :status)] (var* :reason)] :frame #{:status :reason}
     :stmt (rf/cond->case [[[:and [:= w 0] [:= o 0]] (r 0 0)]
                           [[:and [:= w 1] [:= o 1]] (r 0 0)]
                           [[:and [:= w 0] [:= o 1]] (r 1 1)]
                           [[:and [:= w 1] [:= o 0]] (r 1 2)]
                           [[:and [:= w 1] [:in o #{2 3}]] (r 1 3)]
                           [[:= o 2] (r 1 4)]
                           [[:= o 3] (r 1 5)]
                           [:else (r 1 6)]])}))

(defn verdict-clj
  "verdict-of as written in evidence.cljc."
  [want observed]
  (cond (and (= want :present) (= observed :ok)) [:passed nil]
        (and (= want :absent) (= observed :absent)) [:passed nil]
        (and (= want :present) (= observed :absent)) [:failed :expected-present-found-absent]
        (and (= want :absent) (= observed :ok)) [:failed :expected-absent-found-present]
        (and (= want :absent) (contains? #{:fail :error} observed)) [:failed :absence-unconfirmed]
        (= observed :fail) [:failed :observed-failure]
        (= observed :error) [:failed :observed-error]
        :else [:failed :unsatisfied]))

(defn acceptance-domain
  "An input over its own enum; every other variable (k, h, their old values,
   status, reason, v) over 0..14, which holds every verdict code. Every
   constant of a guard or of Q lies in 0..14, so the check is exact on these
   enums (review round 4, N1)."
  [enum]
  (fn [x] (if-let [n (enum x)] (range n) (range 0 15))))

(defn- hold-on-domain?
  "No refusal, and every side condition holds on the acceptance domain."
  [triple enum opts]
  (empty? (keep #(or (:refusal %) (counterexample* (:expression %) (acceptance-domain enum)))
                (rf/side-conditions triple opts))))

(deftest acceptance-decide-and-verdict-of
  (let [opts {:contracts {:owner-key owner-key}}
        kw {:owner [nil :a :b] :holder [nil :a :b] :live [false true nil]}]
    (testing "decide: complete, side conditions hold on its enum, run agrees with cond"
      (is (rf/complete? decide-tree opts))
      (is (hold-on-domain? decide-tree decide-enum opts))
      (doseq [s (states-over (set (keys decide-enum)) (acceptance-domain decide-enum))]
        (is (= ([:skip :take :keep :steal :reclaim :refused]
                (:v (rf/run (:stmt decide-tree) s opts)))
               (decide-clj {:owner ((kw :owner) (:owner s)) :holder ((kw :holder) (:holder s))
                            :steal? (= 1 (:steal s)) :same-lineage? (= 1 (:lineage s))
                            :holder-live? ((kw :live) (:live s))}))
            (pr-str s))))
    (testing "verdict-of: complete, side conditions hold on its enum, run agrees with cond"
      (is (rf/complete? verdict-tree))
      (is (hold-on-domain? verdict-tree verdict-enum {}))
      (doseq [w (range 2) o (range 5)
              :let [{:keys [status reason]} (rf/run (:stmt verdict-tree) {:want w :obs o})]]
        (is (= [([:passed :failed] status)
                ([nil :expected-present-found-absent :expected-absent-found-present
                  :absence-unconfirmed :observed-failure :observed-error :unsatisfied] reason)]
               (verdict-clj ([:present :absent] w) ([:ok :absent :fail :error :other] o)))
            (pr-str [w o]))))
    (testing "acceptance refusals: into outside the frame; a callee post naming the caller's ret"
      (is (= [{:reason :outside-frame :vars #{:k}}]
             (refusals (update decide-tree :frame disj :k) opts)))
      (is (= [{:reason :reserved-name :vars #{rf/ret-var}}]
             (refusals (assoc-in decide-tree [:stmt 2] [:= ret* (var* :owner)]) opts))))))

;; ------------------------------------- kill matrix rows of the new forms (6b, 6c)

(defn- into-post
  "A :post condition for `[:call op args :into t]`, mis-stated by `opts`:
   `:ret?` false leaves the op's result unsubstituted, `:old-target?` false
   reads t in post(op) at its new value, `:p?` false drops P, `:op?` false
   drops post(op), `:reversed?` turns the implication around."
  [{:keys [ret? old-target? p? op? reversed?]}]
  (fn [{:keys [pre post contracts]} [_ op args _ t]]
    (let [{cpost :post frame :frame params :params} (get contracts op)
          olds (into {} (map (fn [x] [x [:var (rf/old-var x)]])) (conj (set frame) t))
          before (update-vals (select-keys args params) #(rf/subst % olds))
          before (cond-> before ret? (assoc rf/ret-var [:var t])
                         old-target? (assoc t [:var (rf/old-var t)]))
          lhs (rf/conjunction (if p? (rf/subst pre olds) true) (if op? (rf/subst cpost before) true))]
      (if reversed? (rf/implies post lhs) (rf/implies lhs post)))))

(def real-into {:ret? true :old-target? true :p? true :op? true})

(defn- into-row [kind name opts verdict]
  (assoc (row :call :post kind name
              (replace-condition :call :post (into-post (merge real-into opts))) verdict)
         :rule :into))

(defn- call-without-frame-refusal [rules ctx stmt path]
  (vec (remove :refusal (rf/call-rule rules ctx stmt path))))

(def matrix-into
  "Rule 6b for the changed :post premise of [:call op args :into x] (the :pre
   premise is the :call rows' builder, unchanged). `:rule :into` picks the
   generator; the rule replaced is :call."
  [(assoc (row :call :post :dropped :call-into/no-post (without :call :post) :unsound) :rule :into)
   (into-row :reversed :call-into/post-reversed {:reversed? true} :unsound)
   (into-row :wrong-assertion :call-into/target-read-new {:old-target? false} :unsound)
   (into-row :wrong-assertion :call-into/ret-not-substituted {:ret? false}
             "with ret free the condition must hold for every value of ret, the real x among them")
   (into-row :hypothesis-dropped :call-into/post-without-p {:p? false}
             "dropping P on the old state from the left of the implication demands more")
   (into-row :hypothesis-dropped :call-into/post-without-op {:op? false}
             "dropping post(op) from the left of the implication demands more")
   (assoc (row :call :frame :dropped :call-into/into-outside-frame-allowed call-without-frame-refusal
               "the frame is a refusal, not a soundness premise (amendment 2): the stated conditions are the real ones")
          :rule :into)])

(defn- wrong-cond
  "A wrong cond->case: guard i becomes `(f guards i)`, :else `(fe guards i)`."
  [f fe]
  (fn [clauses]
    (let [gs (mapv first clauses)]
      (into [:case] (map-indexed (fn [i [g s]] [(if (= :else g) (fe gs i) (f gs i)) s]) clauses)))))

(defn- negs [gs] (map (fn [g] [:not g]) gs))
(def ^:private real-guard (fn [gs i] (apply rf/conjunction (concat (negs (take i gs)) [(gs i)]))))
(def ^:private real-else (fn [gs i] [:not (apply rf/disjunction (take i gs))]))

(def matrix-cond
  "Rule 6b for cond->case, a translation and not a rule: a row is a wrong
   translation. Its triple is discharged under the real rules over the wrong
   :case; its run is the cond (the real :case, which agrees with cond)."
  [{:name :cond/no-earlier-negations :premise :guard :kind :dropped :verdict :sound
    :argument (str "a weaker guard makes every branch prove Q from more states, so"
                   " the :case demands more; it is caught as INCOMPLETE: it refutes"
                   " the correct decide tree (cond-mistranslations-refute-decide)")
    :translate (wrong-cond (fn [gs i] (gs i)) real-else)}
   {:name :cond/else-true :premise :else :kind :dropped :verdict :sound
    :argument "else from P alone demands more; caught as incomplete on decide"
    :translate (wrong-cond real-guard (constantly true))}
   {:name :cond/later-negations :premise :guard :kind :reversed :verdict :unsound
    :translate (wrong-cond (fn [gs i] (apply rf/conjunction (concat (negs (remove #{:else} (drop (inc i) gs))) [(gs i)])))
                           real-else)}
   {:name :cond/else-not-first-only :premise :else :kind :wrong-assertion :verdict :sound
    :argument "not g1 is weaker than not (g1 or ...); caught as incomplete on decide"
    :translate (wrong-cond real-guard (fn [gs _] [:not (first gs)]))}
   {:name :cond/only-previous-negation :premise :guard :kind :hypothesis-dropped :verdict :sound
    :argument "fewer negations, a weaker guard; caught as incomplete on decide"
    :translate (wrong-cond (fn [gs i] (apply rf/conjunction (concat (negs (take-last 1 (take i gs))) [(gs i)])))
                           real-else)}])

(def cond-not-writable
  [{:premise :guard :kind :reversed-implication
    :not-writable "a guard is a conjunction, not an implication; reversed is the later-guards row"}
   {:premise :else :kind :hypothesis-dropped
    :not-writable "else is one negated disjunction; dropping a disjunct is else-not-first-only on two clauses"}])

(defn new-row-stats
  "row-stats for the rows of the new forms, on their own generator and seed."
  [{:keys [rule wrong translate]} samples]
  (let [cases (map #(assoc (sample gen-case rule %) :run %) (range samples))
        rules (if (= :into rule) (assoc rf/rules :call wrong) rf/rules)
        stated #(if translate (assoc-in % [:triple :stmt] (translate (:clauses %))) %)
        disc (filter #(discharged? % (rf/side-conditions (:triple (stated %)) (assoc % :rules rules))) cases)]
    {:discharged (count disc)
     :not-real (vec (keep #(when-not (discharged? % (rf/side-conditions (:triple %) %)) (:run %)) disc))
     :broken (vec (keep #(when (violation %) (:run %)) disc))}))

(def cond-witness
  "x > 0 -> x := 1; x > 1 -> x := 2. Without the negation of the earlier guard
   the second branch is checked from x > 1 alone and Q (x = 2 when x > 1)
   holds; cond runs the first clause and ends at x = 1."
  {:triple {:pre [:= x* 3] :post [:= x* 2] :frame #{:x :y}
            :stmt (rf/cond->case [[[:> x* 0] [:assign {:x 2}]] [[:> x* 1] [:assign {:x 1}]]])}
   :clauses [[[:> x* 0] [:assign {:x 1}]] [[:> x* 1] [:assign {:x 2}]]]})

(def into-witness
  "x := op(0) where op returns x + 1 (pure). Read at its new value, x in
   post(op) gives x = x + 1, false, so the wrong rule discharges anything."
  {:triple {:pre [:= x* 0] :post [:= x* 3] :frame #{:x :y} :stmt [:call :op {:n 0} :into :x]}
   :contracts {:op {:params [:n] :pre true :frame #{} :result [:+ x* 1] :post [:= ret* [:+ x* 1]]}}})

(deftest into-witness-and-cond-mistranslations
  (testing ":call-into/target-read-new: a witness passing the three checks (6c)"
    (let [r (first (filter #(= :call-into/target-read-new (:name %)) matrix-into))]
      (is (witness? (witness-facts [:call (:wrong r)] (:triple into-witness) (:contracts into-witness))))))
  (testing "every wrong cond translation refutes the correct decide tree: it is caught"
    (let [opts {:contracts {:owner-key owner-key}}]
      (is (hold-on-domain? decide-tree decide-enum opts))
      (doseq [{:keys [name translate]} matrix-cond]
        (is (not (hold-on-domain? (assoc-in decide-tree [:stmt 3 3] (translate decide-clauses))
                                  decide-enum opts))
            (str name))))))

(deftest kill-matrix-of-the-new-forms
  (let [table (for [r (concat matrix-into (map #(assoc % :rule :cond) matrix-cond))]
                (assoc (new-row-stats r 300) :row (:name r) :verdict (:verdict r)))]
    (println "kill matrix, new forms: row verdict discharged broken not-real")
    (doseq [{:keys [row verdict discharged broken not-real]} table]
      (println (str "  " (pad -38 row) " " (pad -8 (name verdict)) " " (pad 4 discharged) " "
                    (pad 4 (count broken)) " " (pad 4 (count not-real))))
      (testing (str row)
        (if (= :unsound verdict)
          (is (or (<= 3 (count broken)) (= :call-into/target-read-new row))
              "killed by at least 3 broken samples of 300, or by into-witness")
          (is (= [0 0] [(count not-real) (count broken)]) "inclusion: discharged implies real"))))))
