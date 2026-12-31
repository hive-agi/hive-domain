(ns hive-domain.check-machine-kept-test
  "The states that keep the invariants are remembered per vector of states. Two
   vectors that are equal can still hold different states for an expression: a
   list and a vector with the same elements are equal, and `[:get xs 0]` reads
   nil in the list. No transition may get the answer of another one."
  (:require [clojure.test :refer [are deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.mutate :as mutate]
            [hive-domain.check-machine :as check-machine]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private n [:get [:var :state] :n])
(def ^:private first-x [:get [:get [:var :state] :xs] 0])

(defn- states [xs]
  [{:xs xs :n 0} {:xs xs :n 1}])

(defn- transition [id xs guard updates]
  {:id id :state :kept/state :input :kept/step :input-domain [:go]
   :state-domain (states xs) :guard guard :updates updates})

(defn- step-law [transition-id premise]
  {:kind :relation :params {:state :kept/state :input :kept/step}
   :when premise :assert [:>= n 0] :checked-on {:transition transition-id}})

(defn- spec
  "Transition t1 over states with `xs1`, t2 over states with `xs2`. The law of
   t1 is named `law1`. The premise of b-law, `[:= n 1]`, does not cover the
   default guard of t2."
  ([xs1 xs2] (spec xs1 xs2 {}))
  ([xs1 xs2 {:keys [law1 guard2] :or {law1 :kept/a-law guard2 [:>= n 0]}}]
   {:domain/id :kept/v1
    :types {:kept/state [:map {:closed true}
                         [:xs [:sequential :int]] [:n [:int {:min 0 :max 1}]]]
            :kept/step [:enum :go]}
    :laws {:kept/first-is-one {:kind :invariant :params {:state :kept/state}
                               :assert [:= first-x 1]}
           law1 (step-law :kept/t1 [:= n 0])
           :kept/b-law (step-law :kept/t2 [:= n 1])}
    :machines {:kept/machine
               {:state :kept/state :state-domain (states [1]) :initial {:xs [1] :n 0}
                :invariants [:kept/first-is-one]
                :transitions {:kept/t1 (transition :kept/t1 xs1 [:= n 0] {:n 1})
                              :kept/t2 (transition :kept/t2 xs2 guard2 {:n [:- 1 n]})}}}}))

(def ^:private rows-after-lists
  "The check table without the row that refuses a list, so that the rows after
   it meet one."
  (filterv #(not= :lists (:id %)) check-machine/checks))

(defn- checked [spec]
  (domain/check spec {:machine-checks rows-after-lists}))

(defn- refusals [spec]
  (mapv (juxt :subject :reason) (:errors (checked spec))))

(defn- list-refusals
  "What `check` refuses `spec` for, a list where a vector belongs."
  [spec]
  (for [{:keys [subject reason]} (:errors (domain/check spec))
        :when (= :list-not-vector reason)]
    subject))

(deftest a-list-where-a-vector-belongs-is-refused-by-name
  ;; A list equals the vector with its elements, so a domain that holds one
  ;; answers for the other, yet `[:get xs 0]` is nil in the list. t2 fires at
  ;; the initial state, where the premise of its law is false.
  (doseq [xs-type [[:sequential :int] :any [:enum [1]]]
          :let [typed #(assoc-in % [:types :kept/state]
                                 [:map {:closed true}
                                  [:xs xs-type] [:n [:int {:min 0 :max 1}]]])]]
    (testing (pr-str xs-type)
      (testing "in the states of a transition, however the sequence is made"
        (doseq [xs ['(1) (map inc [0])]]
          (is (= [[:kept/machine :transition :kept/t2 :state-domain]]
                 (list-refusals (typed (spec [1] xs)))))))
      (testing "in the initial state and the states of the machine"
        (is (= [[:kept/machine :initial]]
               (list-refusals (assoc-in (typed (spec [1] [1]))
                                        [:machines :kept/machine :initial :xs] '(1)))))
        (is (= [[:kept/machine :state-domain]]
               (list-refusals (assoc-in (typed (spec [1] [1]))
                                        [:machines :kept/machine :state-domain]
                                        (states '(1)))))))
      (testing "in a value an update writes"
        (doseq [written ['(1) [:literal '(1)] [:if [:= n 0] [:literal '(1)] [:literal [1]]]]]
          (is (= [[:kept/machine :transition :kept/t1 :updates :xs]]
                 (list-refusals (assoc-in (typed (spec [1] [1]))
                                          [:machines :kept/machine :transitions :kept/t1
                                           :updates :xs]
                                          written)))
              (pr-str written))))
      (testing "a vector is refused nowhere"
        (is (empty? (list-refusals (typed (spec [1] [1]))))))))
  (testing "in an input, and in the input a law is checked on"
    (let [listed (-> (spec [1] [1])
                     (assoc-in [:types :kept/step] [:sequential :int])
                     (assoc-in [:machines :kept/machine :transitions :kept/t1 :input-domain] ['(1)])
                     (assoc-in [:machines :kept/machine :transitions :kept/t2 :input-domain] [[1]])
                     (assoc-in [:laws :kept/b-law :checked-on :input] '(1)))]
      (is (= [[:kept/machine :transition :kept/t1 :input-domain]
              [:kept/machine :law :kept/b-law :checked-on]]
             (list-refusals listed)))))
  (testing "in a derived state domain, and inside a map or a set"
    (let [derived (-> (spec [1] [1])
                      (assoc-in [:types :kept/state 2] [:xs [:enum '(1)]])
                      (update-in [:machines :kept/machine] dissoc :state-domain))]
      (is (some #{[:kept/machine :state-domain]} (list-refusals derived))))
    (doseq [held [{:a '(1)} {'(1) :a} #{'(1)} [['(1)]]]]
      (is (= [[:kept/machine :transition :kept/t2 :state-domain]]
             (list-refusals (assoc-in (spec [1] held) [:types :kept/state 2] [:xs :any])))
          (pr-str held)))))

(deftest a-float-where-a-double-belongs-is-refused-by-name
  ;; (= (float 0.5) 0.5) but their hashes differ: a scan of the state domain
  ;; finds the initial state, the domain index does not.
  (let [v [:get [:var :state] :v]
        spec (fn [initial states written]
               {:domain/id :half/v1
                :types {:half/state [:map {:closed true} [:v [:enum 0.5 1.0]]]
                        :half/go [:enum :go]}
                :machines
                {:half/machine
                 {:state :half/state :initial {:v initial} :state-domain states
                  :terminal [:= v 1.0]
                  :transitions {:half/up {:id :half/up :state :half/state :input :half/go
                                          :input-domain [:go] :guard [:= v 0.5]
                                          :updates {:v written}}}}}})
        states [{:v 0.5} {:v 1.0}]
        refused (fn [spec]
                  (for [{:keys [subject reason found]} (:errors (domain/check spec))
                        :when (= :float-not-double reason)]
                    [subject (class found)]))]
    (is (= [] (:errors (domain/check (spec 0.5 states 1.0)))))
    (is (= [[[:half/machine :initial] Float]] (refused (spec (float 0.5) states 1.0))))
    (is (= [[[:half/machine :state-domain] Float]]
           (refused (spec 0.5 [{:v (float 0.5)} {:v 1.0}] 1.0))))
    (testing "an update that writes one, in a field whose type takes it"
      (is (= [[[:half/machine :transition :half/up :updates :v] Float]]
             (refused (assoc-in (spec 0.5 states (float 1.0))
                                [:types :half/state 2] [:v :any])))))
    (testing "and in a field whose type does not take it, as outside the type"
      (is (= [:update-outside-type]
             (map :reason (:errors (domain/check (spec 0.5 states (float 1.0))))))))))

(def ^:private narrow-premise
  [[[:kept/machine :law :kept/b-law :checked-on] :law-premise-narrower-than-guard]])

(deftest an-equal-list-does-not-answer-for-a-vector
  (are [xs1] (= narrow-premise (refusals (spec xs1 [1])))
    [1]
    '(1)
    (map inc [0])))

(deftest each-transition-is-asked-over-its-own-states
  (testing "no state of t1 keeps the invariant, every state of t2 does"
    (is (= narrow-premise (refusals (spec [0] [1])))))
  (testing "every state of t1 keeps the invariant, no state of t2 does"
    (is (not-any? (set narrow-premise) (refusals (spec [1] [0]))))))

(deftest the-answer-does-not-depend-on-the-name-of-another-law
  (is (= narrow-premise
         (refusals (spec '(1) [1] {:law1 :kept/a-law}))
         (refusals (spec '(1) [1] {:law1 :kept/z-law})))))

(deftest a-mutant-of-the-second-transition-is-killed
  (let [sound (spec '(1) [1] {:guard2 [:and [:= n 1] [:>= n 0]]})
        path [:machines :kept/machine]
        killed? (into {}
                      (map (fn [{:keys [transition dropped machine]}]
                             [[transition dropped]
                              (not (:valid? (checked (assoc-in sound path machine))))]))
                      (mutate/guard-mutants (get-in sound path)))]
    (is (= [] (refusals sound)))
    (is (true? (get killed? [:kept/t2 [:= n 1]])) (pr-str killed?))))

(deftest a-law-no-state-satisfies-takes-no-model-check
  (let [laws [:kept/a-law :kept/b-law]
        bundle (evidence/bundle (domain/compile-unchecked (domain/normalize (spec '(1) '(1))))
                                {:module "kept"
                                 :model-checks {:kept/machine
                                                {:verdict :ok :distinct-states 2
                                                 :laws (conj laws :kept/first-is-one)}}})]
    (is (= (zipmap laws (repeat :unproven))
           (update-vals (select-keys (:laws bundle) laws) :status)))))

(deftest a-context-without-the-remembered-states-evaluates-them
  (let [compiled (domain/normalize (spec '(1) [1]))
        ctx (check-machine/context compiled :kept/machine
                                   (get-in compiled [:machines :kept/machine]))
        {:keys [units check]} (first (filter #(= :law-premises (:id %)) check-machine/checks))
        found (fn [ctx] (into [] (keep #(check ctx %)) (units ctx)))]
    (is (= narrow-premise (mapv (juxt :subject :reason) (found ctx))))
    (is (= (found ctx) (found (dissoc ctx :kept))))))

(deftest a-malformed-expression-nothing-asks-does-not-stop-the-report
  (let [compiled (domain/normalize (spec [1] [1]))
        malformed [:no-such-operator n]
        with-invariants (fn [first-assert]
                          (-> compiled
                              (assoc-in [:laws :kept/first-is-one :assert] first-assert)
                              (assoc-in [:laws :kept/malformed]
                                        {:kind :invariant :params {:state :kept/state}
                                         :assert malformed})
                              (assoc-in [:machines :kept/machine :invariants]
                                        [:kept/first-is-one :kept/malformed])))
        no-state-keeps [:= n 7]]
    (testing "no state reaches the malformed invariant or guard"
      (are [spec] (contains? (check-machine/report spec) :kept/machine)
        (with-invariants no-state-keeps)
        (assoc-in (with-invariants no-state-keeps)
                  [:machines :kept/machine :transitions :kept/t2 :guard] malformed)))
    (testing "a state that reaches it throws"
      (is (= :hive-domain/invalid-expression
             (try (check-machine/report (with-invariants [:>= n 0]))
                  (catch clojure.lang.ExceptionInfo e (:error (ex-data e)))))))))
