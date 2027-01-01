(ns hive-domain.check-truth-test
  "`check` says what is false in a spec: an invariant a reachable state breaks,
   a step law a step breaks, a law on a field that does not exist. What it did
   not decide it does not call valid."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.examples.evidence :as example-evidence]
            [hive-domain.examples.first-domain :as first-domain]
            [hive-domain.state-domain :as state-domain]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private n [:get [:var :state] :n])

(defn- counter
  "Counts from 0 to `end`, where it may stop, with `laws`; `listed` are its
   invariants."
  [end laws listed]
  {:domain/id :up/v1
   :types {:up/state [:map {:closed true} [:n [:int {:min 0 :max end}]]]
           :up/go [:enum :go]}
   :laws laws
   :machines
   {:up/machine
    {:state :up/state :initial {:n 0}
     :state-domain (mapv #(hash-map :n %) (range (inc end)))
     :invariants listed
     :terminal [:= n end]
     :transitions {:up/inc {:id :up/inc :state :up/state :input :up/go :input-domain [:go]
                            :guard [:< n end] :updates {:n [:+ n 1]}}}}}})

(defn- invariant [assertion]
  {:kind :invariant :params {:state :up/state} :assert assertion})

(defn- step-law [assertion]
  {:kind :relation :params {:state :up/state} :assert assertion
   :checked-on {:transition :up/inc}})

(defn- errors [spec & [options]]
  (:errors (domain/check spec options)))

(defn- refusal [f]
  (try (f) nil (catch clojure.lang.ExceptionInfo e (ex-data e))))

(def ^:private broken (counter 5 {:up/low (invariant [:< n 3])} [:up/low]))

(def ^:private broken-errors
  [{:kind :machine :subject [:up/machine :invariants :up/low]
    :reason :reachable-violates-invariant :law :up/low :state {:n 3}}])

(deftest an-invariant-a-reachable-state-breaks-is-an-error-with-that-state
  (is (= broken-errors (errors broken)))
  (is (false? (:valid? (domain/check broken))))
  (testing "one that every reachable state keeps is not, though another state breaks it"
    (let [stops (assoc-in broken [:machines :up/machine :transitions :up/inc :guard] [:< n 2])]
      (is (= [] (errors (assoc-in stops [:machines :up/machine :terminal] [:= n 2]))))))
  (testing "a law the machine expects to break is left to the model check"
    (is (= [] (errors (assoc-in broken [:machines :up/machine :expect]
                                {:up/low {:verdict :violated :reason "documented"}})))))
  (testing "the :when of the law is its premise"
    (is (= [] (errors (assoc-in broken [:laws :up/low :when] [:< n 3])))))
  (testing "the box office of the tutorial"
    (let [spec (-> (example-evidence/box-office)
                   (assoc-in [:laws :tickets/never-sold-out]
                             {:kind :invariant :params {:state :tickets/hall}
                              :assert [:> [:get [:var :state] :free] 0]})
                   (update-in [:machines :tickets/box-office :invariants]
                              conj :tickets/never-sold-out))]
      (is (= [[:reachable-violates-invariant {:free 0 :sold 5}]]
             (map (juxt :reason :state) (errors spec)))))))

(deftest a-broken-invariant-compiles-and-the-artifact-says-so
  (let [report (:report (domain/compile-domain broken))]
    (is (= broken-errors (:broken-invariants report)))
    (is (= :ran (get-in report [:machine-checks :up/machine :bounded-checks :status]))))
  (is (not (contains? (:report (domain/compile-domain (counter 5 {} []))) :broken-invariants)))
  (testing "check measured the machine too"
    (is (= :explored (get-in (domain/check broken) [:undeclared-dead-ends :up/machine :status]))))
  (testing "any other error beside it is still refused, with both named"
    (let [stuck (update-in broken [:machines :up/machine] dissoc :terminal)]
      (is (= #{:reachable-violates-invariant :undeclared-dead-end}
             (set (map :reason (:errors (refusal #(domain/compile-domain stuck))))))))
    (let [false-step (assoc-in broken [:laws :up/step] (step-law [:< n 1]))]
      (is (= #{:reachable-violates-invariant :step-violates-law}
             (set (map :reason (:errors (refusal #(domain/compile-domain false-step))))))))))

(deftest a-step-law-a-step-breaks-is-refused
  (let [spec (counter 5 {:up/step (step-law [:< n 2])} [])
        wanted [{:kind :machine :subject [:up/machine :law :up/step :checked-on]
                 :reason :step-violates-law :law :up/step :transition :up/inc
                 :state {:n 2} :input :go}]]
    (is (= wanted (errors spec)))
    (is (= wanted (:errors (refusal #(domain/compile-domain spec)))))
    (testing "the state where the transition is not enabled takes no step"
      (is (= [] (errors (assoc-in spec [:laws :up/step :assert] [:< n 5])))))))

(deftest what-the-walk-did-not-reach-is-not-decided
  (let [far (counter 20 {:up/low (invariant [:< n 15])} [:up/low])
        kept (counter 20 {:up/low (invariant [:<= n 20]) :up/step (step-law [:<= n 20])}
                      [:up/low])]
    (doseq [spec [far kept]]
      (let [{:keys [valid? errors]} (domain/check spec {:exploration-limit 10})]
        (is (false? valid?))
        (is (every? #(= [:law-not-decided 10] ((juxt :reason :explored) %)) errors))))
    (is (= 2 (count (errors kept {:exploration-limit 10}))))
    (is (= [:reachable-violates-invariant] (map :reason (errors far))))
    (is (= [] (errors kept)))
    (testing "a break inside the bound is a break"
      (is (= [:reachable-violates-invariant]
             (map :reason (errors broken {:exploration-limit 5})))))
    (testing "compile-domain does not let it pass, and takes the limit"
      (is (= #{:law-not-decided}
             (set (map :reason (:errors (refusal #(domain/compile-domain
                                                   kept {:exploration-limit 10})))))))
      (is (map? (domain/compile-domain kept {:exploration-limit 21}))))))

(deftest a-law-of-an-operation-on-a-missing-field-is-refused
  (let [law :tickets/seats-add-up
        with (fn [part expression] (assoc-in first-domain/spec [:laws law part] expression))
        missing (fn [variable] [:= [:get [:var variable] :no-such-field] 0])]
    (doseq [[part variable] [[:assert :output] [:assert :input] [:assert :arg0] [:when :input]]]
      (is (= [{:kind :law :subject [:law law part] :reason :unknown-field
               :field :no-such-field :operation :tickets/sell}]
             (map #(select-keys % [:kind :subject :reason :field :operation])
                  (errors (with part (missing variable)))))
          (pr-str part variable)))
    (is (= :hive-domain/invalid
           (:error (refusal #(domain/compile-domain (with :assert (missing :output)))))))
    (testing "the whole argument vector has no fields to miss"
      (is (= [] (errors (with :assert [:not= [:get [:var :args] 0] 7])))))))

(deftest a-state-type-may-be-a-bare-schema-and-a-missing-one-is-named
  (let [schema [:map {:closed true} [:on :up/flag]]
        found {:status :derived :values [{:on false} {:on true}]}]
    (is (= found
           (state-domain/finite-domain {:types {:up/s schema :up/flag :boolean}} :up/s)
           (state-domain/finite-domain {:types {:up/s {:schema schema}
                                                :up/flag {:schema :boolean}}} :up/s))))
  (is (= {:status :unsupported :reason :unknown-type :type :up/nope}
         (state-domain/finite-domain {:types {:up/s :boolean}} :up/nope))))

(deftest a-transition-takes-its-id-and-its-state-from-where-it-stands
  (let [full (counter 5 {:up/step (step-law [:< n 5])} [])
        path [:machines :up/machine :transitions :up/inc]
        short (update-in full path dissoc :id :state)]
    (is (= (domain/normalize full) (domain/normalize short)))
    (is (= [] (errors short)))
    (testing "what is written is kept"
      (is (= :up/other (get-in (domain/normalize (assoc-in full (conj path :state) :up/other))
                               (conj path :state)))))
    (testing "without a state type in the machine nothing is filled"
      (is (not (contains? (get-in (domain/normalize
                                   (update-in short [:machines :up/machine] dissoc :state))
                                  path)
                          :state))))))
