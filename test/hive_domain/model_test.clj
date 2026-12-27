(ns hive-domain.model-test
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.examples.bazaar :as bazaar]
            [hive-domain.model :as model]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def compiled (delay (domain/compile-domain bazaar/spec)))

(defn- machine []
  (get-in @compiled [:machines :bazaar/parcela-machine]))

(deftest the-plan-carries-what-a-component-builder-needs
  (let [{:keys [state commands invariants liveness]} (model/plan (machine))]
    (is (= :bazaar/parcela state))
    (testing "a command resolves to the methods of the operation it names"
      (is (= {:input :bazaar/payment-command
              :operation :bazaar/apply-payment
              :methods [{:signature [:bazaar/payment-command]
                         :output :bazaar/parcela
                         :handler 'hive-domain.examples.bazaar/apply-payment}]}
             (:pay commands))))
    (testing "invariants and liveness arrive as callable predicates, not names"
      (is (= [:bazaar/nonnegative-balance] (mapv :id invariants)))
      (is (= "bazaar/nonnegative-balance" (:name (first invariants))))
      (is (ifn? (:predicate (first invariants))))
      (is (= [:bazaar/eventually-settled] (mapv :id liveness))))))

(deftest a-machine-with-no-components-is-skipped-never-passed
  (let [result (model/check! (machine))]
    (is (= :skip (:status result)))
    (is (= :no-components (get-in result [:details :reason])))
    (is (= :bazaar/parcela-machine (get-in result [:details :machine])))
    (testing "and the draft it came from declares its properties by name"
      (is (= ["bazaar/nonnegative-balance"] (:safety (model/model-spec (machine)))))
      (is (= ["bazaar/eventually-settled"] (:liveness (model/model-spec (machine))))))))

(deftest an-injected-builder-makes-the-spec-checkable
  (let [components (fn [{:keys [commands invariants]}]
                     (into (mapv :predicate invariants) (keys commands)))
        spec (model/model-spec (machine) {:components components})]
    (is (model/checkable? spec))
    (is (= 2 (count (:components spec))))
    (is (= {:bazaar.parcela/due-cents 10000
            :bazaar.parcela/paid-cents 0
            :bazaar.parcela/status :pendente}
           (:init-state spec)))))

(deftest the-checker-verdict-is-passed-through-untouched
  (let [components (fn [_] [::a-component])
        seen (atom nil)
        check-fn (fn [spec] (reset! seen spec) {:status :fail :details {:counterexample {}}})
        result (model/check! (machine) {:components components :check-fn check-fn})]
    (is (= :fail (:status result)))
    (is (= [::a-component] (:components @seen)))
    (testing "a run-fn reaches the checker as its second argument"
      (is (= :ok (:status (model/check!
                           (machine)
                           {:components components
                            :check-fn (fn [_ run] (run nil))
                            :run-fn (fn [_] {:status :ok :details {}})})))))))

(deftest check-all-answers-for-every-machine
  (let [results (model/check-all! @compiled)]
    (is (= [:bazaar/parcela-machine] (vec (keys results))))
    (is (= :skip (:status (get results :bazaar/parcela-machine))))))
