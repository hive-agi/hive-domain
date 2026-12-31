(ns hive-domain.lower-bounds-test
  "Schema bounds reach a law's obligation, and no bound is invented for a path
   whose schema does not state one."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.lower.ansatz :as lower]
            [hive-domain.lower.bounds :as bounds]
            [hive-domain.proof :as proof]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def types
  {:t/cents {:schema [:int {:min 0}]}
   :t/small {:schema [:and :t/cents [:int {:max 9}]]}
   :t/loop {:schema :t/loop}
   :t/parcela {:schema [:map {:closed true}
                        [:due :t/cents]
                        [:paid {:optional true} [:int {:min 0 :max 500}]]
                        [:delta :int]
                        [:rank :t/small]
                        [:count nat-int?]
                        [:label :string]
                        [:maybe-paid [:maybe [:int {:min 0}]]]
                        [:inner [:map [:n pos-int?]]]]}})

(defn- at
  [& keys]
  (get (bounds/of-paths types {:state :t/parcela} [(into [:state] keys)])
       (into [:state] keys)))

(deftest bounds-are-read-through-references-and-map-entries
  (is (= {:min 0} (at :due)))
  (is (= {:min 0 :max 500} (at :paid)))
  (is (= {:min 0 :max 9} (at :rank)))
  (is (= {:min 0} (at :count)))
  (is (= {:min 1} (at :inner :n)))
  (testing "a parameter that is itself an integer type"
    (is (= {[:x] {:min 0}} (bounds/of-paths types {:x :t/cents} [[:x]])))))

(deftest an-entry-that-is-a-type-id-alone-is-a-field-of-that-type
  (let [types (assoc types :t/row {:schema [:map :t/cents [:n [:int {:max 5}]]]})
        paths [[:x :t/cents] [:x :n] [:x :missing]]]
    (is (= {[:x :t/cents] {:min 0} [:x :n] {:max 5}}
           (bounds/of-paths types {:x :t/row} paths)))
    (is (= {:reason :path-not-an-integer :paths [[:x :missing]]}
           (bounds/type-refusal types {:x :t/row} {} paths)))))

(deftest no-bound-is-invented
  (is (nil? (at :delta)))
  (is (nil? (at :label)))
  (testing "a value that may be absent is not bounded by its inner schema"
    (is (nil? (at :maybe-paid))))
  (is (nil? (at :missing)))
  (is (nil? (at :due :deeper)))
  (testing "a parameter with no declared type"
    (is (= {} (bounds/of-paths types {} [[:input :due]]))))
  (testing "a type that names itself"
    (is (= {} (bounds/of-paths types {:x :t/loop} [[:x]])))))

(deftest a-method-types-the-variables-a-relation-law-reads
  (is (= {:input :t/cents :arg0 :t/cents :arg1 :t/small :output :t/parcela}
         (bounds/method-params {:signature [:t/cents :t/small] :output :t/parcela})))
  (testing "the argument vector has no single type"
    (is (not (contains? (bounds/method-params {:signature [:t/cents] :output :t/cents})
                        :args)))))

(deftest a-relation-law-is-bounded-by-the-methods-that-bind-it
  (let [one {:signature [:t/cents :t/small] :output :t/parcela}
        paths [[:input] [:arg0] [:arg1] [:output :paid] [:output :delta] [:args]]]
    (is (= {[:input] {:min 0} [:arg0] {:min 0} [:arg1] {:min 0 :max 9}
            [:output :paid] {:min 0 :max 500}}
           (bounds/of-methods types {} [one] paths)))
    (testing "a parameter the law declares keeps its declared type"
      (is (= {[:input] {:min 0 :max 9}}
             (bounds/of-methods types {:input :t/small} [one] [[:input]]))))
    (testing "two methods: the smallest interval holding both"
      (is (= {[:input] {:min 0 :max 500}}
             (bounds/of-methods types {}
                                [{:signature [:t/small] :output :t/cents}
                                 {:signature [[:int {:min 3 :max 500}]] :output :t/cents}]
                                [[:input]]))))
    (testing "a path one method leaves unbounded is not bounded at all"
      (is (= {[:output] {:min 0}}
             (bounds/of-methods types {}
                                [{:signature [:t/small] :output :t/cents}
                                 {:signature [:int] :output :t/cents}]
                                [[:input] [:output]]))))
    (testing "a path no method reaches is not bounded"
      (is (= {} (bounds/of-methods types {} [one] [[:arg2]]))))
    (testing "with no method the law's own params decide"
      (is (= {} (bounds/of-methods types {} [] [[:input]])))
      (is (= {[:x] {:min 0}} (bounds/of-methods types {:x :t/cents} [] [[:x]]))))))

(def ^:private relation-domain
  {:domain/id :rel/v1
   :types {:rel/amount [:int {:min 0}]
           :rel/small [:int {:min 0 :max 9}]
           :rel/delta :int}
   :operations {:rel/top-up {:methods [{:signature [:rel/amount] :output :rel/amount
                                        :law :rel/grows}
                                       {:signature [:rel/small :rel/delta]
                                        :output :rel/amount :law :rel/grows}]}
                :rel/clamp {:input :rel/small :output :rel/small :law :rel/below-ten}}
   :laws {:rel/grows {:assert [:>= [:+ [:var :output] 1] [:var :input]]}
          :rel/below-ten {:assert [:< [:+ [:var :input] [:var :output]] 19]}
          :rel/not-a-relation {:kind :invariant
                               :params {:state :rel/delta}
                               :assert [:>= [:var :input] 0]
                               :targets #{:ansatz}}}
   :machines {}})

(deftest the-obligation-of-a-relation-law-carries-its-method-bounds
  (let [artifact (domain/compile-domain relation-domain)
        obligations (proof/obligations artifact)]
    (testing "one method: its signature and output bound the law"
      (is (= {[:input] {:min 0 :max 9} [:output] {:min 0 :max 9}}
             (:bounds (get obligations :rel/below-ten))))
      (is (= '(=> (>= Int input 0)
                  (=> (<= Int input 9)
                      (=> (>= Int output 0)
                          (=> (<= Int output 9)
                              (< Int (+ input output) 19)))))
             (:prop (lower/lower (get obligations :rel/below-ten))))))
    (testing "two methods: the law is claimed for the values of both"
      (is (= {[:input] {:min 0} [:output] {:min 0}}
             (:bounds (get obligations :rel/grows)))))
    (testing "each method carries the bounds of its own signature"
      (is (= [{[:input] {:min 0} [:output] {:min 0}}
              {[:input] {:min 0 :max 9} [:output] {:min 0}}]
             (mapv #(get-in % [:ansatz :bounds])
                   (get-in artifact [:operations :rel/top-up :methods]))))
      (is (= (:bounds (get obligations :rel/below-ten))
             (get-in artifact [:operations :rel/clamp :ansatz :bounds]))))
    (testing "a law that is not a relation is not typed by any method"
      (is (= {} (:bounds (get obligations :rel/not-a-relation)))))))

(deftest a-relation-law-no-method-binds-states-no-bound
  (let [artifact (domain/compile-domain
                  (assoc relation-domain :operations {}))]
    (is (= {} (:bounds (get (proof/obligations artifact) :rel/grows))))))

(deftest the-obligation-of-a-compiled-law-carries-its-bounds
  (let [artifact (domain/compile-domain
                  {:domain/id :bounds/v1
                   :types {:bounds/cents [:int {:min 0}]
                           :bounds/parcela [:map
                                            [:due :bounds/cents]
                                            [:paid :bounds/cents]
                                            [:delta :int]]}
                   :operations {}
                   :laws {:bounds/settled
                          {:kind :invariant
                           :params {:state :bounds/parcela}
                           :when [:<= [:get [:var :state] :paid]
                                  [:get [:var :state] :due]]
                           :assert [:>= [:- [:get [:var :state] :due]
                                         [:get [:var :state] :paid]]
                                    0]
                           :targets #{:ansatz}}}
                   :machines {}})
        obligation (get (proof/obligations artifact) :bounds/settled)
        seen (atom nil)
        result (proof/attempt {:prove (fn [lowered]
                                        (reset! seen lowered)
                                        {:status :error :error "not run"})}
                              obligation)]
    (is (= {[:state :paid] {:min 0} [:state :due] {:min 0}}
           (:bounds obligation)))
    (is (= :error (:status result)))
    (testing "the backend is handed the theorem with the bounds stated"
      (is (= '[state_paid :- Int state_due :- Int] (:params @seen)))
      (is (= '(=> (>= Int state_paid 0)
                  (=> (>= Int state_due 0)
                      (=> (<= Int state_paid state_due)
                          (>= Int (- state_due state_paid) 0))))
             (:prop @seen))))))
