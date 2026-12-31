(ns hive-domain.compat-statement-test
  "What the two halves are stated for: a caller that can call, and the bounds of
   the fields they read."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.compat :as compat]
            [hive-domain.compat.call :as call]
            [hive-domain.compat-pairs :as pairs]
            [hive-domain.compat-field-pairs :as fields]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- v [x] [:var x])

(defn- caller-of
  "A caller of three parameters from 0 to `top` with the precondition `pre`."
  [top pre]
  {:params {:x :q/k :y :q/k :z :q/k} :types {:q/k {:schema [:int {:min 0 :max top}]}} :pre pre})

(defn- impossible? [top pre] (call/impossible? (caller-of top pre)))

(deftest a-contradiction-between-conjuncts-is-seen-within-the-limit
  (let [two [:and [:< (v :x) (v :y)] [:< (v :y) (v :x)]]
        three [:and [:< (v :x) (v :y)] [:< (v :y) (v :z)] [:< (v :z) (v :x)]]]
    (is (= 10000 call/valuation-limit))
    (testing "100 values each of two parameters are tried, 101 are not"
      (is (true? (impossible? 99 two)))
      (is (false? (impossible? 100 two))))
    (testing "21 values each of three are, 22 are not"
      (is (true? (impossible? 20 three)))
      (is (false? (impossible? 21 three))))))

(deftest a-conjunct-that-never-holds-is-seen-beside-others-too-large-to-try
  (doseq [pre [[:and false [:> (v :x) 1] [:> (v :y) 1]]
               [:and [:> (v :x) 1] [:and [:> (v :y) 1] [:> (v :z) 200]]]]]
    (testing (pr-str pre)
      (is (true? (impossible? 200 pre)))
      (let [side (caller-of 200 pre)]
        (is (= {:reason :no-possible-call}
               (:refusal (first (compat/compatibility-obligations
                                 side (assoc side :pre true)))))))))
  (is (false? (impossible? 200 [:and true [:> (v :x) 1] [:> (v :y) 1]]))))

(deftest a-provider-that-can-never-end-is-refused
  (let [types {:q/mid {:schema [:int {:min 0 :max 3}]} :q/int {:schema :int}}
        side (fn [type-id pre post] {:params {:n type-id} :types types :pre pre :post post})
        refusals (fn [required provided]
                   (mapv :refusal (compat/compatibility-obligations required provided)))
        wants-two (side :q/mid [:>= (v :n) 2] [:>= (v :n) 2])]
    (testing "one that promises another value for a parameter than the caller gives"
      (is (= [nil {:reason :no-possible-end}]
             (refusals wants-two (side :q/mid true [:= (v :n) 0])))))
    (testing "also when it is the caller's type that says what is given"
      (is (= [nil {:reason :no-possible-end}]
             (refusals (assoc (side :q/high true [:>= (v :n) 2])
                              :types (assoc types :q/high {:schema [:int {:min 2 :max 3}]}))
                       (side :q/mid true [:= (v :n) 0])))))
    (testing "one whose own promise holds nowhere"
      (is (= [nil {:reason :no-possible-end}]
             (refusals (side :q/mid true [:>= (v :result) 2])
                       (side :q/mid true [:> (v :n) 3])))))
    (testing "not one that can end for some of the calls"
      (is (= [nil nil] (refusals wants-two (side :q/mid true [:<= (v :n) 2])))))
    (testing "nor is it seen where a type has no finite bounds"
      (is (= [nil nil] (refusals (side :q/int [:>= (v :n) 2] [:>= (v :n) 2])
                                 (side :q/int true [:= (v :n) 0])))))))

(deftest an-end-is-looked-for-among-the-answers-too
  (let [refusals (fn [post]
                   (map :refusal
                        (compat/compatibility-obligations
                         {:params {} :post [:>= (v :result) 0]}
                         {:params {} :types {:q/mid {:schema [:int {:min 0 :max 3}]}}
                          :output :q/mid :post post})))]
    (is (= [nil {:reason :no-possible-end}] (refusals [:> (v :result) 3])))
    (is (= [nil nil] (refusals [:>= (v :result) 3])))))

(deftest an-end-is-looked-for-in-the-parameters-and-the-answer-together
  (let [refusals (fn [{:keys [top pre promise]}]
                   (let [side {:params {:n :q/n} :output :q/n
                               :types {:q/n {:schema [:int {:min 0 :max top}]}}}]
                     (map :refusal (compat/compatibility-obligations
                                    (assoc side :pre pre :post [:>= (v :result) 100])
                                    (assoc side :post promise)))))
        refused [nil {:reason :no-possible-end}]
        plus (fn [k] [:= (v :result) [:+ (v :n) k]])]
    (testing "a promise that no pair of a parameter and an answer keeps"
      (is (= refused (refusals {:top 3 :pre true :promise (plus 5)})))
      (is (= [nil nil] (refusals {:top 3 :pre true :promise (plus 3)}))))
    (testing "one that only the calls keep that the caller never makes"
      (is (= refused (refusals {:top 3 :pre [:>= (v :n) 1] :promise (plus 3)}))))
    (testing "100 values each of the two are tried, 101 are not"
      (is (= refused (refusals {:top 99 :pre true :promise (plus 100)})))
      (is (= [nil nil] (refusals {:top 100 :pre true :promise (plus 101)}))))
    (testing "what the parameters rule out alone is seen beside a promise too large to try"
      (is (= refused (refusals {:top 200 :pre [:>= (v :n) 2]
                                :promise [:and [:<= (v :n) 1] (plus 0)]}))))))

(deftest one-possible-end-is-enough-to-state-the-pair
  (let [side (fn [pre post] {:params {:n :q/mid} :types {:q/mid {:schema [:int {:min 0 :max 3}]}}
                             :pre pre :post post})]
    (testing "n = 1 can end, so nothing is said of the calls n = 2 and n = 3"
      (is (= [nil nil]
             (map :refusal (compat/compatibility-obligations
                            (side [:>= (v :n) 1] [:>= (v :n) 1])
                            (side true [:<= (v :n) 1]))))))))

(deftest the-bounds-of-a-field-are-those-of-the-narrower-side
  (let [types {:q/high {:schema [:map [:n [:int {:min 2 :max 3}]]]}
               :q/wide {:schema [:map [:n [:int {:min 0 :max 9}]]]}}
        field [:get (v :x) :n]
        [pre post] (compat/compatibility-obligations
                    {:params {:x :q/high} :types types :post [:>= (v :result) 2]}
                    {:params {:x :q/wide} :types types :pre [:>= field 1]
                     :post [:= (v :result) field]})]
    (is (= [:ready-to-lower :ready-to-lower] (map :status [pre post])))
    (is (= {[:x :n] {:min 2 :max 3}} (:bounds pre) (:bounds post)))))

(deftest a-field-of-what-has-no-type-is-refused-by-name
  (doseq [[id {:keys [why paths halves required provided domain]}] fields/without-a-type]
    (testing (str id ": " why)
      (let [refused {:reason :path-not-an-integer :paths paths}]
        (is (= (map #(when (halves %) refused) [:pre :post])
               (map :refusal (compat/compatibility-obligations required provided)))))
      (is (false? (:lowerable? (compat/check-compatibility {:lower true} required provided))))
      (is (seq (:counterexamples
                (compat/check-compatibility {:model domain} required provided)))
          "the pair does not fit")))
  (testing "a field whose type says what it holds is stated"
    (let [{:keys [required provided]} (:field-of-a-typed-parameter pairs/compatible-too)]
      (is (true? (:lowerable? (compat/check-compatibility {:lower true} required provided)))))
    (doseq [[id {:keys [bounds required provided]}] fields/with-a-type]
      (testing id
        (is (true? (:lowerable? (compat/check-compatibility {:lower true} required provided))))
        (is (= bounds (map :bounds (compat/compatibility-obligations required provided)))))))
  (testing "one field under a quantified key that is no integer is enough"
    (let [side {:params {:x :q/two} :types {:q/two {:schema [:map [:n :int] [:m :double]]}}
                :pre [:every [:k [:literal [:n :m]]] [:> [:get (v :x) (v :k)] 0]]}]
      (is (= {:reason :path-not-an-integer :paths [[:x :m]]}
             (:refusal (first (compat/compatibility-obligations side side)))))))
  (testing "what the precondition says of such a field is not carried past the call"
    (let [side {:params [:x :y] :post [:>= (v :y) (v :y)]}]
      (is (= [{:reason :path-not-an-integer :paths [[:x :n]]} nil]
             (map :refusal (compat/compatibility-obligations
                            (assoc side :pre [:>= [:get (v :x) :n] (v :y)]) side))))))
  (testing "a type id no table defines is told before the field of it"
    (let [side {:params {:x :q/missing} :pre [:> [:get (v :x) :n] 0]}]
      (is (= {:reason :undefined-type :type :q/missing}
             (:refusal (first (compat/compatibility-obligations side side))))))))

(deftest a-model-without-the-fields-an-assertion-reads-answers-a-reason
  (let [results (fn [domain {:keys [required provided]}]
                  (vals (:results (compat/check-compatibility {:model domain} required provided))))
        typed (:typed-by-the-caller-alone fields/with-a-type)]
    #?(:clj
       (testing "no state of the domain has the field, so none decides"
         (is (= [{:status :unsupported :checked :model :reason :assertion-not-evaluated
                  :refusal {:reason :assertion-not-evaluated :state {:x 0} :paths [[:x :n]]}}
                 {:status :checked :checked :model}]
                (map #(dissoc % :law) (results [0 1] typed))))))
    (testing "a field without a type keeps the reason of its refusal"
      (is (= {:reason :path-not-an-integer :paths [[:x :n]]}
             (:refusal (first (results [0 1] (:in-the-precondition fields/without-a-type)))))))
    (testing "a state that breaks the half is found behind one that does not decide"
      (is (= {:x {:n 0.5}}
             (:counterexample (first (results {:x [0 {:n 0.5}]} typed))))))
    (testing "a domain that has the field decides"
      (is (= [:checked :checked] (map :status (results {:x [{:n 0} {:n 1}]} typed)))))))
