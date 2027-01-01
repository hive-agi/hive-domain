(ns hive-domain.counterexample-test
  "`counterexamples` names the inputs that break a law, and refuses by name
   where it cannot try them all."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.counterexample :as counterexample]
            [hive-domain.core :as domain]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private spec
  "A hall that sells seats, and an addition of two small numbers."
  {:domain/id :tickets/v1
   :types {:tickets/seats [:int {:min 0 :max 2}]
           :tickets/request [:map {:closed true}
                             [:free :tickets/seats]
                             [:wanted [:int {:min 1 :max 2}]]]
           :tickets/answer [:map {:closed true} [:free :int] [:sold :int]]
           :tickets/number :int}
   :operations {:tickets/sell {:input :tickets/request
                               :output :tickets/answer
                               :law :tickets/seats-add-up}
                :tickets/add {:input [:tickets/seats :tickets/seats]
                              :output :tickets/number
                              :law :tickets/adds-second}
                :tickets/double {:input :tickets/number
                                 :output :tickets/number
                                 :law :tickets/grows}}
   :laws {:tickets/seats-add-up
          {:assert [:= [:+ [:get [:var :output] :free] [:get [:var :output] :sold]]
                    [:get [:var :input] :free]]}
          :tickets/adds-second
          {:when [:> [:var :arg1] 0]
           :assert [:= [:var :output] [:+ [:var :arg0] [:var :arg1]]]}
          :tickets/grows {:assert [:>= [:var :output] [:var :input]]}
          :tickets/unused {:assert [:= [:var :output] [:var :input]]}
          :tickets/state-law {:kind :invariant
                              :params {:state :tickets/request}
                              :assert [:>= [:get [:var :state] :free] 0]}}})

(defn- sell [{:keys [free wanted]}]
  (let [sold (min free wanted)]
    {:free (- free sold) :sold sold}))

(defn- careless-sell [{:keys [free wanted]}]
  {:free (max 0 (- free wanted)) :sold wanted})

(defn- refusal
  "The ex-data of what `counterexamples` throws, or nil."
  [spec law f]
  (try (counterexample/counterexamples spec law f)
       nil
       (catch clojure.lang.ExceptionInfo error (ex-data error))))

(deftest the-inputs-that-break-a-law-are-listed
  (is (= [] (counterexample/counterexamples spec :tickets/seats-add-up sell)))
  (is (= [{:free 0 :wanted 1} {:free 0 :wanted 2} {:free 1 :wanted 2}]
         (counterexample/counterexamples spec :tickets/seats-add-up careless-sell)))
  (testing "an answer the law cannot be read on breaks it"
    (is (= 6 (count (counterexample/counterexamples spec :tickets/seats-add-up
                                                    (constantly nil)))))))

(deftest several-arguments-are-shown-as-a-vector
  (is (= [] (counterexample/counterexamples spec :tickets/adds-second +)))
  (testing "only inputs under the law's :when count"
    (is (= [[0 1] [0 2] [1 1] [1 2] [2 1] [2 2]]
           (counterexample/counterexamples spec :tickets/adds-second -)))))

(deftest what-cannot-be-tried-is-refused-by-name
  (is (= :hive-domain/unknown-law (:error (refusal spec :tickets/absent identity))))
  (is (= :hive-domain/not-a-relation (:error (refusal spec :tickets/state-law identity))))
  (is (= ::counterexample/no-operation (:error (refusal spec :tickets/unused identity))))
  (testing "a type without bounds is named with the reason"
    (let [data (refusal spec :tickets/grows identity)]
      (is (= [::counterexample/inputs-not-listed :tickets/number :unbounded-integer]
             [(:error data) (:type data) (get-in data [:refusal :reason])]))))
  (testing "two arguments that have too many values together"
    (let [wide (assoc-in spec [:types :tickets/seats] [:int {:min 0 :max 199}])
          data (refusal wide :tickets/adds-second +)]
      (is (= [::counterexample/inputs-not-listed :enumeration-limit]
             [(:error data) (get-in data [:refusal :reason])]))))
  (testing "one law over operations that take different inputs"
    (let [shared (assoc-in spec [:operations :tickets/add :law] :tickets/grows)
          data (refusal shared :tickets/grows +)]
      (is (= [::counterexample/several-operations [:tickets/add :tickets/double]]
             [(:error data) (:operations data)])))))

(deftest a-function-that-throws-names-the-input
  (is (= [::counterexample/function-threw {:free 0 :wanted 1}]
         ((juxt :error :input)
          (refusal spec :tickets/seats-add-up
                   (fn [{:keys [free] :as request}]
                     (if (zero? free)
                       (throw (IllegalStateException. "no seats"))
                       (sell request))))))))

(deftest an-error-names-the-input-too
  (doseq [[kind f] {AssertionError (fn [_] (assert false "no seats"))
                    StackOverflowError (fn deeper [request] (inc (deeper request)))}]
    (let [error (try (counterexample/counterexamples spec :tickets/seats-add-up f)
                     (catch Throwable error error))]
      (is (= [::counterexample/function-threw {:free 0 :wanted 1}]
             ((juxt :error :input) (ex-data error))))
      (is (instance? kind (ex-cause error)))))
  (testing "an error that is about the JVM or the thread passes as it is"
    (is (thrown? OutOfMemoryError
                 (counterexample/counterexamples
                  spec :tickets/seats-add-up (fn [_] (throw (OutOfMemoryError. "heap"))))))
    (is (thrown? ThreadDeath
                 (counterexample/counterexamples
                  spec :tickets/seats-add-up (fn [_] (throw (ThreadDeath.))))))))

(defn- counter-spec
  "One operation over small numbers. `methods` are [type law] pairs, in
   dispatch order; `:small` is 0..1, `:large` 2..3 and `:any` 0..3."
  [& methods]
  {:domain/id :counter/v1
   :types {:counter/small [:int {:min 0 :max 1}]
           :counter/large [:int {:min 2 :max 3}]
           :counter/any [:int {:min 0 :max 3}]
           :counter/number :int}
   :operations {:counter/step
                {:methods (mapv (fn [[type law]]
                                  {:signature [type] :output :counter/number :law law})
                                methods)}}
   :laws {:counter/grows {:assert [:> [:var :output] [:var :input]]}
          :counter/same {:assert [:= [:var :output] [:var :input]]}}})

(deftest every-method-that-names-the-law-is-tried
  (let [spec (counter-spec [:counter/small :counter/grows]
                           [:counter/large :counter/grows])]
    (is (= [0 1 2 3] (counterexample/counterexamples spec :counter/grows identity)))
    (is (= [3] (counterexample/counterexamples spec :counter/grows #(if (= 3 %) 0 (inc %)))))))

(deftest an-input-counts-for-the-method-dispatch-sends-it-to
  (testing "a method before it takes 0 and 1"
    (let [spec (counter-spec [:counter/small :counter/grows]
                             [:counter/any :counter/same])]
      (is (= [2 3] (counterexample/counterexamples spec :counter/same inc)))
      (is (= [0 1] (counterexample/counterexamples spec :counter/grows identity)))))
  (testing "a method after it takes nothing away"
    (let [spec (counter-spec [:counter/any :counter/same]
                             [:counter/small :counter/grows])]
      (is (= [0 1 2 3] (counterexample/counterexamples spec :counter/same inc)))))
  (testing "f is not called with an input of another method"
    (let [spec (counter-spec [:counter/small :counter/grows]
                             [:counter/any :counter/same])
          called (atom [])]
      (counterexample/counterexamples spec :counter/same #(do (swap! called conj %) %))
      (is (= [2 3] @called)))))

(deftest the-inputs-are-those-the-dispatch-facet-sends-there
  (let [spec (-> (counter-spec)
                 (assoc-in [:operations :counter/step :methods]
                           (mapv (fn [[signature law]]
                                   {:signature signature :output :counter/number :law law})
                                 [[[:counter/small :counter/any] :counter/grows]
                                  [[:counter/any] :counter/grows]
                                  [[:counter/any :counter/small] :counter/same]
                                  [[:counter/any :counter/any] :counter/grows]])))
        dispatch (get-in (domain/compile-domain spec {:facets [:dispatch]})
                         [:operations :counter/step :runtime :dispatch])
        sent-to (fn [law]
                  (set (for [args (concat (for [a (range 4)] [a])
                                          (for [a (range 4) b (range 4)] [a b]))
                             :when (= law (:law (dispatch args)))]
                         args)))
        tried (fn [law]
                (let [called (atom [])]
                  (counterexample/counterexamples
                   spec law (fn [& args] (swap! called conj (vec args)) 0))
                  @called))]
    (doseq [law [:counter/grows :counter/same]]
      (is (= (sent-to law) (set (tried law))))
      (is (apply distinct? (tried law))))))

(deftest no-input-is-listed-twice
  (let [spec (counter-spec [:counter/small :counter/grows]
                           [:counter/any :counter/grows])]
    (is (= [0 1 2 3] (counterexample/counterexamples spec :counter/grows identity)))))

(deftest operations-that-dispatch-differently-take-different-inputs
  (let [spec (counter-spec [:counter/small :counter/grows]
                           [:counter/any :counter/same])
        spec (assoc-in spec [:operations :counter/keep]
                       {:input :counter/any :output :counter/number :law :counter/same})
        data (refusal spec :counter/same identity)]
    (is (= [::counterexample/several-operations [:counter/keep :counter/step]]
           [(:error data) (:operations data)]))))
