(ns hive-domain.values-test
  "The backend-neutral enumeration, and its agreement with the TLA lowering
   that delegates to it."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.lower.tla :as tla]
            [hive-domain.values :as values]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- refusal [result]
  (when (map? result) (select-keys result [:reason :limit :size])))

(def ^:private ranged #(vector :int {:min 0 :max %}))

(deftest the-limit-is-inclusive-and-checked-before-building
  (is (= 10000 values/enumeration-limit tla/enumeration-limit))
  (is (= 10000 (count (values/values [:int {:min 1 :max 10000}]))))
  (is (= {:reason :enumeration-limit :limit 10000 :size 10001}
         (refusal (values/values (ranged 10000)))))
  (testing "products multiply, unions add"
    (is (= 10000 (count (values/values [:map {:closed true} [:a (ranged 99)] [:b (ranged 99)]]))))
    (is (= {:reason :enumeration-limit :limit 10000 :size 10100}
           (refusal (values/values [:map {:closed true} [:a (ranged 99)] [:b (ranged 100)]]))))
    (is (= {:reason :enumeration-limit :limit 10000 :size 10002}
           (refusal (values/values [:multi {:dispatch :k}
                                    [:x [:map {:closed true} [:k [:= :x]] [:v (ranged 5000)]]]
                                    [:y [:map {:closed true} [:k [:= :y]] [:v (ranged 5000)]]]])))))
  (testing "a huge product is refused with its exact size"
    (is (= (.pow (biginteger 10000) 8)
           (biginteger (:size (values/values (into [:map {:closed true}]
                                                   (for [i (range 8)] [(keyword (str "f" i)) (ranged 9999)])))))))))

(deftest nested-maps-and-unions-enumerate
  (is (= 12 (count (values/values [:map {:closed true}
                                   [:outer [:map {:closed true} [:inner [:enum :a :b]] [:n (ranged 2)]]]
                                   [:f :boolean]]))))
  (is (= [{:k :x :v 0} {:k :x :v 1} {:k :y :v false} {:k :y :v true}]
         (values/values [:multi {:dispatch :k}
                         [:x [:map {:closed true} [:k [:= :x]] [:v (ranged 1)]]]
                         [:y [:map {:closed true} [:k [:= :y]] [:v :boolean]]]]))))

(deftest a-default-branch-names-no-value
  (let [schema [:multi {:dispatch :k}
                [:a [:map {:closed true} [:k [:= :a]]]]
                [:malli.core/default [:map {:closed true} [:k [:enum :b :c]]]]]
        refused {:status :unsupported :reason :multi-default :schema schema}]
    (is (= refused (values/values schema) (tla/values schema)))
    (is (= refused (values/values [:map {:closed true} [:t schema]])))))

(deftest an-over-limit-field-beside-an-any-field-reports-the-limit
  (is (= :enumeration-limit
         (:reason (values/values [:map {:closed true} [:big (ranged 20000)] [:x :any]])))))

(deftest a-map-without-entries-is-read-not-thrown-on
  ;; Malli's form of [:map] and [:map {}] is the bare keyword :map.
  (is (= {:status :unsupported :reason :open-map :schema [:map]} (values/values [:map])))
  (is (= :open-map (:reason (values/values [:map {}]))))
  (is (= :open-map (:reason (values/values :map))))
  (is (= [{}] (values/values [:map {:closed true}])))
  (is (= (values/values [:map]) (tla/values [:map]))))

(deftest the-tla-lowering-answers-exactly-what-values-answers
  (doseq [schema [(ranged 10000) [:int {:min 1 :max 10000}] [:enum :a :b] :boolean :any
                  [:string] [:map [:a :boolean]] [:map {:closed true} [:a {:optional true} :boolean]]
                  [:int {:min 5 :max 4}] [:not-a-real-schema-type]
                  [:map {:closed true} [:big (ranged 20000)] [:x :any]]]]
    (is (= (values/values schema) (tla/values schema)) (pr-str schema))))
