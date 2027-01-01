(ns hive-domain.refine-assigned-test
  "A variable a tree writes has no value before the write, so a read that can
   come first is refused, with the variables and the paths of the reads."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.refine.lower :as lower]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- v [x] [:var x])
(defn- set-to [x e] [:assign {x e}])
(defn- then [s1 s2] [:seq s1 true s2])
(defn- choose [s1 s2] [:case [[:> (v :a) 0] s1] [[:<= (v :a) 0] s2]])
(defn- repeated [guard variant body] [:loop {:guard guard :inv true :variant variant :body body}])

(def ^:private contracts
  {:user/five {:params [] :pre true :post true :frame #{:x} :effect {:x 5}}
   :user/five-ns {:params [] :pre true :post true :frame #{:m/y} :effect {:m/y 5}}
   :user/more-ns {:params [] :pre true :post true :frame #{:m/y} :effect {:m/y [:+ (v :m/y) 1]}}
   :user/copy {:params [] :pre true :post true :frame #{:y} :effect {:y (v :x)}}
   :user/dec {:params [:k] :pre true :post true :frame #{} :result [:- (v :k) 1]
              :impl 'clojure.core/dec}
   :user/peek {:params [] :pre true :post true :frame #{} :result (v :x)
               :impl 'clojure.core/vector}})

(defn- frame-of
  "The variables of this test that `stmt` or a contract it calls names."
  [stmt]
  (let [named (fn [x] (set (filter keyword? (tree-seq coll? seq x))))]
    (into #{} (filter #{:x :y :z :m/y})
          (into (named stmt) (named (vals (select-keys contracts (named stmt))))))))

(defn- outcome
  "What the function of the tree that runs `stmt` and returns `result` answers
   for `args`, or the data of its refusal."
  [stmt result & args]
  (try
    (binding [*ns* (the-ns 'hive-domain.refine-assigned-test)]
      (apply (eval (:form (lower/expansion
                           (gensym "assigned")
                           {:pre true :post true :frame (frame-of stmt) :result result :stmt stmt}
                           {:contracts contracts :require-stamp :unproven})))
             args))
    (catch clojure.lang.ExceptionInfo e (select-keys (ex-data e) [:reason :vars :reads]))))

(defn- early [vars & paths]
  {:reason :refine-lower/read-before-write :vars vars
   :reads (mapv (fn [path] {:path path :vars vars}) paths)})

(deftest a-read-that-can-come-before-the-write-is-refused
  (doseq [[label stmt result paths]
          [["the right side of the write itself" (set-to :x [:+ (v :x) 1]) (v :x) [[]]]
           ["the first statement of a seq"
            (then (set-to :y (v :x)) (set-to :x 0)) (v :y) [[1]]]
           ["one arm of a case" (choose (set-to :x 1) [:skip]) (v :x) [[:result]]]
           ["the other arm" (choose [:skip] (set-to :x 1)) (v :x) [[:result]]]
           ["the statement after a case"
            (then (choose (set-to :x 1) [:skip]) (set-to :y (v :x))) (v :y) [[3]]]
           ["a guard of a case"
            [:case [[:> (v :x) 0] (set-to :x 1)] [[:<= (v :x) 0] (set-to :x 2)]] (v :x) [[]]]
           ["a loop body that may run no time"
            (then (set-to :z (v :a))
                  (repeated [:> (v :z) 0] (v :z) [:assign {:z [:- (v :z) 1] :x 1}]))
            (v :x) [[:result]]]
           ["the guard of a loop" (repeated [:> (v :x) 0] 0 (set-to :x 0)) 1 [[]]]
           ["the variant of a loop" (repeated [:> (v :a) 0] (v :x) (set-to :x 0)) 1 [[]]]
           ["the body of a loop, before its own write"
            (repeated [:> (v :a) 0] 0 (set-to :x (v :x))) 1 [[:body]]]
           ["an argument of a call" [:call :user/dec {:k (v :x)} :into :x] (v :x) [[]]]
           ["the effect of a call" (then [:call :user/copy {}] (set-to :x 0)) (v :y) [[1]]]
           ["the result of a contract" [:call :user/peek {} :into :x] (v :x) [[]]]
           ["under weaken and strengthen"
            [:weaken true [:strengthen true (set-to :x (v :x))]] (v :x) [[2 2]]]
           ["every read, in the order of the tree"
            (then (set-to :y (v :x)) (choose (set-to :x (v :x)) [:skip])) (v :x)
            [[1] [3 1] [:result]]]]]
    (testing label
      (is (= (apply early #{:x} paths) (outcome stmt result))))))

(deftest a-read-after-the-write-is-accepted
  (testing "both arms write"
    (is (= 1 (outcome (choose (set-to :x 1) (set-to :x 2)) (v :x) 3)))
    (is (= 2 (outcome (choose (set-to :x 1) (set-to :x 2)) (v :x) 0))))
  (testing "one arm writes by the effect of a call"
    (is (= 5 (outcome (choose [:call :user/five {}] (set-to :x 2)) (v :x) 3))))
  (testing "written before a loop that may run no time"
    (is (= 0 (outcome (then (set-to :x (v :a))
                            (repeated [:> (v :x) 0] (v :x) (set-to :x [:- (v :x) 1])))
                      (v :x) 4))))
  (testing "written by :into, then read"
    (is (= 6 (outcome (then [:call :user/dec {:k (v :a)} :into :x] (set-to :y [:* 2 (v :x)]))
                      (v :y) 4))))
  (testing "a simultaneous assignment reads what an earlier one wrote"
    (is (= 21 (outcome (then [:assign {:x 1 :y 2}] [:assign {:x (v :y) :y (v :x)}])
                       [:+ [:* 10 (v :x)] (v :y)]))))
  (testing "P, Q, a midpoint and an invariant are not reads of the program"
    (is (= 1 (outcome [:seq [:skip] [:>= (v :x) 0] (set-to :x 1)] (v :x))))))

(deftest what-the-effect-of-a-contract-writes-is-written
  (testing "a namespaced variable only an effect writes is no argument"
    (is (= 5 (outcome [:call :user/five-ns {}] (v :m/y))))
    (is (= 6 (outcome (then [:call :user/five-ns {}] [:call :user/more-ns {}]) (v :m/y)))))
  (testing "read before the effect writes it, it is an input, which cannot have a namespace"
    (doseq [stmt [[:call :user/more-ns {}] (choose [:call :user/five-ns {}] [:skip])]]
      (is (= {:reason :refine-lower/namespaced-argument :vars #{:m/y}} (outcome stmt (v :m/y))))))
  (testing "a plain variable only an effect writes stays an argument"
    (is (= 5 (outcome [:call :user/five {}] (v :x) 9)))
    (is (= 9 (outcome (choose [:call :user/five {}] [:skip]) (v :x) 0 9)))))

(deftest a-call-writes-its-effect-and-not-its-whole-frame
  (let [half {:params [] :pre true :post true :frame #{:m/y :m/z} :effect {:m/y 5}}
        triple (fn [result] {:pre true :post true :frame #{:m/y :m/z} :result result
                             :stmt [:call :user/half {}]})
        lowered (fn [result]
                  (try (:stamps (lower/expansion 'half (triple result)
                                                 {:contracts {:user/half half}
                                                  :require-stamp :unproven}))
                       :lowered
                       (catch clojure.lang.ExceptionInfo e
                         (select-keys (ex-data e) [:reason :vars]))))]
    (is (= {:reason :refine-lower/namespaced-argument :vars #{:m/z}}
           (lowered (v :m/y)) (lowered (v :m/z)))
        "z is in the frame of the contract, and nothing gives it a value"))
  (testing "a variable a statement writes later"
    (is (= {:reason :refine-lower/read-before-write :vars #{:z}}
           (select-keys (let [contract {:params [] :pre true :post true :frame #{:y :z}
                                        :effect {:y 5}}]
                          (try (lower/expansion
                                'half {:pre true :post true :frame #{:y :z} :result (v :y)
                                       :stmt (then [:call :user/half {}]
                                                   (set-to :z [:+ (v :z) 1]))}
                                {:contracts {:user/half contract} :require-stamp :unproven})
                               (catch clojure.lang.ExceptionInfo e (ex-data e))))
                        [:reason :vars])))))
