(ns hive-domain.refine-argument-test
  "The arguments of a function `defrefined` generates are named after the
   variables the tree reads. A Clojure parameter has no namespace, so a
   variable that has one is refused, never read under half its name."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.refine.lower :as lower]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private test-ns 'hive-domain.refine-argument-test)

(defn- v [x] [:var x])

(defn- returning
  "The tree that runs `stmt`, which may write `frame`, and returns `result`."
  [result frame stmt]
  {:pre true :post true :frame frame :result result :stmt stmt})

(defn- compiled
  "The function `triple` lowers to, or the `:reason` and `:vars` it is refused
   with."
  ([triple] (compiled triple {}))
  ([triple options]
   (try
     (binding [*ns* (the-ns test-ns)]
       (deref (eval (:form (lower/expansion (gensym "refined") triple
                                            (assoc options :require-stamp :unproven))))))
     (catch clojure.lang.ExceptionInfo e (select-keys (ex-data e) [:reason :vars])))))

(defn- refused [& vars]
  {:reason :refine-lower/namespaced-argument :vars (set vars)})

(deftest an-argument-with-a-namespace-is-refused-by-name
  (testing "a plain name is an argument"
    (is (= 5 ((compiled (returning (v :a) #{} [:skip])) 5))))
  (testing "a variable the tree returns, tests, or only states a premise about"
    (is (= (refused :m/a) (compiled (returning (v :m/a) #{} [:skip]))))
    (is (= (refused :m/a)
           (compiled (returning (v :y) #{:y}
                                [:case [[:> (v :m/a) 3] [:assign {:y 1}]]
                                 [[:<= (v :m/a) 3] [:assign {:y 2}]]]))))
    (is (= (refused :m/a)
           (compiled (assoc (returning (v :a) #{} [:skip]) :pre [:> (v :m/a) 0])))))
  (testing "variables that differ in the namespace alone"
    (is (= (refused :m/a :n/a)
           (compiled (returning [:+ (v :a) (v :m/a) (v :n/a)] #{} [:skip])))))
  (testing "the state an effect of a called operation reads"
    (is (= (refused :m/a)
           (compiled (returning (v :y) #{:y} [:call :user/copy {}])
                     {:contracts {:user/copy {:params [] :pre true :post true :frame #{:y}
                                              :effect {:y (v :m/a)}}}})))))

(deftest a-variable-the-tree-writes-keeps-its-namespace
  (is (= 5 ((compiled (returning (v :m/x) #{:m/x} [:assign {:m/x 5}])))))
  (is (= 7 ((compiled (returning [:+ (v :m/x) (v :x)] #{:m/x} [:assign {:m/x 5}])) 2))
      "beside an argument of the same name without one"))
