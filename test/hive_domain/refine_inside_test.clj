(ns hive-domain.refine-inside-test
  "Every write that the types do not already keep inside the type of its
   variable has a row that says so, and no other write has one."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.bootstrap :as boot]
            [hive-domain.core :as domain]
            [hive-domain.examples.refine :as rf]
            [hive-domain.proof :as proof]
            [hive-domain.refine.lower :as lower]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- v [x] [:var x])
(defn- up-to [n] {:schema [:int {:min 0 :max n}]})

(def ^:private spec
  {:domain/id :refine/inside :domain/version "1"
   :types {:t/low (up-to 1) :t/small (up-to 3) :t/wide (up-to 6) :t/flag {:schema :boolean}
           :t/any-int {:schema :int} :t/maybe {:schema [:maybe [:int {:min 0 :max 3}]]}
           :t/pq {:schema [:enum :p :q]} :t/pqr {:schema [:enum :p :q :r]}
           :t/r {:schema [:enum :r]} :t/loose {:schema :any}}
   :laws {} :machines {} :operations {}})

(def ^:private types (:types (domain/normalize spec)))

(defn- tree
  ([stmt] (tree true stmt))
  ([pre stmt] {:pre pre :post true :frame #{:x :y} :result 0 :stmt stmt}))

(defn- rows
  "Id -> what the row of a write says, for `stmt` under `vars`."
  ([vars triple] (rows vars nil triple))
  ([vars contracts triple]
   (into {} (keep (fn [[id {:keys [rule expression refusal]}]]
                    (when (= :inside rule) [id (or expression (:reason refusal))])))
         (rf/all-obligations {:types types :vars vars :contracts contracts} triple))))

(defn- said
  "What the one row of `x := value` says of the value, nil when there is none."
  [vars value]
  (when-let [[[_ row]] (seq (rows (merge {:x :t/low} vars) (tree [:assign {:x value}])))]
    (if (vector? row) (nth row 2) row)))

(deftest a-value-the-types-keep-inside-has-no-row
  (doseq [[label x a value] [["the same type" :t/small :t/small (v :a)]
                             ["a narrower type" :t/wide :t/small (v :a)]
                             ["a literal" :t/low :t/small 1]
                             ["arithmetic that stays inside" :t/wide :t/small [:+ (v :a) 3]]
                             ["a product" :t/wide :t/small [:* 2 (v :a)]]
                             ["the least of two" :t/low :t/small [:min (v :a) 1]]
                             ["an unbounded integer" :t/any-int :t/small [:- (v :a) 9]]
                             ["a member" :t/pqr :t/pq (v :a)]
                             ["a comparison" :t/flag :t/small [:< (v :a) 2]]
                             ["both branches" :t/low :t/small [:if [:< (v :a) 2] 0 1]]
                             ["anything" :t/loose :t/maybe (v :a)]]]
    (is (nil? (said {:x x :a a} value)) label)))

(deftest a-value-that-can-be-outside-has-a-row
  (doseq [[label x a value inside]
          [["a wider type" :t/low :t/small (v :a) [:<= (v :a) 1]]
           ["a step out of the type" :t/small :t/small [:- (v :a) 1] [:>= [:- (v :a) 1] 0]]
           ["both ends" :t/low :t/any-int (v :a) [:and [:>= (v :a) 0] [:<= (v :a) 1]]]
           ["a literal outside" :t/low :t/small 7 false]
           ["another member" :t/pq :t/pqr (v :a) [:in (v :a) #{:p :q}]]
           ["no member" :t/pq :t/r (v :a) false]
           ["one branch" :t/low :t/small [:if [:< (v :a) 2] (v :a) 0]
            [:if [:< (v :a) 2] [:<= (v :a) 1] true]]]]
    (is (= inside (said {:x x :a a} value)) label)))

(deftest a-value-that-cannot-be-compared-is-refused
  (doseq [[x a] [[:t/low :t/maybe] [:t/maybe :t/small] [:t/pq :t/loose]]]
    (is (= :value-not-comparable-with-type (said {:x x :a a} (v :a))) (pr-str [x a])))
  (is (= [:refine-lower/refused-condition :value-not-comparable-with-type]
         (try (lower/expansion 'f (tree [:assign {:x (v :a) :y 0}])
                               {:domain spec :require-stamp :unproven
                                :vars {:x :t/low :y :t/low :a :t/maybe}})
              (catch clojure.lang.ExceptionInfo e
                [(:reason (ex-data e)) (:reason (:refusal (ex-data e)))])))))

(deftest a-nil-in-a-literal-collection-counts-at-every-place
  (let [quantified (fn [op elements body] [op [:e [:literal elements]] body])
        less [:< (v :e) 2]]
    (doseq [op [:some :every]
            elements [[nil 1] [1 nil] [nil true] [true nil] [nil nil]]]
      (is (= :value-not-comparable-with-type
             (said {:x :t/flag} (quantified op elements less)))
          (pr-str op elements)))
    (testing "without one, or where a nil has an answer, the value is written as before"
      (doseq [[elements body] [[[0 1] less] [[nil 1] [:= (v :e) 1]] [[true false] (v :e)]]]
        (is (nil? (said {:x :t/flag} (quantified :some elements body)))
            (pr-str elements body))))
    (testing "the tree is refused, and not proven for a function that throws"
      (is (= [:refine-lower/refused-condition :value-not-comparable-with-type]
             (try (lower/expansion 'f (tree [:assign {:x (quantified :every [nil 1] less) :y 0}])
                                   {:domain spec :require-stamp :unproven
                                    :vars {:x :t/flag :y :t/low}})
                  (catch clojure.lang.ExceptionInfo e
                    [(:reason (ex-data e)) (:reason (:refusal (ex-data e)))])))))))

(def ^:private contracts
  {:user/fill {:params [:k] :pre true :post true :frame #{:x} :effect {:x [:+ (v :k) 1]}
               :result (v :k) :impl 'clojure.core/identity}})

(deftest every-kind-of-write-has-its-row-at-its-place
  (let [vars {:x :t/low :y :t/low :a :t/small :k :t/low}
        out [:<= (v :a) 1]
        write [:assign {:x (v :a)}]]
    (doseq [[label triple expected]
            [["an assignment, with P" (tree [:< (v :a) 2] write)
              {:refine/s.inside [:implies [:< (v :a) 2] out]}]
             ["two variables, one row" (tree [:assign {:x (v :a) :y (v :a)}])
              {:refine/s.inside [:implies true [:and out out]]}]
             ["in a seq, from its midpoint" (tree [:seq write [:> (v :a) 0] write])
              {:refine/s.1.inside [:implies true out]
               :refine/s.3.inside [:implies [:> (v :a) 0] out]}]
             ["in a case, with its guard"
              (tree [:case [[:< (v :a) 2] write] [[:>= (v :a) 2] [:skip]]])
              {:refine/s.1.inside [:implies [:and true [:< (v :a) 2]] out]}]
             ["in a loop, from I and the guard"
              (tree [:loop {:guard [:> (v :a) 0] :inv [:< (v :a) 3] :variant 0 :body write}])
              {:refine/s.inv.inside [:implies [:and [:< (v :a) 3] [:> (v :a) 0]] out]}]
             ["under weaken and strengthen" (tree [:weaken [:< (v :a) 3] [:strengthen true write]])
              {:refine/s.2.2.inside [:implies [:< (v :a) 3] out]}]
             ["the effect, the result and the argument of a call"
              (tree [:call :user/fill {:k (v :a)} :into :y])
              {:refine/s.inside [:implies true [:and out [:<= [:+ (v :a) 1] 1] out]]}]]]
      (is (= expected (rows vars contracts triple)) label))))

(deftest the-row-is-required-and-refutes
  (let [triple {:pre true :post [:<= (v :refine/ret) 1] :frame #{:x} :result (v :x)
                :stmt [:seq [:assign {:x (v :a)}] true [:skip]]}
        options {:domain spec :vars {:a :t/small :x :t/low}}
        refusal (fn [options] (try (lower/expansion 'f triple options) nil
                                   (catch clojure.lang.ExceptionInfo e
                                     (select-keys (ex-data e) [:reason :obligation]))))]
    (testing "it is false for a = 3"
      (is (= {:reason :refine-lower/refuted :obligation :refine/s.1.inside}
             (refusal (assoc options :require-stamp :unproven
                             :values {:a [0 1 2 3] :x [0 1]})))))
    (testing "it lowers for the kernel, under its own name"
      (let [{:keys [status theorem-name]} (get (rf/all-obligations
                                                {:types types :vars (:vars options)} triple)
                                               :refine/s.1.inside)]
        (is (= :ready-to-lower status))
        (is (some? theorem-name))))))

(deftest trees-without-a-narrowing-write-keep-their-conditions
  (doseq [id (keys (boot/trees))
          :let [{:keys [triple vars] :as d} (boot/decision id)
                domain {:types (:types (domain/normalize (:domain d))) :vars vars}]]
    (is (= (rf/obligations domain triple) (rf/all-obligations domain triple)) (str id))
    (is (every? (fn [[oid o]] (proof/states-obligation?
                               o (get-in (boot/read-bundle id) [:certificates oid])))
                (rf/all-obligations domain triple)))))
