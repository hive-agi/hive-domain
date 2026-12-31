(ns hive-domain.refine-names-property-test
  "Two variables that differ only in the namespace are two variables: they never
   share an old name, a binder, a type or a local of the generated code."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [clojure.test.check.clojure-test :refer [defspec]]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]
            [hive-domain.compat :as compat]
            [hive-domain.examples.refine :as rf]
            [hive-domain.expr :as expr]
            [hive-domain.refine.lower :as lower]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- v [x] [:var x])

(def ^:private gen-part
  (gen/fmap #(apply str "v" %) (gen/vector (gen/elements [\a \b \1 \- \_]) 0 4)))

(def ^:private gen-namespace
  "nil or a namespace, one near the reserved `old` among them."
  (gen/frequency [[1 (gen/return nil)]
                  [1 (gen/elements ["older" "v.old" "old-v" "v.refine"])]
                  [4 (gen/fmap #(str/join "." %) (gen/vector gen-part 1 3))]]))

(def ^:private gen-pair
  "Two variables with one name and two namespaces."
  (gen/let [n gen-part
            [a b] (gen/such-that #(apply not= %) (gen/tuple gen-namespace gen-namespace) 50)]
    [(keyword a n) (keyword b n)]))

(def ^:private types {:t/x {:schema [:int {:min 0 :max 3}]} :t/y {:schema [:int {:min 5 :max 9}]}})

(defn- both-moved
  "A call that writes x and y, each from its own old value."
  [x y]
  {:contracts {:user/move {:params [] :pre true :frame #{x y}
                           :post [:and [:= (v x) [:+ (v (rf/old-var x)) 1]]
                                  [:= (v y) [:+ (v (rf/old-var y)) 2]]]
                           :effect {x [:+ (v x) 1] y [:+ (v y) 2]}}}
   :triple {:pre true :post [:>= [:+ (v x) (v y)] 0] :frame #{x y}
            :result [:+ [:* 10 (v x)] (v y)]
            :stmt [:seq [:assign {x 1 y 2}] [:>= [:+ (v x) (v y)] 0] [:call :user/move {}]]}})

(defspec old-names-are-injective 200
  (prop/for-all [[x y] gen-pair]
    (and (distinct? x y (rf/old-var x) (rf/old-var y))
         (not (rf/reserved? x))
         (rf/reserved? (rf/old-var x)))))

(defspec each-binder-has-the-type-of-its-own-variable 100
  (prop/for-all [[x y] gen-pair]
    (let [{:keys [contracts triple]} (both-moved x y)
          obligations (rf/all-obligations {:types types :vars {x :t/x y :t/y}
                                           :contracts contracts} triple)
          {:keys [binders bounds refusal]} (:refine/s.3.post obligations)]
      (and (= {x :t/x (rf/old-var x) :t/x y :t/y (rf/old-var y) :t/y} binders)
           (= #{{:min 0 :max 3}} (set (map #(get bounds [%]) [x (rf/old-var x)])))
           (= #{{:min 5 :max 9}} (set (map #(get bounds [%]) [y (rf/old-var y)])))
           ;; kernel names are flat: two that meet there are refused, not shared
           (or (apply distinct? (map #(expr/binder-name [%]) (keys binders)))
               (= :colliding-binders (:reason refusal)))))))

(defn- lowered [triple options]
  (binding [*ns* (the-ns 'hive-domain.refine-names-property-test)]
    (deref (eval (:form (lower/expansion (gensym "named") triple
                                         (assoc options :require-stamp :unproven)))))))

(defspec each-variable-has-a-local-of-its-own 40
  (prop/for-all [[x y] gen-pair k (gen/choose 0 9)]
    (let [{:keys [triple contracts]} (both-moved x y)
          bound {:pre true :post true :frame #{y} :result [:some [x 0 5] [:= (v x) (v y)]]
                 :stmt [:assign {y k}]}]
      (and (= 24 ((lowered triple {:contracts contracts})))
           (= (< k 5) ((lowered bound {})))))))

(deftest a-written-variable-beside-an-argument-of-the-same-name
  (is (= 57 ((lowered {:pre true :post true :frame #{:m/x} :result [:+ [:* 10 (v :m/x)] (v :x)]
                       :stmt [:assign {:m/x 5}]} {}) 7))))

(deftest two-conditions-never-have-one-theorem-name
  (let [contract (fn [x value] {:params [] :pre true :post true :frame #{x} :effect {x value}})
        contracts {:a-b/c (contract :x 1) :a/b-c (contract :y 5)}
        triple {:pre true :post true :frame #{:x :y} :result (v :x)
                :stmt [:seq [:call :a-b/c {}] true [:call :a/b-c {}]]}
        obligations (rf/all-obligations {:types types :vars {:x :t/x :y :t/y}
                                         :contracts contracts} triple)]
    (is (= 6 (count obligations)))
    (is (apply distinct? (map :theorem-name (vals obligations))))))

(defn one "What `:a/one` and `:b/one` could both mean." [] 1)

(deftest a-function-is-not-guessed-for-two-operations-of-one-name
  (let [contract {:params [] :pre true :post true :frame #{} :result 1}
        triple {:pre true :post true :frame #{:x :y} :result (v :x)
                :stmt [:seq [:call :a/one {} :into :x] true [:call :b/one {} :into :y]]}
        refused (fn [contracts]
                  (try (lowered triple {:contracts contracts}) nil
                       (catch clojure.lang.ExceptionInfo e (select-keys (ex-data e) [:reason :op]))))
        named (assoc contract :impl 'hive-domain.refine-names-property-test/one)]
    (is (= {:reason :refine-lower/unknown-implementation :op :a/one}
           (refused {:a/one contract :b/one contract})))
    (is (nil? (refused {:a/one contract :b/one named})))
    (is (nil? (refused {:a/one named :b/one named})))))

(deftest a-compatible-pair-keeps-a-parameter-and-a-state-variable-apart
  (let [old (v (rf/old-var :m/n))
        side (fn [post] {:params {:n :t/x} :types types :frame #{:m/n} :post post})
        answer (fn [post]
                 (let [{:keys [compatible? obligations results]}
                       (compat/check-compatibility
                        {:model (range 0 4)} (side [:>= (v :m/n) old]) (side post))]
                   (into {:compatible? compatible?}
                         (map (fn [[id {:keys [role]}]] [role (:status (get results id))]))
                         obligations)))]
    (testing "a bounded domain is no proof, and holds nothing against the pair"
      (is (= {:compatible? false :pre :checked :post :checked}
             (answer [:= (v :m/n) [:+ old 1]]))))
    (is (= {:compatible? false :pre :checked :post :refuted}
           (answer [:= (v :m/n) [:- old 1]])))))

(deftest an-old-value-stands-only-for-the-old-value-of-its-own-variable
  (doseq [[a b] [[:a :b] [:m/a :m/b] [:m/n :n]]
          :let [side {:params {} :types types :frame #{a b}
                      :post [:and [:>= (v a) (v (rf/old-var a))] [:>= (v b) 0]]}
                refusals (fn [param-map]
                           (into #{} (keep (comp :reason :refusal))
                                 (vals (:obligations (compat/check-compatibility
                                                      {:model (range 0 4)} side side param-map)))))]]
    (is (= #{} (refusals nil)) (pr-str [a b]))
    (is (= #{:mapped-onto-another-kind} (refusals {(rf/old-var a) (rf/old-var b)}))
        (pr-str [a b]))))
