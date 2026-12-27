(ns hive-domain.compat-containment-test
  "`containment/gap` held against Malli: whatever it answers for two schemas,
   every generated value of the first that satisfies the answer is a value of
   the second."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.test.check :as tc]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]
            [hive-domain.compat.containment :as containment]
            [hive-domain.expr :as expr]
            [malli.core :as m]
            [malli.generator :as mg]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private at [:var :x])

(defn- gap
  ([a b] (gap {} {} a b))
  ([sub super a b] (containment/gap [sub a] [super b] at)))

(def ^:private gen-interval
  (gen/let [low (gen/choose -3 3) size (gen/choose 0 4) shape (gen/elements [:both :min :max])]
    [:int (case shape
            :both {:min low :max (+ low size)}
            :min {:min low}
            :max {:max low})]))

(def ^:private gen-leaf
  (gen/one-of
   [gen-interval
    (gen/fmap #(into [:enum] %) (gen/vector-distinct (gen/elements [:a :b :c 0 1 "a" "ab"])
                                                     {:min-elements 1 :max-elements 4}))
    (gen/let [low (gen/choose 0 2) size (gen/choose 0 3)]
      [:string {:min low :max (+ low size)}])
    (gen/elements [:int :string :boolean :any :double 'nat-int? 'pos-int?
                   [:= :a] [:or :int :double] [:enum nil :a] [:enum :a nil] [:enum {} nil :a]
                   [:map {:closed true} [:p :int]
                    [:malli.core/default [:map-of [:enum :q :r] :string]]]])]))

(defn- gen-composite [inner]
  (let [entry (fn [k] (gen/let [optional? gen/boolean schema inner]
                        (if optional? [k {:optional true} schema] [k schema])))]
    (gen/one-of
     [(gen/fmap #(vector :maybe %) inner)
      (gen/fmap #(into [:or] %) (gen/vector inner 1 3))
      (gen/fmap #(vector :vector %) inner)
      (gen/let [low (gen/choose 0 2) schema inner] [:vector {:min low :max (+ low 2)} schema])
      (gen/fmap #(vector :map-of [:enum :k :l] %) inner)
      (gen/let [closed? gen/boolean
                names (gen/vector-distinct (gen/elements [:p :q :r]) {:max-elements 3})
                entries (apply gen/tuple (map entry names))]
        (into (if closed? [:map {:closed true}] [:map]) entries))])))

(def ^:private gen-schema (gen/recursive-gen gen-composite gen-leaf))

(defn- sound?
  "No value of `a` that satisfies the gap falls outside `b`."
  [a b seed]
  (if-let [owed (gap a b)]
    (let [inside? (m/validator b)]
      (every? (fn [value]
                (or (inside? value)
                    (not (true? (expr/evaluate (into [:and true] owed) {:x value})))))
              (mg/sample a {:size 30 :seed seed})))
    true))

(deftest what-is-answered-is-enough
  (let [related (gen/one-of [(gen/tuple gen-schema gen-schema)
                             (gen/tuple gen-interval gen-interval)
                             (gen/tuple (gen/fmap #(vector :map [:p %]) gen-interval)
                                        (gen/fmap #(vector :map [:p %]) gen-interval))
                             (gen/fmap (fn [[a b]] [a [:or b a]]) (gen/tuple gen-leaf gen-leaf))])
        report (tc/quick-check 1500 (prop/for-all [[a b] related seed gen/nat] (sound? a b seed))
                               :seed 20261225)]
    (is (:pass? report) (pr-str (get-in report [:shrunk :smallest])))))

(deftest the-property-can-fail
  (testing "a pair wrongly called contained would be caught"
    (with-redefs [containment/gap (constantly [])]
      (is (not (sound? [:int {:min 0 :max 3}] [:int {:min 0 :max 1}] 1))))))

(deftest a-schema-lies-within-itself-and-within-a-union-with-another
  (let [report (tc/quick-check 300 (prop/for-all [a gen-schema b gen-leaf]
                                     (and (= [] (gap a a)) (= [] (gap a :any))
                                          (some? (gap a [:or b a]))))
                               :seed 20261225)]
    (is (:pass? report) (pr-str (get-in report [:shrunk :smallest])))))

(deftest what-is-left-to-show
  (is (= [[:<= at 1]] (gap [:int {:min 0 :max 3}] [:int {:min 0 :max 1}])))
  (is (= [[:>= at 0] [:<= at 1]] (gap :int [:int {:min 0 :max 1}])))
  (is (= [[:in at #{:a :b}]] (gap [:enum :a :b :c] [:enum :a :b])))
  (is (= [[:<= [:get at :n] 1]]
         (gap [:map [:n [:int {:min 0 :max 3}]]] [:map [:n [:int {:min 0 :max 1}]]])))
  (testing "no Expr reads inside a collection, or a field that may be absent"
    (is (nil? (gap [:vector :int] [:vector [:int {:min 0}]])))
    (is (nil? (gap [:map [:n {:optional true} :int]] [:map [:n {:optional true} [:int {:min 0}]]])))))

(deftest a-name-means-what-its-own-side-says
  (let [low {:p/n {:schema [:int {:min 0 :max 1}]}}
        mid {:p/n {:schema [:int {:min 0 :max 3}]}}]
    (is (= [] (gap mid mid :p/n :p/n)))
    (is (= [] (gap low mid :p/n :p/n)))
    (is (= [[:<= at 1]] (gap mid low :p/n :p/n)))
    (is (nil? (gap mid low [:vector :p/n] [:vector :p/n])))
    (is (nil? (gap mid low [:tuple :p/n] [:tuple :p/n]))
        "one form it cannot read, and the name in it differs")
    (is (= [] (gap mid mid [:tuple :p/n] [:tuple :p/n])))))

(deftest a-type-that-names-itself-ends
  (let [types {:p/tree {:schema [:map [:next [:maybe :p/tree]]]}
               :p/other {:schema [:map [:next [:maybe :p/other]]]}
               :p/loop {:schema :p/loop}}]
    (is (= [] (gap types types :p/tree :p/tree)))
    (is (nil? (gap types types :p/tree :p/other)))
    (is (nil? (gap types types :p/loop :int)))))

(deftest a-schema-with-a-registry-of-its-own-is-not-read
  (is (nil? (gap [:and {:registry {:nat-int :int}} :nat-int] [:int {:min 0}]))))

(deftest a-nil-in-the-place-of-the-properties-is-not-read
  (testing "Malli takes it for no properties, not for a member"
    (is (not (m/validate [:enum nil :a] nil))))
  (is (nil? (gap [:maybe [:enum :a]] [:enum nil :a])))
  (is (nil? (gap [:enum nil :a] [:enum :a :b])))
  (is (= [] (gap [:enum nil :a] [:enum nil :a])) "one form on both sides needs no reading")
  (is (= [] (gap [:maybe [:enum :a]] [:enum :a nil])))
  (is (= [] (gap [:enum {} nil :a] [:maybe [:enum :a]])))
  (is (= [] (gap [:maybe :int] [:maybe :int]))))

(deftest a-map-with-a-default-is-not-read
  (let [with-default [:map {:closed true} [:n :int]
                      [:malli.core/default [:map-of :keyword :string]]]]
    (testing "its other keys are no undeclared ones"
      (is (m/validate with-default {:n 1 :m "z"})))
    (is (nil? (gap with-default [:map [:m {:optional true} :int]])))
    (is (nil? (gap [:map {:closed true} [:n :int]] with-default)))
    (is (nil? (gap [:vector with-default] [:vector [:map [:m {:optional true} :int]]])))
    (is (= [] (gap with-default with-default)))))
