(ns hive-domain.premise-question-test
  "Two premises share one answer only when they read the same. Clojure's `=`
   does not say that: a list equals a vector, and Expr reads the vector as an
   application and the list as a literal."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.test.check :as tc]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.premise :as premise]
            [hive-domain.proof :as proof]
            [hive-domain.expr.reading :as reading]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private agreeable
  "A backend that proves whatever it is asked."
  {:prove #(assoc (select-keys % [:theorem :params :prop]) :status :proven)
   :verify (constantly true)})

(defn- bundle-of [spec data]
  (evidence/bundle (proof/prove! (domain/compile-domain spec) agreeable)
                   (merge {:module "flag"} data)))

(defn- spec-of
  "A spec of the relation `laws` that no machine or method uses."
  [laws]
  {:domain/id :flag/v1
   :types {:flag/state [:map {:closed true} [:n [:int {:min 0 :max 3}]]]
           :flag/vector [:enum [1 2]]
           :flag/list [:enum '(1 2)]}
   :laws (update-vals laws #(merge {:kind :relation :params {:state :flag/state}} %))})

(def ^:private twins
  "Pairs of laws whose premises are `=`: that of `:never` holds nowhere, that
   of `:holds` somewhere. They differ in the expression, or in the values of
   the one type they read."
  (let [n [:get [:var :state] :n]
        first-is-one [:= [:get [:var :pair] 0] 1]]
    {:expression {:never {:when [:and [:= n 1] [:= 1 2]] :assert [:= n 0]}
                  :holds {:when [:and [:= n 1] (list := 1 2)] :assert [:>= n 0]}}
     :values {:never {:params {:pair :flag/list} :when first-is-one :assert true}
              :holds {:params {:pair :flag/vector} :when first-is-one :assert true}}}))

(deftest a-law-keeps-its-own-answer-beside-its-twin
  (doseq [[where {:keys [never holds]}] twins
          [empty-id sound-id] [[:flag/a :flag/z] [:flag/z :flag/a]]
          :let [never (assoc never :targets #{:ansatz :sample})
                holds (assoc holds :targets #{:sample})
                run {:seeds [1] :trials 10}
                spec (spec-of {empty-id never sound-id holds})
                bundle (bundle-of spec {:tests {empty-id run sound-id run}})]]
    (testing (pr-str where empty-id)
      (is (= (:when never) (:when holds)))
      (is (= [empty-id] (:vacuous-premises (domain/check spec))))
      (is (= {empty-id {:reason :vacuous-premise}} (:vacuous-premises bundle)))
      (is (= [:unproven :tested]
             (mapv #(get-in bundle [:laws % :status]) [empty-id sound-id])))
      (testing "and alone it has the same one"
        (is (= [empty-id] (:vacuous-premises (domain/check (spec-of {empty-id never})))))
        (is (nil? (:vacuous-premises (domain/check (spec-of {sound-id holds})))))))))

(deftest a-stored-proof-of-an-empty-law-is-refused-beside-its-twin
  (let [{:keys [never holds]} (:expression twins)
        spec (spec-of {:flag/vac (assoc never :targets #{:ansatz})
                       :flag/a (assoc holds :targets #{:sample})})
        stored (dissoc (with-redefs [premise/valuation-budget 1] (bundle-of spec {}))
                       :vacuous-premises :unknown-premises)
        spec (domain/normalize spec)]
    (is (= :proven (get-in stored [:laws :flag/vac :status])))
    (is (= [[:laws :flag/vac]] (mapv :path (evidence/declaration-mismatches spec stored))))
    (is (= :unsupported (evidence/run-verdict spec stored)))))

(deftest equal-values-of-one-type-are-both-tried
  (doseq [members [['(1 2) [1 2]] [[1 2] '(1 2)]]
          :let [spec (assoc-in (spec-of {:flag/law (:holds (:values twins))})
                               [:types :flag/vector] (into [:enum] members))]]
    (is (nil? (:vacuous-premises (domain/check spec))) (pr-str members))))

(deftest values-that-are-not-all-there-is-are-another-question
  (let [state {:flag false :note ""}
        machine {:state :flag/state :initial state :invariants [:flag/law] :terminal true}
        spec {:domain/id :flag/v1
              :types {:flag/state [:map {:closed true} [:flag :boolean] [:note :string]]}
              :laws {:flag/law {:kind :invariant :params {:state :flag/state} :assert true
                                :when [:= [:get [:var :state] :flag] true]}}}]
    (doseq [[whole open] [[:flag/a :flag/z] [:flag/z :flag/a]]
            :let [machines {whole (assoc machine :state-domain [state]) open machine}
                  found (premise/report (domain/normalize (assoc spec :machines machines)))]]
      (testing (pr-str whole)
        (is (= {:vacuous [] :in {whole #{:flag/law}}
                :unknown {:flag/law {:reason :unbounded-string :field :note}}}
               found))))))

(deftest premises-that-bind-other-names-are-another-question
  (let [law (fn [parameter]
              {:kind :relation :params {parameter :flag/same} :assert true
               :when [:not= [:var :input] [:var :arg0]]})
        vacuous (fn [laws]
                  (:vacuous
                   (premise/report
                    {:types {:flag/bit {:schema [:enum 0 1]} :flag/same {:schema [:enum 0 1]}}
                     :machines {} :laws laws
                     :operations (into {} (for [id (keys laws)]
                                            [id {:methods [{:signature [:flag/bit]
                                                            :output :flag/bit :law id}]}]))})))]
    (doseq [laws [{:flag/a (law :input) :flag/z (law :arg0)}
                  {:flag/a (law :arg0) :flag/z (law :input)}]
            :let [alone (into [] (mapcat #(vacuous (select-keys laws [%]))) (sort (keys laws)))]]
      (is (= 1 (count alone)) "the two answers differ, or this test says nothing")
      (is (= alone (vacuous laws))))))

(defn- states-read
  "How many times `premise/report` works out how a state of `domain` reads."
  [domain]
  (let [calls (atom 0)
        as-read reading/as-read]
    (with-redefs [reading/as-read (fn [x]
                                    (when (and (map? x) (contains? x :n)) (swap! calls inc))
                                    (as-read x))]
      (premise/report domain))
    @calls))

(deftest how-the-values-read-is-worked-out-once-for-all-laws
  (let [states (mapv #(hash-map :n %) (range 4))
        laws (fn [prefix k law]
               (into {} (for [i (range k)]
                          [(keyword "flag" (str prefix i))
                           (merge {:kind :invariant :assert true
                                   :when [:>= [:get [:var :state] :n] (- i)]}
                                  law)])))
        domain {:types {:flag/state {:schema [:map {:closed true} [:n [:int {:min 0 :max 3}]]]}}
                :machines {} :operations {}}
        machine {:state :flag/state :initial {:n 0}
                 :transitions {:flag/t {:state-domain (subvec states 0 2)}}}
        on-machine (fn [k machine]
                     (let [everywhere (laws "all" k {})]
                       (assoc domain
                              :laws (merge everywhere
                                           (laws "step" k {:checked-on {:transition :flag/t}}))
                              :machines {:flag/m (assoc machine :invariants
                                                        (vec (keys everywhere)))})))]
    (doseq [k [1 7]]
      (testing (str k " laws")
        (testing "the four values of a type"
          (is (= 4 (states-read
                    (assoc domain :laws (laws "law" k {:kind :relation
                                                       :params {:state :flag/state}}))))))
        (testing "four states of the machine, two of the transition and the initial one"
          (is (= 7 (states-read (on-machine k (assoc machine :state-domain states))))))
        (testing "four values of the type of a machine that declares no states"
          (is (= 7 (states-read (on-machine k machine)))))))))

(deftest declared-states-of-one-type-are-another-question
  (let [machine (fn [n law]
                  {:state :flag/state :initial {:n n} :state-domain [{:n n}]
                   :invariants [law]})
        law {:kind :invariant :assert true :when [:= [:get [:var :state] :n] 1]}
        found (fn [never holds]
                (premise/report
                 {:types {:flag/state {:schema [:map {:closed true} [:n [:int {:min 0 :max 3}]]]}}
                  :operations {}
                  :laws {never law holds law}
                  :machines {:flag/m0 (machine 0 never) :flag/m1 (machine 1 holds)}}))]
    (doseq [[never holds] [[:flag/a :flag/z] [:flag/z :flag/a]]]
      (is (= {:vacuous [never] :unknown {} :in {:flag/m0 #{never}}}
             (found never holds))))))

;; --- the same for any value -----------------------------------------------------------

(def ^:private gen-value
  (gen/recursive-gen
   (fn [inner]
     (gen/one-of [(gen/vector inner 0 3) (gen/fmap set (gen/vector inner 0 3))
                  (gen/map (gen/elements [:a :b 0 0.5]) inner {:max-elements 2})]))
   (gen/elements [0 1 2 1.0 0.0 0.5 :a :b "a" nil true false])))

(defn- in-order [members]
  (try (into (sorted-set) members)
       (catch ClassCastException _ (set members))))

(defn- respelled
  "A generator of values `=` to `value`, or nearly so, with other host types
   at any depth."
  [value]
  (let [of-children (fn [& builds]
                      (gen/let [children (apply gen/tuple (map respelled value))
                                build (gen/elements builds)]
                        (build children)))]
    (cond
      (vector? value) (of-children vec #(apply list %) #(map identity %))
      (set? value) (of-children set in-order)
      (map? value) (of-children #(into {} (map vec) %) #(apply hash-map (mapcat identity %)))
      (integer? value) (gen/elements [value (bigint value) (int value)])
      (float? value) (gen/elements (cond-> [value (float value)] (zero? value) (conj -0.0)))
      (boolean? value) (gen/elements [value (Boolean. (str value))])
      :else (gen/return value))))

(defn- premises-over
  "Premises over the literal `x` and the variable `:pair`, whose answers can
   depend on the host types of both."
  [x]
  (let [pair [:var :pair]
        literal [:literal x]]
    [pair [:not pair] [:not literal]
     [:= pair literal] [:in pair literal] [:in literal pair]
     [:= [:get pair 0] [:get literal 0]] [:not= [:get pair 0] nil] [:get literal 0]
     [:get pair [:literal (float 0.5)]] [:in [:literal (float 0.5)] pair]
     [:= [:count pair] [:count literal]] [:in :a pair] [:in 1 literal]
     [:some [:x pair] [:var :x]] [:< pair 1]
     [:and [:= 1 1] (if (seq? x) (list := 1 2) [:= 1 2])]]))

(def ^:private gen-laws
  "Two to four laws with one premise over respellings of one value."
  (gen/let [value gen-value
            shape (gen/choose 0 (dec (count (premises-over nil))))
            spelled (gen/vector (gen/tuple (respelled value) (respelled value)) 2 4)]
    (into {}
          (map-indexed (fn [i [x member]]
                         [(keyword "flag" (str "law" i))
                          {:kind :relation :params {:pair (keyword "flag" (str "type" i))}
                           :when (nth (premises-over x) shape) :assert true
                           ::member member}]))
          spelled)))

(defn- answers
  "Law id -> `[vacuous? why-unknown]`, with all `laws` in one spec."
  [laws]
  (let [types (into {} (map (fn [{:keys [params ::member]}]
                              [(:pair params) {:schema [:enum member]}]))
                    (vals laws))
        {:keys [vacuous unknown]} (premise/report {:types types :laws laws
                                                   :machines {} :operations {}})]
    (into {} (map (fn [id] [id [(contains? (set vacuous) id) (get unknown id)]]))
          (keys laws))))

(deftest a-law-has-the-same-answer-alone-and-beside-others
  (let [alone #(into {} (map (fn [[id law]] (answers {id law}))) %)
        result (tc/quick-check 3000
                               (prop/for-all [laws gen-laws] (= (alone laws) (answers laws)))
                               :seed 20261228)]
    (is (:pass? result) (pr-str (get-in result [:shrunk :smallest])))))
