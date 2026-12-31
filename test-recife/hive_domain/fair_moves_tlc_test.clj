(ns hive-domain.fair-moves-tlc-test
  "Fair moves with one effect, on the path `prove` takes. A machine here is a
   table of moves over the numbers 0 to 3. `false-law?` decides its law from the
   table alone: it knows neither lowering nor `hive-domain.transition`.

   The wrong answer of 0.5.3 came and went with the ids of the spec, so every
   shape is asked many times, each time under fresh ids."
  (:require [clojure.set :as set]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.emit.tla :as tla]
            [hive-domain.emit.tla-test]
            [hive-domain.evidence :as evidence]
            [hive-domain.prove :as prove]
            [hive-domain.recife-port :as recife-port]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private numbers [0 1 2 3])

;; A transition is {:from #{n ..} :to [n0 n1 n2 n3] :inputs k :fair strength}.
;; Input i of it goes from n to (to n), whatever i is: k moves of one effect.

(defn- moves [{:keys [transitions]}]
  (for [{:keys [inputs fair] :as t} transitions, _ (range inputs)]
    (assoc t :fair fair)))

(defn- goes [{:keys [from to]} n]
  (when (and (from n) (not= n (to n))) (to n)))

(defn- reached [ms starts allowed]
  (loop [seen (set (filter allowed starts))]
    (let [more (into seen (for [n seen, m ms, :let [n' (goes m n)] :when (and n' (allowed n'))] n'))]
      (if (= more seen) seen (recur more)))))

(defn- fair-for-ever?
  "Can a fair run visit exactly the states `c`, each again and again?"
  [ms conditions c]
  (and (every? #(= c (reached ms [%] c)) c)
       (every? (fn [[strength group]]
                 (let [on? (fn [n] (some #(goes % n) group))]
                   (or (some (fn [n] (some #(contains? c (goes % n)) group)) c)
                       (case strength
                         :weak (not-every? on? c)
                         :strong (not-any? on? c)))))
               conditions)))

(defn- subsets [xs]
  (reduce (fn [acc x] (into acc (map #(conj % x)) acc)) [#{}] xs))

(defn- false-law? [{:keys [init law] :as machine}]
  (let [ms (moves machine)
        declared (filter :fair ms)
        conditions (if (seq declared) (map (juxt :fair vector) declared) [[:weak ms]])
        states (reached ms [init] (set numbers))
        {:keys [kind p q]} law
        [starts avoided] (case kind
                           :liveness [[init] p]
                           :always-eventually [states p]
                           :leads-to [(set/intersection p states) q])
        region (reached ms starts (complement avoided))]
    (boolean (some #(and (seq %) (fair-for-ever? ms conditions %)) (subsets region)))))

(defn- stuck [{:keys [init] :as machine}]
  (let [ms (moves machine)]
    (set (remove (fn [n] (some #(goes % n) ms)) (reached ms [init] (set numbers))))))

(def ^:private n-read [:get [:var :state] :n])

(defn- table [to]
  (reduce (fn [other n] [:if [:= n-read n] (to n) other]) (to 0) (rest numbers)))

(defn- spec-of [run {:keys [init transitions law] :as machine}]
  (let [id #(keyword run %)
        within (fn [s] [:in n-read [:literal s]])
        {:keys [kind p q]} law
        ends (stuck machine)]
    {:domain/id (id "v1") :domain/version "0.1.0"
     :types {(id "state") {:schema [:map {:closed true} [:n [:int {:min 0 :max 3}]]]}
             (id "input") {:schema [:map {:closed true} [:i [:int {:min 0 :max 2}]]]}}
     :operations {}
     :laws {(id "law") (merge {:kind kind :params {:state (id "state")} :targets #{:recife}}
                              (if q {:when (within p) :assert (within q)} {:assert (within p)}))}
     :machines
     {(id "m") (cond-> {:state (id "state") :initial {:n init} :commands {}
                        :invariants [] :liveness [(id "law")]
                        :transitions
                        (into {}
                              (map-indexed
                               (fn [index {:keys [from to inputs fair]}]
                                 (let [t (id (str "t" index))]
                                   [t (cond-> {:id t :state (id "state") :input (id "input")
                                               :input-domain (mapv #(hash-map :i %) (range inputs))
                                               :guard (within from) :updates {:n (table to)}}
                                        fair (assoc :fairness fair))])))
                              transitions)}
                 (seq ends) (assoc :terminal (within ends)))}}))

(defonce ^:private runs (atom 0))

(defn- asked
  "What `prove` records for the law of `machine` under fresh ids, and what TLC
   says of the printed module (nil where a state has no move: a deadlock there)."
  [machine]
  (let [run (str "fair" (swap! runs inc) "x" (System/nanoTime))
        artifact (domain/compile-unchecked (domain/normalize (spec-of run machine)) {})
        [m law] (map #(keyword run %) ["m" "law"])
        bundle (evidence/bundle artifact
                                (assoc (prove/gather artifact {:model-check (recife-port/port)} {})
                                       :module "fair"))
        rendered (tla/render artifact m)]
    {:status (get-in bundle [:machines m :liveness law :status])
     :counterexample (get-in bundle [:machines m :liveness law :refuted :counterexample])
     :failures (set (map :reason (:failures bundle)))
     :printed (when (empty? (stuck machine))
                (let [{:keys [output]} (#'hive-domain.emit.tla-test/check-with-tlc rendered)]
                  (cond (str/includes? output "No error has been found") :model-checked
                        (str/includes? output "Temporal propert") :failed
                        :else output)))}))

(defn- t [from to & [fair inputs]]
  {:from from :to to :fair fair :inputs (or inputs 1)})

(def ^:private flip [1 0 2 3])
(def ^:private reaches-2 {:kind :liveness :p #{2}})

(def ^:private never-stops
  "0, 1, 0, 1 for ever: none of these laws holds."
  {"two fair transitions" {:law reaches-2 :transitions [(t #{0 1} flip :weak) (t #{0 1} flip :weak)]}
   "the second without fairness" {:law reaches-2 :transitions [(t #{0 1} flip :weak) (t #{0 1} flip)]}
   "one transition, two inputs" {:law reaches-2 :transitions [(t #{0 1} flip :weak 2)]}
   "two inputs, response" {:law {:kind :leads-to :p #{0} :q #{2}} :transitions [(t #{0 1} flip :weak 2)]}
   "two inputs, recurrence" {:law {:kind :always-eventually :p #{2}} :transitions [(t #{0 1} flip :weak 2)]}
   "two inputs, strong" {:law reaches-2 :transitions [(t #{0 1} flip :strong 2)]}
   "an unfair way out" {:law reaches-2 :transitions [(t #{0 1} flip :weak 2) (t #{1} [0 2 2 3])]}
   "no fairness declared" {:law reaches-2 :transitions [(t #{0 1} flip) (t #{0 1} flip nil 2)]}
   "one fair move" {:law reaches-2 :transitions [(t #{0 1} flip :weak)]}})

(deftest a-machine-that-never-stops-is-refuted-every-time
  (doseq [[label machine] never-stops
          :let [machine (assoc machine :init 0)]]
    (testing label
      (is (false-law? machine))
      (dotimes [_ 8]
        (let [{:keys [status counterexample failures printed]} (asked machine)]
          (is (= :failed status))
          (is (= #{:tlc-violation} failures))
          (is (contains? #{nil :failed} printed))
          (testing "the user gets the loop"
            (let [{:keys [states loop-to]} counterexample]
              (is (= #{0 1} (set (map (comp :n :hive-domain/state) (drop (or loop-to 9) states))))))))))))

(defn- random-machine [seed]
  (let [r (java.util.Random. seed)
        pick #(nth % (.nextInt r (count %)))
        some-of (fn [] (let [s (set (filter (fn [_] (.nextBoolean r)) numbers))]
                         (if (empty? s) #{(pick numbers)} s)))
        ;; few effects for many moves: equal effects are the rule
        effects (vec (repeatedly 2 (fn [] (vec (repeatedly 4 #(pick numbers))))))
        kind (pick [:liveness :leads-to :always-eventually])]
    {:init (pick numbers)
     :transitions (vec (repeatedly (inc (.nextInt r 3))
                                   #(t (some-of) (pick effects) (pick [nil :weak :weak :strong])
                                       (pick [1 1 2]))))
     :law (cond-> {:kind kind :p (some-of)} (= :leads-to kind) (assoc :q (some-of)))}))

(deftest random-fair-machines-get-the-answer-of-the-explorer
  (let [rows (for [seed (range 1 121)
                   :let [machine (random-machine seed)
                         expected (if (false-law? machine) :failed :model-checked)
                         {:keys [status printed]} (asked machine)]]
               {:seed seed :expected expected :status status :printed printed})]
    (is (= [] (filterv #(not= (:expected %) (:status %)) rows)))
    (is (= [] (filterv #(and (:printed %) (not= (:expected %) (:printed %))) rows)))
    (testing "both answers and many printed modules were met"
      (is (every? #(< 20 %) (vals (frequencies (map :expected rows)))))
      (is (< 20 (count (keep :printed rows)))))))
