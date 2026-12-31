(ns hive-domain.domain-index-test
  "The domain index changes how membership is decided, never what is decided.
   The scanning arities of `transition/enabled?` and `transition/step` are the
   oracle: the indexed arities and the stateful lowering must agree with them on
   every (state, input) pair of the examples, outside the domains included."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.examples.bazaar :as bazaar]
            [hive-domain.examples.caixa :as caixa]
            [hive-domain.examples.outbound :as outbound]
            [hive-domain.examples.parcela :as parcela]
            [hive-domain.mutate :as mutate]
            [hive-domain.refused-machine :as refused]
            [hive-domain.stateful :as lowering]
            [hive-domain.transition :as transition]
            [hive-test.stateful :as stateful]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- spec-value [spec] (if (fn? spec) (spec) spec))

(def ^:private refused-by-check
  "The examples `check` refuses, with how each is compiled: two have a reachable
   domain exit, one a step that breaks a law."
  {:caixa-defective refused/exits-only
   :parcela-defective refused/exits-only
   :parcela-stale-row refused/step-breaks-only})

(def ^:private example-machines
  "[label compiled-machine] for every example machine that has transitions."
  (delay
    (vec (for [[label spec] [[:caixa caixa/spec] [:caixa-defective caixa/defective-spec]
                             [:parcela parcela/spec] [:parcela-defective parcela/defective-spec]
                             [:parcela-stale-row parcela/stale-row-spec]
                             [:outbound outbound/spec] [:outbound-defective outbound/defective-spec]
                             [:bazaar bazaar/spec]]
               :let [compile (get refused-by-check label domain/compile-domain)]
               [machine-id machine] (:machines (compile (spec-value spec)))
               :when (seq (:transitions machine))]
           [[label machine-id] machine]))))

(def ^:private exhaustive-pairs
  "Machines whose state x input product is small enough to scan in a test."
  #{:caixa :parcela :parcela-defective :parcela-stale-row :outbound :outbound-defective})

(defn- outcome [f]
  (try {:value (f)}
       (catch Exception e {:message (ex-message e) :data (ex-data e)})))

(defn- outside-states
  "States a caller may pass that are not in `domain`."
  [domain]
  (let [state (first domain) field (first (keys state))]
    [nil {} 42 [state] (assoc state ::extra 1) (dissoc state field)
     (assoc state field ::not-a-value) (assoc state field nil)]))

(defn- disagreements
  "Every (state, input) pair where an indexed or lowered call answers
   differently from the scanning arity."
  [declaration]
  (let [index (transition/domain-index declaration)
        lowered (lowering/machine {:id :probe/machine
                                   :initial (first (:state-domain declaration))
                                   :transitions {:probe/t declaration}})
        {:keys [pre next]} (get-in lowered [:commands :probe/t])]
    (for [state (concat (:state-domain declaration) (outside-states (:state-domain declaration)))
          input (conj (vec (:input-domain declaration)) ::not-declared nil)
          :let [enabled (outcome #(transition/enabled? declaration state input))
                stepped (outcome #(transition/step declaration state input))
                answers [(outcome #(transition/enabled? declaration index state input))
                         (outcome #(pre state input))
                         (outcome #(transition/step declaration index state input))
                         ;; the lowering answers an exit record where the step
                         ;; answers nil: compared as the nil it carries
                         (outcome #(let [reached (next state input)]
                                     (if (lowering/exit? reached)
                                       (:next (lowering/exit-data reached))
                                       reached)))]]
          :when (not= [enabled enabled stepped stepped] answers)]
      {:state state :input input :expected [enabled stepped] :actual answers})))

(deftest indexed-membership-agrees-with-the-scan-on-every-pair
  (doseq [[[label machine-id] machine] @example-machines
          :when (exhaustive-pairs label)
          [transition-id declaration] (:transitions machine)]
    (is (empty? (take 3 (disagreements declaration)))
        (pr-str [label machine-id transition-id]))))

(deftest a-replaced-domain-is-not-answered-from-a-stale-index
  (let [declaration {:id :probe/t :state-domain [{:n 0} {:n 1}] :input-domain [:go]
                     :guard true :updates {:n [:+ [:get [:var :state] :n] 1]}}
        index (transition/domain-index declaration)
        narrowed (assoc declaration :state-domain [{:n 0}])]
    (is (= {:n 1} (transition/step declaration index {:n 0} :go)))
    (is (nil? (transition/step narrowed (transition/domain-index narrowed) {:n 0} :go)))
    (is (false? (transition/enabled? declaration index {:n 2} :go)))
    (is (false? (transition/in-state-domain? declaration index {:n 2})))
    (is (true? (transition/in-state-domain? declaration {:n 1})))))

(deftest a-sorted-set-domain-is-looked-up-by-equality-not-by-its-comparator
  (let [declaration {:id :probe/t :state-domain [{:n 0} {:n 1}] :input-domain (sorted-set 1 2)
                     :guard true :updates {:n [:+ [:get [:var :state] :n] 1]}}
        index (transition/domain-index declaration)
        numbers {:id :probe/u :state-domain (sorted-set 0 1) :input-domain [:go]}
        numbers-index (transition/domain-index numbers)]
    (testing "a member is found"
      (is (true? (transition/enabled? declaration index {:n 0} 1)))
      (is (true? (transition/in-state-domain? numbers numbers-index 1))))
    (testing "a number of another type is not a member, as the scan says"
      (is (false? (transition/enabled? declaration index {:n 0} 1.0)))
      (is (false? (transition/in-state-domain? numbers numbers-index 1.0))))
    (testing "a value of another type is not a member and throws nothing"
      (is (false? (transition/enabled? declaration index {:n 0} :k)))
      (is (false? (transition/in-state-domain? numbers numbers-index :k))))
    (is (empty? (take 3 (disagreements declaration))))))

(def ^:private recorded
  "Reachable states and unjustified guard mutants of each example machine, as
   the scanning implementation answered them before the index existed. A
   lowered exit is a reached state of its own (`stateful/exit`), so the two
   machines with a reachable exit count one more state per exiting pair than
   they did before the stateful check reported exits."
  {[:caixa :caixa/machine] {:states 18 :unjustified 4}
   [:caixa-defective :caixa/machine] {:states 67 :unjustified 0}
   [:parcela :parcela/machine] {:states 15 :unjustified 1}
   [:parcela-defective :parcela/machine] {:states 81 :unjustified 0}
   [:parcela-stale-row :parcela/machine] {:states 15 :unjustified 2}
   ;; 15, not 16, since :outbound/ended-reserves-no-attempt kills the retry
   ;; mutant with its `admitted-queued` conjunct dropped.
   [:outbound :outbound/message] {:states 254 :unjustified 15}
   [:outbound-defective :outbound/unfenced] {:states 482 :unjustified 0}})

(defn- explore [machine]
  (stateful/explore (lowering/machine machine) {:max-states 100000 :max-depth 100000}))

(deftest exploration-and-mutant-verdicts-match-the-recorded-answers
  (is (= (set (keys recorded)) (set (map first @example-machines))))
  (doseq [[label machine] @example-machines]
    (testing (pr-str label)
      (is (= (recorded label)
             {:states (count (:states (explore machine)))
              :unjustified (count (mutate/unjustified machine))})))))

(deftype CountingDomain [^java.util.List values ^java.util.concurrent.atomic.AtomicLong walks]
  ;; A finite domain that counts each walk over its values: every `seq`,
  ;; `reduce` and `iterator` starts one. The count lives in this instance.
  clojure.lang.Seqable
  (seq [_] (.incrementAndGet walks) (seq values))
  clojure.lang.IReduceInit
  (reduce [_ f init] (.incrementAndGet walks) (reduce f init values))
  java.lang.Iterable
  (iterator [_] (.incrementAndGet walks) (.iterator values))
  clojure.lang.Counted
  (count [_] (count values)))

(defn- counting-domain [values]
  (->CountingDomain (vec values) (java.util.concurrent.atomic.AtomicLong.)))

(defn- walks
  "How many times `domain` has been walked since it was made."
  [^CountingDomain domain]
  (.get ^java.util.concurrent.atomic.AtomicLong (.-walks domain)))

(defn- grid-machine
  "A side x side grid walked in four directions with `inputs` inputs each:
   side^2 states, every transition carrying the whole grid as its domain.
   `as-domain` turns the state vector into the domain the transitions declare."
  [side inputs as-domain]
  (let [domain (as-domain (vec (for [x (range side) y (range side)] {:x x :y y :mode :idle})))
        read #(vector :get [:var :state] %)
        move (fn [id field delta]
               {:id id :state-domain domain :input-domain (vec (range inputs))
                :guard [:and [:< [:+ (read field) delta] side] [:<= 0 [:+ (read field) delta]]]
                :updates (assoc {:x (read :x) :y (read :y) :mode (read :mode)}
                                field [:+ (read field) delta])})]
    {:id :grid/machine :initial {:x 0 :y 0 :mode :idle}
     :transitions {:grid/east (move :grid/east :x 1) :grid/west (move :grid/west :x -1)
                   :grid/north (move :grid/north :y 1) :grid/south (move :grid/south :y -1)}}))

(deftest a-1600-state-machine-explores-walking-each-domain-once
  ;; Bound: the work, not the seconds. Exploring 1600 states asks the guard
  ;; and the step thousands of membership questions; with the domain index
  ;; each transition walks its state domain once, when it is lowered.
  (let [domain (atom nil)
        machine (grid-machine 40 8 #(reset! domain (counting-domain %)))
        result (explore machine)]
    (is (= 1600 (count (:states result))))
    (is (false? (:truncated? result)))
    (is (<= (walks @domain) (count (:transitions machine)))
        (str "the 1600-state domain was walked " (walks @domain)
             " times, once per transition expected"))
    (testing "the counter sees a scan: the unindexed guard walks the domain"
      (let [before (walks @domain)
            declaration (get-in machine [:transitions :grid/east])]
        (is (true? (transition/enabled? declaration {:x 0 :y 0 :mode :idle} 0)))
        (is (< before (walks @domain)))))))
