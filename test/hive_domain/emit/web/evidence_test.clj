(ns hive-domain.emit.web.evidence-test
  "What the model answers beside the exported cases."
  (:require [clojure.set :as set]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.case-export :as case-export]
            [hive-domain.emit.web.evidence :as evidence]
            [hive-domain.emit.web.fixtures :as fixtures]
            [hive-domain.emit.web.plan :as plan]
            [hive-domain.emit.web.probe :as probe]
            [hive-domain.emit.web.types :as types]
            [hive-domain.expr :as expr]
            [clojure.test.check :as tc]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- evidence-of [compiled machine-id refusals]
  (evidence/evidence compiled
                     (plan/machine-plan compiled machine-id fixtures/reading-target refusals)
                     (case-export/export-cases compiled machine-id {:refusals refusals})))

(defn- wide-spec
  "Six fields of eleven values: more records than are tried, a step that doubles
   one of them, and an input the step does not read."
  []
  (let [fields [:a :b :c :d :e :f]]
    {:domain/id :wide/v1
     :domain/version "0.1.0"
     :types {:wide/state (into [:map {:closed true}] (map #(vector % [:int {:min -5 :max 5}])) fields)
             :wide/none [:map {:closed true}]}
     :laws {}
     :machines
     {:wide/m
      {:state :wide/state
       :state-domain [(zipmap fields (repeat 0))]
       :initial (zipmap fields (repeat 0))
       :transitions
       {:wide/double {:id :wide/double :state :wide/state :input :wide/none :input-domain [{}]
                      :guard true
                      :updates {:c [:* 2 [:get [:var :state] :c]]}}}}}}))

(deftest each-invariant-answers-for-itself
  (let [compiled (fixtures/lowered (fixtures/publish-spec))
        {:keys [invariants exits]} (evidence-of compiled :site/publication fixtures/publish-refusals)]
    (is (= 144 (count invariants)))
    (is (= #{[true true] [true false] [false true] [false false]} (set (map :holds invariants))))
    (testing "in the order of the plan"
      (doseq [{:keys [state holds]} invariants]
        (is (= [(not= :invalid (:live-is state))
                (or (not= 0 (:live state)) (= :none (:live-is state)))]
               holds))))
    (is (= [] exits))))

(deftest both-sides-of-a-comparison-are-asked-outside-the-check-scope
  (let [compiled (fixtures/lowered (fixtures/walk-spec))
        {:keys [cases invariants]} (evidence-of compiled :walk/m fixtures/walk-refusals)
        exported (:cases (case-export/export-cases compiled :walk/m {:refusals fixtures/walk-refusals}))
        past (fn [{:keys [state input]}] (- (:at input) (:last state)))
        answers (fn [distance]
                  (into #{} (comp (filter #(= distance (past %))) (map (juxt :outcome :refusal))) cases))]
    (is (= #{[:refused :walk/went-back]} (answers -1)))
    (is (= #{[:ok nil]} (answers 0) (answers 2000)))
    (is (= #{[:refused :walk/too-far]} (answers 2001)))
    (testing "and answered as the model does"
      (doseq [{:keys [state input outcome next] :as asked} cases]
        (is (= outcome (if (<= 0 (past asked) 2000) :ok :refused)))
        (is (= next (when (= :ok outcome)
                      {:last (:at input) :farthest (max (:farthest state) (:at input))})))))
    (testing "none of them is exported"
      (is (= #{} (set/intersection (set (map (juxt :state :input) cases))
                                   (set (map (juxt :state :input) exported))))))
    (testing "the invariant too"
      (is (= {2000 #{[true]} 2001 #{[false]}}
             (select-keys (update-vals (group-by (fn [{{:keys [last farthest]} :state}] (- farthest last))
                                                 invariants)
                                       #(set (map :holds %)))
                          [2000 2001]))))
    (testing "and the same ones on every run"
      (is (= cases (:cases (evidence-of compiled :walk/m fixtures/walk-refusals)))))))

(deftest a-step-out-of-the-state-type-is-found-past-the-state-domain
  (let [compiled (fixtures/lowered (wide-spec))
        {:keys [exits]} (evidence-of compiled :wide/m nil)]
    (is (<= 1 (count exits) evidence/exit-limit))
    (is (every? #(= [:wide/double {} :c] [(:transition %) (:input %) (get-in % [:field :key])]) exits))
    (is (every? #(not (<= -5 (* 2 (get-in % [:state :c])) 5)) exits))
    (is (every? (fn [{:keys [state]}] (every? #(<= -5 % 5) (vals state))) exits))
    (testing "and the same ones on every run"
      (is (= exits (:exits (evidence-of compiled :wide/m nil)))))))

(deftest an-exit-starts-inside-the-types
  (let [compiled (fixtures/lowered (wide-spec))
        core-plan (plan/machine-plan compiled :wide/m fixtures/reading-target nil)]
    (is (every? #(types/record-value? (:state-record core-plan) (:state %))
                (:exits (evidence-of compiled :wide/m nil))))))

;; --- both sides of every comparison, over the model --------------------------

(def ^:private a [:get [:var :state] :a])
(def ^:private b [:get [:var :state] :b])
(def ^:private c [:get [:var :state] :c])

(def ^:private two-fields
  "The check scope 0..2 x 0..2 of the fields a and b."
  (vec (for [x (range 3) y (range 3)] {:a x :b y})))

(def ^:private three-fields
  "The check scope 0..2 x 0..2 x 0..2 of the fields a, b and c."
  (vec (for [x (range 3) y (range 3) z (range 3)] {:a x :b y :c z})))

(defn- threshold-spec
  "`fields` of a million values, the check scope `domain`, and one transition
   with no update whose guard is `guard`."
  [fields domain guard]
  (let [field-type [:int {:min 0 :max 1000000}]]
    {:domain/id :threshold/v1
     :domain/version "0.1.0"
     :types {:threshold/state (into [:map {:closed true}]
                                    (map #(vector % field-type)) fields)
             :threshold/none [:map {:closed true}]}
     :laws {}
     :machines
     {:threshold/m
      {:state :threshold/state
       :state-domain domain
       :initial (zipmap fields (repeat 0))
       :transitions
       {:threshold/go {:id :threshold/go :state :threshold/state :input :threshold/none
                       :input-domain [{}]
                       :guard guard
                       :updates {}}}}}}))

(defn- outcomes-of [spec]
  (let [compiled (fixtures/lowered spec)]
    (into {} (map (juxt :state :outcome)) (:cases (evidence-of compiled :threshold/m nil)))))

(defn- both-sides
  "The model's guard holds at `inside` and not at `outside`, and the drawn cases
   hold the model's answer at both."
  [outcomes guard inside outside]
  (is (true? (expr/holds? guard {:state inside})) (pr-str inside))
  (is (false? (expr/holds? guard {:state outside})) (pr-str outside))
  (is (= :ok (get outcomes inside)) (pr-str inside))
  (is (= :refused (get outcomes outside)) (pr-str outside)))

(deftest a-constant-behind-another-threshold-is-reached-from-both-sides
  (let [guard [:and [:<= 5000 a] [:<= 7000 b]]
        outcomes (outcomes-of (threshold-spec [:a :b] two-fields guard))]
    (testing "the first threshold, the second conjunct true"
      (both-sides outcomes guard {:a 5000 :b 7000} {:a 4999 :b 7000}))
    (testing "the second threshold, the first conjunct true"
      (both-sides outcomes guard {:a 5000 :b 7000} {:a 5000 :b 6999}))))

(deftest a-constant-with-a-factor-is-reached-from-both-sides
  (testing "a factor that divides the limit"
    (let [guard [:<= [:* 3 a] 30000]
          outcomes (outcomes-of (threshold-spec [:a :b] two-fields guard))]
      (both-sides outcomes guard {:a 10000 :b 0} {:a 10001 :b 0})))
  (testing "a limit the factor does not divide, rounded to both sides"
    (let [guard [:<= [:* 3 a] 30001]
          outcomes (outcomes-of (threshold-spec [:a :b] two-fields guard))]
      (both-sides outcomes guard {:a 10000 :b 0} {:a 10001 :b 0}))))

(deftest a-product-with-a-negative-factor-is-reached-from-both-sides
  (testing "an exact limit"
    (let [guard [:<= [:* -3 a] -15000]
          outcomes (outcomes-of (threshold-spec [:a :b] two-fields guard))]
      (both-sides outcomes guard {:a 5000 :b 0} {:a 4999 :b 0})))
  (testing "a limit the factor does not divide, rounded to both sides"
    (let [guard [:<= [:* -3 a] -15001]
          outcomes (outcomes-of (threshold-spec [:a :b] two-fields guard))]
      (both-sides outcomes guard {:a 5001 :b 0} {:a 5000 :b 0}))))

(deftest a-sum-of-two-fields-is-reached-from-both-sides
  (let [guard [:and [:<= 5000 a] [:<= [:+ a b] 30000]]
        outcomes (outcomes-of (threshold-spec [:a :b] two-fields guard))]
    (testing "the sum at its limit with the other conjunct true"
      (both-sides outcomes guard {:a 5000 :b 25000} {:a 5000 :b 25001}))))

(deftest a-threshold-three-deep-is-reached-from-both-sides
  (let [guard [:and [:<= 5000 a] [:and [:<= 7000 b] [:<= 9000 c]]]
        outcomes (outcomes-of (threshold-spec [:a :b :c] three-fields guard))]
    (testing "each threshold, the other two true"
      (both-sides outcomes guard {:a 5000 :b 7000 :c 9000} {:a 4999 :b 7000 :c 9000})
      (both-sides outcomes guard {:a 5000 :b 7000 :c 9000} {:a 5000 :b 6999 :c 9000})
      (both-sides outcomes guard {:a 5000 :b 7000 :c 9000} {:a 5000 :b 7000 :c 8999}))))

(deftest the-drawn-cases-of-a-factor-are-the-same-on-every-run
  (let [compiled (fixtures/lowered
                  (threshold-spec [:a :b] two-fields [:<= [:* 3 a] 30000]))]
    (is (= (evidence-of compiled :threshold/m nil)
           (evidence-of compiled :threshold/m nil)))))

(deftest a-cap-on-the-near-cases-is-named-and-never-silent
  (testing "a machine with a few comparisons keeps every near case"
    (let [{:keys [cases capped?]} (evidence-of (fixtures/lowered (fixtures/gate-spec))
                                               :gate/m fixtures/gate-refusals)]
      (is (false? capped?))
      (is (pos? (count cases)))))
  (testing "forty fields and twenty conjuncts stop at the cap and say so"
    (let [fields (mapv #(keyword (str "f" %)) (range 40))
          state-type (into [:map {:closed true}]
                           (map #(vector % [:int {:min 0 :max 1000000}])) fields)
          total (into [:+] (map #(vector :get [:var :state] %) fields))
          guard (into [:and] (map #(vector :<= total (* 1000 (inc %))) (range 20)))
          spec {:domain/id :wide/v1
                :domain/version "0.1.0"
                :types {:wide/state state-type :wide/none [:map {:closed true}]}
                :laws {}
                :machines {:wide/m
                           {:state :wide/state
                            :state-domain [(zipmap fields (repeat 0))]
                            :initial (zipmap fields (repeat 0))
                            :transitions {:wide/go {:id :wide/go :state :wide/state
                                                    :input :wide/none :input-domain [{}]
                                                    :guard guard :updates {}}}}}}
          compiled (fixtures/lowered spec)
          plan (plan/machine-plan compiled :wide/m fixtures/reading-target nil)
          {:keys [points capped?]} (probe/around {:state (:state-record plan)} [guard]
                                                 [{:state (zipmap fields (repeat 0))}])]
      (is (true? capped?))
      (is (= probe/near-cases-limit (count points))))))

(deftest every-threshold-of-a-starting-point-is-asked-when-the-cap-is-reached
  (doseq [size [20 80 100 200]
          :let [fields (mapv #(keyword (str "f" %)) (range size))
                records {:state {:fields (-> [{:key :z :kind :int :min 0 :max 12}]
                                             (into (map #(hash-map :key % :kind :int :min 0 :max 1000000))
                                                   fields)
                                             (conj {:key :last :kind :enum :members [:x :y :w]}))}}
                read-of #(vector :get [:var :state] %)
                rule (-> [:and [:< (read-of :z) 12]]
                         (into (map #(vector :<= (read-of %) 5000)) fields)
                         (conj [:= (read-of :last) :x]))
                starts (mapv #(assoc (zipmap fields (repeat 0)) :z % :last :x) (range 12))
                {:keys [points capped?]} (probe/around records [rule] (map #(hash-map :state %) starts))
                asked (set (map :state points))
                unasked (fn [key value]
                          (remove asked (map #(assoc % key value) starts)))]]
    (testing (str size " fields, twelve starting points")
      (is (true? capped?))
      (is (<= probe/near-cases-limit (count points)))
      (is (= (count points) (count (distinct points))))
      (is (= [] (filter #(or (seq (unasked % 5000)) (seq (unasked % 5001))) fields))
          "the fields with a side of their threshold that is not asked from every start")
      (is (= [] (filter #(seq (unasked :last %)) [:y :w]))
          "the members of the last field that are not asked from every start"))))

;; --- no point beside a start is lost --------------------------------------------

(def ^:private guard-records
  "Three wide fields, one small one, and an input."
  (let [wide #(hash-map :key % :kind :int :min 0 :max 1000000)]
    {:state {:fields [(wide :a) (wide :b) (wide :c) {:key :z :kind :int :min -3 :max 12}]}
     :input {:fields [(wide :at)]}}))

(def ^:private guard-paths [[:state :a] [:state :b] [:state :c] [:state :z] [:input :at]])

(def ^:private gen-int-expression
  (gen/recursive-gen
   (fn [inner]
     (gen/one-of [(gen/let [operator (gen/elements [:+ :- :* :min :max]) x inner y inner]
                    [operator x y])
                  (gen/let [x inner y inner then inner else inner]
                    [:if [:< x y] then else])]))
   (gen/frequency [[3 (gen/fmap (fn [[root key]] [:get [:var root] key]) (gen/elements guard-paths))]
                   [1 (gen/elements [-3 0 1 2 3 5000 7000 30001])]])))

(def ^:private gen-guard
  (gen/recursive-gen
   (fn [inner]
     (gen/one-of [(gen/let [operator (gen/elements [:and :or :implies]) x inner y inner]
                    [operator x y])
                  (gen/fmap #(vector :not %) inner)]))
   (gen/frequency [[5 (gen/let [operator (gen/elements [:= :not= :< :<= :> :>=])
                                x gen-int-expression y gen-int-expression]
                        [operator x y])]
                   [1 (gen/fmap #(vector :in % [:literal [2 5000]]) gen-int-expression)]])))

(def ^:private gen-start
  (gen/let [[a b c at] (gen/vector (gen/elements [0 1 2 1000 1000000]) 4)
            z (gen/choose -3 12)]
    {:state {:a a :b b :c c :z z} :input {:at at}}))

(defn- vectors-in [expression]
  (filter vector? (tree-seq vector? rest expression)))

(defn- compared-in
  "The pairs of operands `guard` compares, read off its text."
  [guard]
  (mapcat (fn [[operator & operands]]
            (case operator
              (:= :not= :< :<= :> :>= :min :max) (partition 2 1 operands)
              :in (map #(vector (first operands) %) (second (second operands)))
              nil))
          (vectors-in guard)))

(defn- paths-in
  "The paths `expressions` read, `[root key]` each."
  [expressions]
  (distinct (for [expression expressions
                  part (vectors-in expression)
                  :when (= :get (first part))
                  :let [[_ [_ root] key] part]]
              [root key])))

(defn- beside
  "The points the rule asks beside `start`, written out apart from the code under
   test: each field a comparison reads moved by the whole distance between the two
   sides, up and down, one less and one more; and each field the guard reads at
   its other choices."
  [guard start]
  (let [by-path (into {} (for [[root {:keys [fields]}] guard-records field fields]
                           [[root (:key field)] field]))
        moved (for [pair (compared-in guard)
                    :let [[left right] (map #(expr/evaluate % start) pair)]
                    path (paths-in pair)
                    distance [(-' right left) (-' left right)]
                    near [-1 0 1]
                    :let [value (+' (get-in start path) distance near)
                          {:keys [min max]} (by-path path)]
                    :when (<= min value max)]
                (assoc-in start path value))
        chosen (for [path (paths-in [guard])
                     value (#'probe/choices (by-path path))]
                 (assoc-in start path value))]
    (disj (set (concat moved chosen)) start)))

(deftest no-point-beside-a-start-is-lost-for-any-guard
  (testing "also when the search on from those points may not take a single step"
    (let [lost (fn [guard start]
                 (with-redefs [probe/near-cases-limit 0]
                   (set/difference (beside guard start)
                                   (set (:points (probe/around guard-records [guard] [start]))))))
          report (tc/quick-check 1000 (prop/for-all [guard gen-guard start gen-start]
                                        (empty? (lost guard start)))
                                 :seed 20261230)]
      (is (true? (:pass? report))
          (pr-str {:guard-and-start (get-in report [:shrunk :smallest])
                   :thrown (some-> (:result report) ex-message)})))))

(deftest the-near-cases-of-a-cap-still-answer-as-the-model-does
  (let [compiled (fixtures/lowered (fixtures/walk-spec))
        evidence (evidence-of compiled :walk/m fixtures/walk-refusals)]
    (is (true? (:capped? evidence)))
    (is (every? #(contains? #{:ok :refused} (:outcome %)) (:cases evidence)))
    (testing "and the cases are the same on every run"
      (is (= (:cases evidence) (:cases (evidence-of compiled :walk/m fixtures/walk-refusals)))))))
