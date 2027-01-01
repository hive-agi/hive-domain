(ns hive-domain.bool-term-test
  "A Boolean operator in term position: `[:not x]` assigned to a variable, an
   `[:or ..]` used as a value, compared or tested for membership. The Ansatz
   lowering states each as the proposition it means over the existing
   `:boolean` encoding, and a refinement tree that assigns `[:not x]` or uses
   `[:or ..]` as a value lowers every side condition to a kernel theorem."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.expr :as expr]
            [hive-domain.examples.refine :as rf]
            [hive-domain.lower.ansatz :as ansatz]
            [hive-domain.lowering-agreement.tools :as tools]
            [hive-domain.refine.lower :as refine-lower]
            [hive-domain.kernel-skip :as kernel]
            [hive-domain.lower.boolterm :as boolterm])
  (:import [java.io StringWriter]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private test-ns 'hive-domain.bool-term-test)

(def x [:get [:var :state] :x])
(def y [:get [:var :state] :y])
(def z [:get [:var :state] :z])

(def encodings
  "Every Boolean path the laws here read is coded `[false true]` = `0..1`."
  {[:state :x] [false true]
   [:state :y] [false true]
   [:state :z] [false true]})

(defn- lower
  ([expression] (lower expression encodings))
  ([expression encodings]
   (ansatz/lower {:law :bool-term/law :expression expression :encodings encodings})))

(defn- tail-goal
  "The consequent of the leading encoding-range antecedents of a lowered
   proposition."
  [prop]
  (loop [p prop]
    (if (and (seq? p) (= '=> (first p))
             (seq? (second p)) (#{'>= '<=} (first (second p))))
      (recur (nth p 2))
      p)))

(deftest a-boolean-operator-in-a-value-position-lowers
  (testing "not x compared with true or false"
    (is (= :lowered (:status (lower [:= [:not x] true]))))
    (is (= '(Not (= Int state_x 1))
           (tail-goal (:prop (lower [:= [:not x] true])))))
    (is (= '(= Int state_x 1)
           (tail-goal (:prop (lower [:= [:not x] false]))))))
  (testing "not x compared with another boolean path is iff of the codes"
    (is (= '(And (=> (Not (= Int state_x 1)) (= Int state_y 1))
                 (=> (= Int state_y 1) (Not (= Int state_x 1))))
           (tail-goal (:prop (lower [:= [:not x] y])))))
    (is (= '(And (=> (Not (= Int state_x 1)) (Not (= Int state_y 1)))
                 (=> (Not (= Int state_y 1)) (Not (= Int state_x 1))))
           (tail-goal (:prop (lower [:not= [:not x] y]))))))
  (testing "or and and used as values"
    (is (= :lowered (:status (lower [:= [:or x y] true]))))
    (is (= '(Or (= Int state_x 1) (= Int state_y 1))
           (tail-goal (:prop (lower [:= [:or x y] true])))))
    (is (= '(And (= Int state_x 1) (= Int state_y 1))
           (tail-goal (:prop (lower [:= [:and x y] true])))))
    (is (= '(And (=> (And (= Int state_x 1) (= Int state_z 1))
                     (Or (= Int state_y 1) (= Int state_z 1)))
                 (=> (Or (= Int state_y 1) (= Int state_z 1))
                     (And (= Int state_x 1) (= Int state_z 1))))
           (tail-goal (:prop (lower [:= [:and x z] [:or y z]]))))
        "two distinct propositions lower to the iff of their codes"))
  (testing "an implication used as a value"
    (is (= :lowered (:status (lower [:= [:implies x y] false]))))
    (is (= '(Not (=> (= Int state_x 1) (= Int state_y 1)))
           (tail-goal (:prop (lower [:= [:implies x y] false]))))
        "false is absorbed as the negated implication"))
  (testing "a comparison used as a value over an integer path"
    (let [n [:get [:var :state] :n]]
      (is (= :lowered (:status (lower [:= [:< n 5] true] {[:state :n] nil})))))))

(deftest a-boolean-operator-in-a-membership-lowers
  (is (= :lowered (:status (lower [:in [:not x] #{true false}]))))
  (is (= '(= Int 0 0) (tail-goal (:prop (lower [:in [:not x] #{true false}])))))
  (is (= '(Not (= Int state_x 1))
         (tail-goal (:prop (lower [:in [:not x] #{true}])))))
  (is (= '(= Int state_x 1)
         (tail-goal (:prop (lower [:in [:not x] #{false}])))))
  (is (= '(= Int 0 1) (tail-goal (:prop (lower [:in [:not x] [:literal #{}]]))))))

(deftest a-boolean-operator-compared-with-itself-is-decided
  (is (= '(= Int 0 0) (tail-goal (:prop (lower [:= [:not x] [:not x]])))))
  (is (= '(= Int 0 1) (tail-goal (:prop (lower [:not= [:not x] [:not x]])))))
  (is (= '(= Int 0 0)
         (tail-goal (:prop (lower [:not= [:and x y] [:not [:and x y]]])))))
  (is (= '(= Int 0 0)
         (tail-goal (:prop (lower [:not= [:or x y] [:not [:or x y]]]))))
      "De Morgan over the propositions the sides lower to"))

(defn- surface-holds?
  "Truth of the lowered proposition `prop` when each binder has its code in
   `codes`."
  [prop codes]
  (let [[head a b c] prop
        holds? #(surface-holds? % codes)
        code #(get codes % %)]
    (case head
      = (= (code b) (code c))
      <= (<= (code b) (code c))
      >= (>= (code b) (code c))
      Not (not (holds? a))
      And (and (holds? a) (holds? b))
      Or (or (holds? a) (holds? b))
      => (or (not (holds? a)) (holds? b)))))

(def ^:private boolean-values
  "Reads, literals and every operator that gives a Boolean, some nested twice."
  [x y true false
   [:not x] [:and x z] [:or y z] [:implies x y] [:= x y] [:not= y z]
   [:in x #{true}] [:if x [:not y] z]
   [:not [:and x y]] [:or [:not x] [:and y z]] [:implies [:or x z] [:not y]]
   [:= [:not x] [:or y z]] [:not= [:and x y] [:not z]] [:in [:or x y] #{false}]])

(def ^:private boolean-laws
  "`:=` and `:not=` of every two of `boolean-values`, and `:in` of each in every
   set of Booleans."
  (concat (for [op [:= :not=] a boolean-values b boolean-values] [op a b])
          (for [a boolean-values members [#{} #{true} #{false} #{true false}]]
            [:in a [:literal members]])))

(defn- judged
  "Each of `boolean-laws` at every state of three Booleans: the evaluator's value
   and that of the lowered proposition, `:unlowered` when there is none."
  []
  (let [code {false 0 true 1}]
    (for [law boolean-laws
          :let [{:keys [status prop]} (lower law)]
          p [false true] q [false true] r [false true]]
      {:law law
       :state {:x p :y q :z r}
       :evaluator (expr/evaluate law {:state {:x p :y q :z r}})
       :lowered (if (= :lowered status)
                  (surface-holds? prop {'state_x (code p) 'state_y (code q) 'state_z (code r)})
                  :unlowered)})))

(defn- disagreements [] (remove #(= (:evaluator %) (:lowered %)) (judged)))

(deftest the-lowered-proposition-has-the-value-the-evaluator-gives
  (is (= [] (take 5 (disagreements))))
  (is (= #{true false} (set (map :evaluator (judged))))))

(defn- not-both
  "`boolterm/inequality` with its two halves contrapositives of each other: it
   also holds when both sides are false."
  [inequality]
  (fn [args proposition]
    (let [[a b] (mapv proposition args)
          answer (inequality args proposition)
          negate boolterm/negate]
      (if (= answer (list 'And (list '=> a (negate b)) (list '=> (negate b) a)))
        (list 'And (list '=> a (negate b)) (list '=> b (negate a)))
        answer))))

(deftest an-inequality-that-only-says-not-both-is-found
  (with-redefs [boolterm/inequality (not-both boolterm/inequality)]
    (let [found (disagreements)]
      (is (some #{{:law [:not= x [:and x z]] :state {:x false :y false :z false}
                   :evaluator false :lowered true}}
                found)))))

(deftest a-boolean-operator-outside-the-boolean-operand-sorts-is-refused
  (testing "an ordering takes terms, not a proposition"
    (is (= {:status :unsupported :reason :unsupported-operator
            :operator :not :position :term}
           (select-keys (lower [:< [:not x] 1])
                        [:status :reason :operator :position]))))
  (testing "a non-boolean literal beside a boolean operator is refused by name"
    (is (= {:status :unsupported :reason :non-propositional-literal :value 1}
           (select-keys (lower [:= [:not x] 1]) [:status :reason :value]))))
  (testing "membership outside a literal set is refused"
    (is (= {:status :unsupported :reason :membership-outside-a-literal-set}
           (select-keys (lower [:in [:not x] [:literal [true]]])
                        [:status :reason]))))
  (testing "ansatz-compatible? agrees with the lowering on these shapes"
    (doseq [e [[:= [:not x] true] [:= [:or x y] [:and x z]]
               [:in [:not x] #{true}] [:= [:not x] [:not x]]
               [:< [:not x] 1] [:= [:not x] 1]]]
      (let [refusal (expr/ansatz-refusal e)
            result (lower e)]
        (is (= (nil? refusal) (= :lowered (:status result)))
            (pr-str e))
        (when refusal
          (is (= (:reason refusal) (:reason result)) (pr-str e)))))))

;; ---------------------------------------------------------------------------
;; Refinement trees

(def bool-domain
  "Every program variable is Boolean; the obligations carry the `[false true]`
   encoding."
  {:types {:bool/bool {:schema :boolean}}
   :vars {:x :bool/bool :y :bool/bool :z :bool/bool}})

(defn- var* [x] [:var x])

(defn- not-tree
  "`{P} y := not x {Q}`: assigning a Boolean operator's value."
  []
  {:pre [:= (var* :x) false]
   :post [:= (var* :y) true]
   :frame #{:y}
   :result (var* :y)
   :stmt [:assign {:y [:not (var* :x)]}]})

(defn- or-tree
  "`{P} y := x or z {Q}`: an `:or` used as a value."
  []
  {:pre true
   :post [:= (var* :y) [:or (var* :x) (var* :z)]]
   :frame #{:y}
   :result (var* :y)
   :stmt [:assign {:y [:or (var* :x) (var* :z)]}]})

(deftest trees-with-boolean-terms-lower-every-side-condition
  (doseq [[label tree] [[:not-tree (not-tree)] [:or-tree (or-tree)]]]
    (testing (str label)
      (let [obs (rf/obligations bool-domain tree)
            lowered (update-vals obs ansatz/lower)]
        (is (seq obs))
        (is (every? #(= :ready-to-lower (:status %)) (vals obs))
            (pr-str (update-vals obs #(select-keys % [:status :reason :refusal]))))
        (is (every? #(= :lowered (:status %)) (vals lowered))
            (pr-str (update-vals lowered #(select-keys % [:status :reason]))))
        (testing "the lowered theorem carries the boolean encoding"
          (is (every? #(some? (:encodings %)) (vals lowered))))))))

(deftest the-lowered-trees-compile-and-run
  (let [opts {:require-stamp :unproven}
        compile! (fn [sym triple]
                   (try
                     (binding [*ns* (the-ns test-ns) *err* (StringWriter.)]
                       (eval (list 'hive-domain.refine.lower/defrefined sym triple opts)))
                     {:name (ns-resolve test-ns sym)}
                     (catch Throwable t {:thrown (ex-message t) :data (ex-data t)})))]
    (testing "y := not x"
      (let [{:keys [name] :as outcome} (compile! 'bool-not (not-tree))]
        (is (some? name) (pr-str outcome))
        (when name
          (is (= false (name true)))
          (is (= true (name false))))))
    (testing "y := x or z"
      (let [{:keys [name] :as outcome} (compile! 'bool-or (or-tree))]
        (is (some? name) (pr-str outcome))
        (when name
          (is (= false (name false false)))
          (is (= true (name true false)))
          (is (= true (name false true))))))))

;; ---------------------------------------------------------------------------
;; The kernel proves an obligation over each tree

(defn- kernel-proves?
  [kernel label lowered]
  (nil? ((:prove kernel)
         (symbol (str "boolterm" (System/nanoTime) "_" (name label)))
         (:params lowered) (:prop lowered) (:tactics lowered))))

(deftest ^:kernel the-kernel-proves-a-simple-obligation-over-each-boolean-tree
  (if-let [kernel (tools/kernel)]
    (doseq [[label tree] [[:not-tree (not-tree)] [:or-tree (or-tree)]]
            [id obs] (rf/obligations bool-domain tree)]
      (let [lowered (ansatz/lower obs)]
        (is (= :lowered (:status lowered)) (str label " " id))
        (when (= :lowered (:status lowered))
          (is (true? (kernel-proves? kernel label lowered))
              (str label " " id ": " (pr-str (:prop lowered)))))))
    (kernel/skip! "the boolean-term obligations were not measured")))

(deftest ^:kernel the-kernel-refuses-an-inequality-of-two-false-values
  (if-let [kernel (tools/kernel)]
    (let [differ [:not= x [:and x z]]
          proven? (fn [label law] (kernel-proves? kernel label (lower law)))]
      (is (true? (proven? :differ [:implies [:and x [:not z]] differ])))
      (testing "false for the evaluator: without x both sides are false"
        (is (false? (expr/evaluate [:implies [:not x] differ] {:state {:x false :y false :z false}})))
        (is (false? (proven? :both-false [:implies [:not x] differ])))))
    (kernel/skip! "the inequality of two Boolean values was not measured")))
