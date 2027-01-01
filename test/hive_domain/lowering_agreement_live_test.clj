(ns hive-domain.lowering-agreement-live-test
  "Agreement of the pure evaluator with TLC (alias :test-tla) and with the real
   Ansatz kernel, and of `lower.inductive/successor` with `transition/step`.
   TLC and the kernel print SKIP when their tool is not on the classpath.

   A case is a seeded sample (`gen/sample`), so a failure names a replayable
   expression. A disagreement is a finding: it stays a failing assertion."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.expr :as expr]
            [hive-domain.lower.ansatz :as ansatz]
            [hive-domain.lower.cases :as cases]
            [hive-domain.lower.inductive :as inductive]
            [hive-domain.lower.tla :as tla]
            [hive-domain.lowering-agreement.gen :as gen]
            [hive-domain.lowering-agreement.tools :as tools]
            [hive-domain.transition :as transition]
            [hive-domain.kernel-skip :as kernel]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- tla-boolean [value] (if value "TRUE" "FALSE"))

(defn- tla-literal [value]
  (cond (boolean? value) (tla-boolean value)
        (neg? value) (str "(" value ")")
        :else (str value)))

(defn- bound
  "`text` under a `LET` of the state fields, which a state read lowers to."
  [text state]
  (if (seq state)
    (str "LET " (str/join " " (map (fn [[k v]] (str (name k) " == " (tla-literal v))) state))
         " IN " text)
    text))

(defn- brief [text] (subs (str text) 0 (min 300 (count (str text)))))

(defn- tla-disagreements
  "Cases, each {:expr :state :input}, where TLC's value of the lowering is not
   the evaluator's. A lowering refusal is reported as a disagreement too."
  [cases]
  (let [lowered (mapv (fn [{:keys [expr input]}] (tla/expression expr input)) cases)
        rendered (into {} (keep-indexed (fn [i text]
                                          (when (string? text)
                                            [i (bound text (:state (nth cases i)))])))
                       lowered)
        tlc (tools/tlc-values rendered)]
    (vec (keep-indexed
          (fn [i {:keys [expr state input]}]
            (let [text (nth lowered i)
                  expected (tla-boolean (boolean (expr/evaluate expr {:state state :input input})))
                  actual (get tlc i)]
              (cond
                (map? text) {:expr expr :refused text}
                (not= expected actual)
                {:expr expr :state state :input input :tla text :evaluator expected
                 :tlc (if (map? actual) (brief (:rejected actual)) actual)})))
          cases))))

(defn- closed [expressions] (mapv (fn [e] {:expr e :state {} :input {}}) expressions))

(defmacro ^:private with-tla [& body]
  `(if (tools/tla-available?)
     (do ~@body)
     (println "SKIP TLC agreement: tla2tools not on the classpath; add :test-tla.")))

(deftest ^:integration tlc-agrees-on-closed-expressions-all-backends-support
  (with-tla
    (let [cases (closed (gen/sample (gen/closed-bool 2) 80 100))]
      (is (= [] (tla-disagreements cases))))))

(deftest ^:integration tlc-agrees-on-the-wide-closed-fragment
  (with-tla
    (testing ":min :max :if :in, boolean literals and boolean equality"
      (let [cases (closed (gen/sample (gen/wide-bool 2) 100 200))]
        (is (= [] (tla-disagreements cases)))))))

(deftest ^:integration tlc-agrees-on-state-and-input-reads
  (with-tla
    (testing "state fields are bound in a LET, input fields are substituted"
      (let [cases (mapv (fn [e s i] {:expr e :state s :input i})
                        (gen/sample (gen/open-bool 2) 80 300)
                        (gen/sample gen/open-state 80 400)
                        (gen/sample gen/open-input 80 500))]
        (is (= [] (tla-disagreements cases)))))))

(deftest ^:integration tlc-has-both-verdicts-in-the-samples
  (with-tla
    (let [values (set (map #(boolean (expr/evaluate % {}))
                           (gen/sample (gen/closed-bool 2) 80 100)))]
      (is (= #{true false} values)))))

(def ^:private quotients
  "Every quotient of a dividend in -9..9 by a divisor in -4..4 but zero, as
   literals and as state reads."
  (vec (for [a (range -9 10) b (range -4 5) :when (not (zero? b))
             [left right] [[a b] [[:get [:var :state] :x] [:get [:var :state] :y]]]]
         {:expr [:= [:quot left right] (quot a b)] :state {:x a :y b} :input {}})))

(deftest ^:integration tlc-agrees-on-quot-at-every-sign
  (testing "the evaluator truncates toward zero, as `quot` does"
    (is (every? (fn [{:keys [expr state]}] (true? (expr/evaluate expr {:state state})))
                quotients)))
  (with-tla
    (is (= 304 (count quotients)))
    (is (= [] (tla-disagreements quotients)))
    (testing "a quotient inside either operand of another"
      (is (= [] (tla-disagreements
                 (closed (for [a [-17 -5 0 5 17] b [-3 2] c [-2 3]
                               e [[:quot [:quot a b] c] [:quot a [:quot [:* b 5] c]]]]
                           [:= e (expr/evaluate e {})]))))))))

(deftest ^:integration tlc-gives-no-value-where-quot-has-none
  (with-tla
    (let [least [:- -2147483647 1]
          values (tools/tlc-values
                  {0 (tla/expression [:quot 7 0] {})
                   1 (tla/expression [:quot -7 0] {})
                   2 (tla/expression [:quot least -1] {})})]
      (is (thrown? ArithmeticException (expr/evaluate [:quot -7 0] {})))
      (is (= 2147483648 (expr/evaluate [:quot least -1] {})) "past the integers of TLC")
      (is (every? :rejected (vals values)) (pr-str values)))))

;; ---------------------------------------------------------------------------
;; The kernel

(defonce ^:private run (System/nanoTime))

(defn- kernel-proves?
  "True when the kernel accepts the lowering of `expression` (with the path
   `encodings`, when given), false when it refuses it, :unlowered when the
   lowering refuses the expression."
  ([kernel label i expression] (kernel-proves? kernel label i expression nil))
  ([kernel label i expression encodings]
   (let [lowered (ansatz/lower {:law (keyword (str "agree" run "." label) (str "c" i))
                                :expression expression
                                :encodings encodings})]
     (if (= :lowered (:status lowered))
       (nil? ((:prove kernel) (:theorem lowered) (:params lowered)
                              (:prop lowered) (:tactics lowered)))
       :unlowered))))

(defn- division?
  "True when `expression` states `:quot` or `:mod` anywhere."
  [expression]
  (boolean (some #{:quot :mod} (tree-seq coll? seq expression))))

(defn- division-refusal?
  "True when the lowering refuses `expression` by the NAMED division refusal
   (`:division-not-in-the-kernel`) and `expression` states division: the one
   refusal the generators draw on purpose (`gen/case-int`, `gen/linear-int`)."
  [label expression encodings]
  (and (division? expression)
       (= :division-not-in-the-kernel
          (:reason (ansatz/lower {:law (keyword (str "agree" run "." label) "refusal")
                                  :expression expression
                                  :encodings encodings})))))

(defn- kernel-disagreements
  "Cases whose kernel answer is not the evaluator's truth.

   A refused lowering (`:unlowered`) is a disagreement too, with ONE
   exception: the named refusal of division of an expression that states
   `:quot` or `:mod`. The generators draw division on purpose so that the
   agreement keeps meeting that refusal; the refusal is the lowering stating
   honestly that the kernel has no division, not a verdict that differs. Any
   other refusal, a division refusal under another reason, and every kernel
   verdict (proven or refused) that is not the evaluator's stay findings, so
   a `:kernel true` where the evaluator says false always fails."
  ([kernel label cases] (kernel-disagreements kernel label cases nil))
  ([kernel label cases encodings]
   (vec (keep-indexed
         (fn [i {:keys [expr truth]}]
           (let [answer (kernel-proves? kernel label i expr encodings)]
             (when-not (or (= truth answer)
                           (and (= :unlowered answer)
                                (division-refusal? label expr encodings)))
               {:expr expr :evaluator truth :kernel answer})))
         cases))))

(defmacro ^:private with-kernel [[kernel] & body]
  `(if-let [~kernel (tools/kernel)]
     (do ~@body)
     (kernel/skip! "the kernel agreement was not measured")))

(deftest ^:kernel kernel-agrees-on-closed-expressions
  (with-kernel [kernel]
    (testing "a true closed proposition is proven, a false one refused"
      (let [cases (mapv (fn [e] {:expr e :truth (boolean (expr/evaluate e {}))})
                        (gen/sample (gen/closed-bool 2) 100 100))]
        (is (= [] (kernel-disagreements kernel "closed" cases)))
        (is (< 10 (count (filter :truth cases)) 90)
            "the sample holds both true and false propositions")))))

(defn- pinned
  "`expression` assuming each state and input field the generators draw equals
   its value in `state` and `input`: a closed question about one point."
  [expression state input]
  [:implies
   (into [:and]
         (concat (for [f gen/state-fields] [:= [:get [:var :state] f] (get state f)])
                 (for [f gen/input-fields] [:= [:get [:var :input] f] (get input f)])))
   expression])

(deftest ^:kernel kernel-agrees-at-a-point-of-open-expressions
  (with-kernel [kernel]
    (testing "binders pinned to a state and an input: proven exactly when the
              evaluator says true"
      (let [cases (mapv (fn [e s i]
                          {:expr (pinned e s i)
                           :truth (boolean (expr/evaluate e {:state s :input i}))})
                        (gen/sample (gen/linear-bool 2) 60 600)
                        (gen/sample gen/open-state 60 700)
                        (gen/sample gen/open-input 60 800))]
        (is (= [] (kernel-disagreements kernel "open" cases)))
        (is (< 5 (count (filter :truth cases)) 55))))))

;; The enum fragment: closed `:enum` and `:boolean` paths, coded 0..n-1.

(defn- enum-pinned
  "`expression` assuming every enum and boolean field, and the integer field,
   equals its value in `state`: a closed question about one point."
  [expression state]
  [:implies
   (into [:and]
         (concat (for [field (keys gen/enum-members)]
                   [:= [:get [:var :state] field] (get state field)])
                 [[:= [:get [:var :state] gen/enum-int-field]
                   (get state gen/enum-int-field)]]))
   expression])

(deftest ^:kernel kernel-agrees-at-a-point-of-enum-expressions
  (with-kernel [kernel]
    (testing "enum and boolean paths pinned to a state: proven exactly when the
              evaluator says true on the original (symbolic) values"
      (let [states (gen/sample gen/enum-state 80 1100)
            cases (mapv (fn [e s]
                          {:expr (enum-pinned e s)
                           :truth (boolean (expr/evaluate e {:state s}))})
                        (gen/sample (gen/enum-bool 2) 80 1000)
                        states)]
        (is (= [] (kernel-disagreements kernel "enum" cases gen/enum-encodings)))
        (is (< 10 (count (filter :truth cases)) 70)
            "the sample holds both true and false propositions")))))

(def ^:private enum-domain
  "Every state of the enum fragment: the schema's whole range."
  (vec (for [p (:p gen/enum-members) q (:q gen/enum-members)
             r (:r gen/enum-members) ok (:ok gen/enum-members)
             n (range 0 4)]
         {:p p :q q :r r :ok ok :n n})))

(deftest ^:kernel kernel-proves-an-enum-law-exactly-when-it-holds-in-every-state
  (with-kernel [kernel]
    (testing "an unpinned law over enum paths and `:n` in 0..3: the kernel proves
              it exactly when the evaluator is true on every state of the
              domain (the encoded paths carry their own range antecedents; `:n`
              is bounded by the law)"
      (let [bounded (fn [e] [:implies [:and [:>= [:get [:var :state] :n] 0]
                                       [:<= [:get [:var :state] :n] 3]]
                             e])
            laws (gen/sample (gen/enum-bool 2) 80 1300)
            cases (mapv (fn [e]
                          {:expr (bounded e)
                           :truth (every? #(boolean (expr/evaluate e {:state %}))
                                          enum-domain)})
                        laws)]
        (is (= [] (kernel-disagreements kernel "enum-all" cases gen/enum-encodings)))
        (is (< 0 (count (filter :truth cases))) "some law is a theorem")
        (is (< 0 (count (remove :truth cases))) "some law is not")))))

(deftest ^:kernel kernel-verdicts-on-fixed-enum-cases
  (with-kernel [kernel]
    (let [enc gen/enum-encodings
          p [:get [:var :state] :p]
          q [:get [:var :state] :q]
          ok [:get [:var :state] :ok]
          prove (fn [i e] (kernel-proves? kernel "enum-fixed" i e enc))]
      (testing "theorems over the whole range of the codes"
        (is (true? (prove 1 [:or [:= p :idle] [:or [:= p :running] [:= p :done]]])))
        (is (true? (prove 2 [:in p [:literal #{:idle :running :done}]])))
        (is (true? (prove 3 [:or ok [:not ok]])))
        (is (true? (prove 4 [:implies [:= p q] [:not [:not= p q]]])))
        (is (true? (prove 5 [:not [:in p [:literal #{}]]]))))
      (testing "non-theorems are refused, not proven"
        (is (false? (prove 6 [:= p :idle])))
        (is (false? (prove 7 [:in p [:literal #{:idle :running}]])))
        (is (false? (prove 8 ok)))
        (is (false? (prove 9 [:= p q]))))
      (testing "the lowering refuses what would state the encoding itself"
        (is (= :unlowered (prove 10 [:< p 1])))
        (is (= :unlowered (prove 11 [:= p :paused])))
        (is (= :unlowered (prove 12 [:= p [:get [:var :state] :r]])))))))

(deftest ^:kernel kernel-verdicts-on-fixed-cases
  (with-kernel [kernel]
    (is (true? (kernel-proves? kernel "fixed" 1 [:< [:* 2 3] 7])))
    (is (false? (kernel-proves? kernel "fixed" 2 [:< [:* 2 3] 6])))
    (is (true? (kernel-proves? kernel "fixed" 3 [:implies [:> 1 2] [:> 0 1]])))
    (is (false? (kernel-proves? kernel "fixed" 4 [:and [:< 1 2] [:< 2 1]])))
    (is (true? (kernel-proves? kernel "fixed" 5 [:< [:min 1 2] 3])))
    (is (= :unlowered (kernel-proves? kernel "fixed" 6 [:< [:if true :a 1] 3])))))

(deftest ^:kernel only-the-named-division-refusal-is-not-a-disagreement
  (with-kernel [kernel]
    (let [check (fn [cases] (kernel-disagreements kernel "exclusion" cases))]
      (testing "division is refused by name and leaves the agreement, at either truth"
        (is (= :unlowered (kernel-proves? kernel "exclusion" 1 [:< [:mod -6 5] [:* 3 -4]])))
        (is (= [] (check [{:expr [:< [:mod -6 5] [:* 3 -4]] :truth false}
                          {:expr [:= [:quot 6 2] 3] :truth true}]))))
      (testing "any other refusal is still a disagreement"
        (is (= [{:expr [:< [:if true :a 1] 3] :evaluator true :kernel :unlowered}]
               (check [{:expr [:< [:if true :a 1] 3] :truth true}]))))
      (testing "a kernel verdict that is not the evaluator's still fails"
        (is (= [{:expr [:< [:* 2 3] 7] :evaluator false :kernel true}]
               (check [{:expr [:< [:* 2 3] 7] :truth false}])))))))

;; ---------------------------------------------------------------------------
;; The case-split fragment: :if, :min, :max, chained comparisons, :in over
;; integers. Every new operator is checked here against the evaluator, TLC
;; and the kernel before a stamp may rest on it.

(def ^:private case-leaf gen/open-int-leaf)

(deftest ^:integration tlc-agrees-on-the-case-split-fragment
  (with-tla
    (testing "closed and open expressions; chains are handed to TLA+ as
              `cases/unchained`, the conjunction the Ansatz lowering states"
      (let [closed-cases (closed (gen/sample (gen/case-bool gen/literal-int 2) 80 1500))
            open-cases (mapv (fn [e s i] {:expr e :state s :input i})
                             (gen/sample (gen/case-bool case-leaf 2) 80 1600)
                             (gen/sample gen/open-state 80 1700)
                             (gen/sample gen/open-input 80 1800))
            unchained (fn [c] (update c :expr cases/unchained))
            disagreements (tla-disagreements (mapv unchained (into closed-cases open-cases)))]
        (is (= [] disagreements))))))

(deftest ^:kernel kernel-agrees-on-the-case-split-fragment
  (with-kernel [kernel]
    (testing "closed: proven exactly when the evaluator says true"
      (let [cases (mapv (fn [e] {:expr e :truth (boolean (expr/evaluate e {}))})
                        (gen/sample (gen/case-bool gen/literal-int 2) 80 1900))]
        (is (= [] (kernel-disagreements kernel "case-closed" cases)))
        (is (< 10 (count (filter :truth cases)) 70))))
    (testing "open, at a point: binders pinned to a state and an input"
      (let [cases (mapv (fn [e s i]
                          {:expr (pinned e s i)
                           :truth (boolean (expr/evaluate e {:state s :input i}))})
                        (gen/sample (gen/case-bool case-leaf 1) 60 2000)
                        (gen/sample gen/open-state 60 2100)
                        (gen/sample gen/open-input 60 2200))]
        (is (= [] (kernel-disagreements kernel "case-open" cases)))
        (is (< 5 (count (filter :truth cases)) 55))))))

(deftest ^:kernel kernel-verdicts-per-new-operator
  (with-kernel [kernel]
    (let [x [:get [:var :state] :x]
          y [:get [:var :state] :y]
          prove (fn [i e] (kernel-proves? kernel "per-operator" i e))]
      (testing "theorems over every integer"
        (is (true? (prove 1 [:<= [:min x y] x])))
        (is (true? (prove 2 [:>= [:max x y] y])))
        (is (true? (prove 3 [:>= [:if [:< x 0] [:- 0 x] x] 0])))
        (is (true? (prove 4 [:implies [:< x y] [:< x [:+ x 1] [:+ y 1]]])))
        (is (true? (prove 5 [:implies [:in x #{1 2}] [:<= 1 x 2]]))))
      (testing "non-theorems are refused, not proven"
        (is (false? (prove 6 [:= [:min x y] x])))
        (is (false? (prove 7 [:> [:max x y] y])))
        (is (false? (prove 8 [:> [:if [:< x 0] [:- 0 x] x] 0])))
        (is (false? (prove 9 [:< x y 3])))
        (is (false? (prove 10 [:in x #{1 2}])))))))

;; ---------------------------------------------------------------------------
;; Inductive successor against the transition step

(def ^:private state-domain
  (vec (for [x (range -2 3) y (range -2 3) ok [false true]] {:x x :y y :ok ok})))

(def ^:private input-domain [{:k -1} {:k 0} {:k 2}])

(defn- transitions [n seed]
  (mapv (fn [guard x y ok]
          {:id :t/step :input-domain input-domain :state-domain state-domain
           :guard guard :updates {:x x :y y :ok ok}})
        (gen/sample (gen/open-bool 1) n seed)
        (gen/sample (gen/open-int 2) n (+ seed 1000))
        (gen/sample (gen/open-int 2) n (+ seed 2000))
        (gen/sample (gen/open-bool 1) n (+ seed 3000))))

(deftest successor-at-the-state-equals-the-original-at-the-step
  (let [fired (atom 0)
        failures (atom [])]
    (doseq [[transition invariant] (map vector (transitions 60 900)
                                        (gen/sample (gen/open-bool 2) 60 1200))
            state (take-nth 5 state-domain)
            input input-domain]
      (when-let [next-state (transition/step transition state input)]
        (swap! fired inc)
        (let [successor (inductive/successor invariant (:updates transition) input)
              at-current (expr/evaluate successor {:state state :input input})
              at-next (expr/evaluate invariant {:state next-state :input input})]
          (when (not= (boolean at-current) (boolean at-next))
            (swap! failures conj {:invariant invariant :updates (:updates transition)
                                  :state state :input input :next next-state
                                  :successor successor :at-current at-current
                                  :at-next at-next})))))
    (is (= [] @failures))
    (is (< 100 @fired) "enough transitions fire for the claim to mean something")))

(deftest successor-replacements-are-simultaneous
  (let [x [:get [:var :state] :x]
        y [:get [:var :state] :y]
        successor (inductive/successor [:< x y] {:x y :y x} {})]
    (is (= [:< y x] successor))
    (is (= (expr/evaluate [:< x y] {:state {:x 2 :y 1}})
           (expr/evaluate successor {:state {:x 1 :y 2}})))))
