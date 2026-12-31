(ns hive-domain.expr-collection-test
  "Collection operators of `hive-domain.expr`: `:count`, `:nth` and the
   bounded quantifiers `:every` / `:some`.

   Evaluator semantics (empty collection, out-of-range `:nth`, type faults,
   Kleene reading, shadowing), parity of the evaluator with Clojure on
   generated vectors, parity with each lowering (TLA+ through TLC, the
   Ansatz kernel, Recife/defrefined Clojure forms), the named refusals of a
   lowering that cannot take an operator, a killed mutated quantifier body,
   and the measured growth of a collection-valued state domain."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [clojure.test.check.generators :as gen]
            [hive-domain.emit.recife :as recife]
            [hive-domain.expr :as expr]
            [hive-domain.expr.collection :as collection]
            [hive-domain.lower.ansatz :as ansatz]
            [hive-domain.lower.tla :as tla]
            [hive-domain.refine.lower :as refine-lower]
            [hive-domain.check-machine :as check-machine]
            [hive-domain.core.values :as neutral-values]
            [hive-domain.values :as finite]
            [hive-domain.lowering-agreement.tools :as tools]
            [hive-domain.kernel-skip :as kernel-skip]
            [hive-domain.examples.refine :as refine]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.machine :as machine]
            [hive-domain.emit.tla :as emit-tla]
            [malli.core :as m]
            [hive-domain.schema :as schema]
            [hive-domain.lower.inductive :as inductive]
            [hive-domain.proof :as proof]
            [hive-domain.transition :as transition]
            [hive-domain.tools :as runtime-tools]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- sample
  "Reproducible sample, also when drawn for a nested doseq."
  [generator]
  (mapv #(gen/generate generator 8 %) (range 20)))

(def small-int (gen/choose -4 4))

(def vector-of-ints
  "A vector of 0 to 4 small integers."
  (gen/vector small-int 0 4))

(def truthy-bools
  "A proposition: a literal boolean or a comparison over a bound variable."
  (gen/one-of [(gen/return true) (gen/return false) (gen/return nil)]))

;; ----------------------------------------------------------- the evaluator

(deftest count-and-nth
  (testing "`[:count c]` is the length of a sequential value"
    (is (= 0 (expr/evaluate [:count [:literal []]] {})))
    (is (= 3 (expr/evaluate [:count [:literal [1 2 3]]] {})))
    (is (= 2 (expr/evaluate [:count [:literal [1 2]]] {})))
    (is (= 2 (expr/evaluate [:count [:var :v]] {:v [4 5]}))))
  (testing "`[:nth c i]` is the element at the 0-based index i"
    (is (= 1 (expr/evaluate [:nth [:literal [1 2 3]] 0] {})))
    (is (= 3 (expr/evaluate [:nth [:literal [1 2 3]] 2] {})))
    (is (= 5 (expr/evaluate [:nth [:var :v] 1] {:v [4 5]}))))
  (testing "an out-of-range `:nth` is a typed fault, never nil or a throw"
    (is (= {:hive-domain/fault :index-out-of-range :index 3 :count 3}
           (expr/evaluate [:nth [:literal [1 2 3]] 3] {})))
    (is (= {:hive-domain/fault :index-out-of-range :index -1 :count 3}
           (expr/evaluate [:nth [:literal [1 2 3]] -1] {})))
    (is (= {:hive-domain/fault :index-out-of-range :index 0 :count 0}
           (expr/evaluate [:nth [:literal []] 0] {})))
    (is (expr/fault? (expr/evaluate [:nth [:literal [1]] 1] {}))))
  (testing "a non-sequential collection and a non-integer index are faults"
    (is (= :not-a-collection (:hive-domain/fault (expr/evaluate [:count [:literal 7]] {}))))
    (is (= :not-a-collection (:hive-domain/fault (expr/evaluate [:count [:literal #{1 2}]] {}))))
    (is (= :not-a-collection (:hive-domain/fault (expr/evaluate [:nth [:literal 7] 0] {}))))
    (is (= {:hive-domain/fault :non-integer-index :index :a}
           (expr/evaluate [:nth [:literal [1 2]] :a] {}))))
  (testing "the fault of an argument is passed up unchanged"
    (is (= {:hive-domain/fault :unbound-variable :variable :v}
           (expr/evaluate [:count [:var :v]] {})))
    (is (= {:hive-domain/fault :unbound-variable :variable :v}
           (expr/evaluate [:nth [:var :v] 0] {})))))

(deftest quantified-operators
  (testing "`:every` and `:some` over a collection and over a range"
    (is (true? (expr/evaluate [:every [:x [:literal [2 4 6]]] [:< [:var :x] 10]] {})))
    (is (false? (expr/evaluate [:every [:x [:literal [2 4 6]]] [:< [:var :x] 5]] {})))
    (is (true? (expr/evaluate [:some [:x [:literal [2 4 6]]] [:= [:var :x] 4]] {})))
    (is (false? (expr/evaluate [:some [:x [:literal [2 4 6]]] [:= [:var :x] 5]] {})))
    (is (true? (expr/evaluate [:every [:k 0 4] [:< [:var :k] 4]] {})))
    (is (false? (expr/evaluate [:every [:k 0 5] [:< [:var :k] 4]] {})))
    (is (true? (expr/evaluate [:some [:k 1 4] [:= [:var :k] 3]] {})))
    (is (false? (expr/evaluate [:some [:k 1 4] [:= [:var :k] 0]] {})))
    (is (true? (expr/evaluate [:every [:x [:literal [1 2]]] [:< [:var :x] [:var :n]]] {:n 3}))))
  (testing "the empty collection and the empty range are `:every` true, `:some` false"
    (is (true? (expr/evaluate [:every [:x [:literal []]] false] {})))
    (is (false? (expr/evaluate [:some [:x [:literal []]] true] {})))
    (is (true? (expr/evaluate [:every [:k 3 3] false] {})))
    (is (false? (expr/evaluate [:some [:k 3 3] true] {})))
    (is (true? (expr/evaluate [:every [:k 4 3] false] {})) "an inverted range is empty"))
  (testing "Kleene reading, as `:and` / `:or` read nil"
    (is (nil? (expr/evaluate [:every [:x [:literal [true nil]]] [:var :b]] {:b nil})))
    (is (true? (expr/evaluate [:every [:x [:literal [true nil]]] [:var :b]] {:b true})))
    (is (false? (expr/evaluate [:every [:x [:literal [true nil false]]] [:var :x]] {}))
        "a decided false instance decides `:every` even beside undecided ones")
    (is (true? (expr/evaluate [:some [:x [:literal [false nil true]]] [:var :x]] {}))
        "a decided true instance decides `:some`")
    (is (nil? (expr/evaluate [:some [:x [:literal [false nil]]] [:var :x]] {}))))
  (testing "a fault is answered at once, after the instance that decides"
    (is (= :index-out-of-range
           (:hive-domain/fault
            (expr/evaluate [:every [:x [:literal [0 7]]]
                            [:= [:nth [:literal [9]] [:var :x]] 9]] {})))
        "an instance past the first that faults on an out-of-range index")
    (is (false? (expr/evaluate
                 [:every [:x [:literal [7 0]]]
                  [:and [:= [:var :x] 0]
                   [:= [:nth [:literal [9]] [:var :x]] 9]]] {}))
        "a false instance decides `:every` before a later instance can fault"))
  (testing "a binder over a non-sequential value or a non-integer range bound faults"
    (is (= :not-a-collection
           (:hive-domain/fault (expr/evaluate [:every [:x [:literal 7]] true] {}))))
    (is (= {:hive-domain/fault :non-integer-bound :bound :a}
           (expr/evaluate [:some [:k :a 3] true] {}))))
  (testing "an inner binder shadows an outer one"
    (is (true? (expr/evaluate
                [:every [:x [:literal [1 2]]] [:every [:x [:literal [3]]] [:= [:var :x] 3]]] {})))))

(deftest syntax-and-free-names
  (is (expr/expression? [:count [:literal [1 2]]]))
  (is (expr/expression? [:nth [:literal [1 2]] 0]))
  (is (expr/expression? [:every [:x [:literal [1 2]]] [:< [:var :x] 3]]))
  (is (expr/expression? [:some [:k 0 3] [:= [:var :k] 2]]))
  (testing "a malformed binder, an operator-named binder and a wrong arity are refused"
    (is (not (expr/expression? [:every [:x] true])))
    (is (not (expr/expression? [:every [:x [:literal [1]] 2 3] true])))
    (is (not (expr/expression? [:every [1 [:literal [1]]] true])))
    (is (not (expr/expression? [:every [:= [:literal [1]]] true])))
    (is (not (expr/expression? [:count])))
    (is (not (expr/expression? [:nth [:literal [1]]])))
    (is (not (expr/expression? [:some [:x [:literal [1]]]]))))
  (testing "`variables-in` returns the free names only; `operators-in` reads the binder as a binder"
    (is (= #{:y} (expr/variables-in [:every [:x [:literal [1 2]]] [:< [:var :x] [:var :y]]])))
    (is (= #{:vs :y} (expr/variables-in [:every [:x [:var :vs]] [:< [:var :x] [:var :y]]])))
    (is (= #{:var :literal :every :<} (expr/operators-in [:every [:x [:literal [1 2]]] [:< [:var :x] [:var :y]]]))))
  (testing "every operator of the vocabulary is answered by the evaluator's table"
    (is (every? (set (keys @#'expr/evaluators)) expr/operators))
    (is (every? expr/operators (keys @#'expr/evaluators)))))

(deftest capture-avoiding-substitution
  (testing "a binder shadows a binding of the same name for its body only"
    (is (= [:every [:x [:literal [1 2]]] [:< [:var :x] [:var :x]]]
           (expr/substitute [:every [:x [:literal [1 2]]] [:< [:var :x] [:var :x]]]
                            {:x 10}))
        "the bound name is not substituted inside its own body")
    (is (= [:and [:every [:x_1 [:literal [1 2]]] [:< [:var :x_1] [:var :x]]]
                  [:= 5 [:var :x]]]
           (expr/substitute [:and [:every [:x [:literal [1 2]]] [:< [:var :x] [:var :y]]]
                             [:= [:var :x] [:var :y]]]
                            {:x 5 :y [:var :x]}))
        "outside the binder the binding applies, and inside it the binder is renamed"))
  (testing "a binder that would capture a free variable of a replacement is renamed"
    (let [substituted (expr/substitute [:every [:x [:literal [1 2]]] [:< [:var :x] [:var :y]]]
                                       {:y [:var :x]})]
      (is (= :every (first substituted)))
      (is (= :x_1 (first (second substituted))))
      (is (= [:var :x] (last (nth substituted 2))))))
  (testing "a literal is a value and is never rewritten"
    (is (= [:count [:literal [1 2]]] (expr/substitute [:count [:literal [1 2]]] {:literal 7}))))
  (testing "evaluation agrees before and after a capture-avoiding substitution"
    (doseq [v (sample vector-of-ints) n (sample small-int)]
      (let [e [:every [:x [:literal v]] [:< [:var :x] [:var :n]]]
            s (expr/substitute e {:n [:var :y]})]
        (is (= (expr/evaluate e {:n n}) (expr/evaluate s {:y n}))
            (pr-str [e n]))))))

(deftest successor-respects-lexical-scope
  (let [n [:get [:var :state] :n]
        shadowed [:every [:state 0 1] [:= n 1]]
        free-in-update [:every [:x [:literal [2]]] [:= n [:var :x]]]
        source [:some [:input [:var :input] 2] [:= [:var :input] 1]]]
    (is (false? (expr/evaluate (inductive/successor shadowed {:n 1} nil) {:state {:n 1}})))
    (is (false? (expr/evaluate (inductive/successor free-in-update {:n [:var :x]} nil) {:x 9})))
    (is (true? (expr/evaluate (inductive/successor n {:n source} 1) {})))
    (is (false? (expr/evaluate (inductive/successor n {:n source} 2) {})))))

(deftest ^:kernel bound-input-cannot-prove-a-different-transition
  (let [n [:get [:var :state] :n]
        invariant [:= n 0]
        move {:state :scope/state :input :scope/input :input-domain [1]}
        spec {:domain/id :scope/v1 :operations {}
              :types {:scope/state [:map {:closed true} [:n [:int {:min 0 :max 1}]]]
                      :scope/input [:int {:min 1 :max 1}]}
              :laws {:scope/inv {:kind :invariant :params {:state :scope/state}
                                  :assert invariant :targets #{:ansatz}}}
              :machines {:scope/m {:state :scope/state :initial {:n 0} :invariants [:scope/inv]
                                   :transitions {:scope/go (assoc move :id :scope/go :guard true
                                                                   :updates {:n [:if [:every [:input 0 1] [:= [:var :input] 1]] 0 1]})
                                                 :scope/back (assoc move :id :scope/back :guard [:= n 1]
                                                                     :updates {:n 0})}}}}
        compiled (domain/compile-domain spec)
        go (get-in compiled [:machines :scope/m :transitions :scope/go])
        next-state (transition/step go {:n 0} 1)
        dir (.toFile (java.nio.file.Files/createTempDirectory "scope-proof" (make-array java.nio.file.attribute.FileAttribute 0)))]
    (is (= [[:reachable-violates-invariant {:n 1}]]
           (map (juxt :reason :state) (:errors (domain/check spec))))
        "the false invariant is the only thing wrong with the spec")
    (is (= {:n 1} next-state))
    (is (false? (expr/evaluate invariant {:state next-state})))
    (try
      (if-let [ports (runtime-tools/ansatz-ports dir)]
        (let [proved (proof/prove! compiled (proof/ansatz-backend ports))
              entries (:proofs proved)]
          (is (true? (get-in entries [(inductive/obligation-id :scope/m :scope/inv ["init"]) :verified?])) "positive kernel control")
          (is (not= :proven (get-in entries [(inductive/obligation-id :scope/m :scope/inv ["step" :scope/go 1]) :status])))
          (is (= :open (get-in proved [:report :assurance :inductive :scope/m :scope/inv :status]))))
        (kernel-skip/skip! "the live inductive counterexample was not proved"))
      (finally (run! #(java.nio.file.Files/deleteIfExists (.toPath %)) (reverse (file-seq dir)))))))

;; ------------------------------------------------------- parity with Clojure

(defn- clojure-every [v n] (every? #(< % n) v))
(defn- clojure-some [v n] (boolean (some #(= % n) v)))

(deftest evaluator-agrees-with-clojure-on-generated-vectors
  (doseq [[v n i] (sample (gen/tuple vector-of-ints small-int small-int))]
    (testing (pr-str [v n i])
      (is (= (count v) (expr/evaluate [:count [:literal v]] {})))
      (is (= (clojure-every v n)
             (expr/evaluate [:every [:x [:literal v]] [:< [:var :x] [:var :n]]] {:n n})))
      (is (= (clojure-some v n)
             (expr/evaluate [:some [:x [:literal v]] [:= [:var :x] [:var :n]]] {:n n})))
      (is (= (get v i :out-of-range)
             (let [r (expr/evaluate [:nth [:literal v] i] {})]
               (if (expr/fault? r) :out-of-range r))))
      (is (= (every? #(< % n) (range -2 3))
             (expr/evaluate [:every [:k -2 3] [:< [:var :k] [:var :n]]] {:n n})))
      (is (= (boolean (some #(= % n) (range -2 3)))
             (expr/evaluate [:some [:k -2 3] [:= [:var :k] [:var :n]]] {:n n}))))))

;; ----------------------------------------------------- parity with the kernel

(def ^:private run (System/nanoTime))

(defn- kernel-proves?
  "True when the kernel accepts the lowering (a proposition it proves), false
   when it refuses it, `:unlowered` when the lowering refuses the expression."
  [kernel label i expression]
  (let [lowered (ansatz/lower {:law (keyword (str "coll" run "." label) (str "c" i))
                               :expression expression})]
    (if (= :lowered (:status lowered))
      (nil? ((:prove kernel) (:theorem lowered) (:params lowered)
             (:prop lowered) (:tactics lowered)))
      :unlowered)))

(defmacro ^:private with-kernel [[kernel] & body]
  `(if-let [~kernel (tools/kernel)]
     (do ~@body)
     (kernel-skip/skip! "the collection kernel parity was not measured")))

(deftest ^:kernel kernel-agrees-with-the-evaluator-on-static-collection-cases
  (with-kernel [kernel]
    (let [pinned (fn [e n]
                   [:implies [:= [:var :n] [:literal n]] e])
          cases (vec (for [v (take 12 (sample vector-of-ints))
                           n (take 3 (sample small-int))
                           e [[:every [:x [:literal v]] [:< [:var :x] [:var :n]]]
                              [:some [:x [:literal v]] [:= [:var :x] [:var :n]]]]]
                       {:expr (pinned e n) :truth (boolean (expr/evaluate e {:n n}))}))]
      (is (seq cases))
      (is (some :truth cases) "the sample holds a true proposition")
      (is (some (complement :truth) cases) "and a false one")
      (doseq [[i {:keys [expr truth]}] (map-indexed vector cases)]
        (is (= truth (kernel-proves? kernel "static" i expr))
            (pr-str expr))))))

(deftest ansatz-unrolls-what-is-static-and-refuses-a-collection-path-by-name
  (testing "a static collection is unrolled into comparisons the kernel states"
    (let [lowered (ansatz/lower {:law :t/static
                                 :expression [:= [:count [:literal [1 2 3]]] 3]})]
      (is (= :lowered (:status lowered)))
      (is (= '(= Int 3 3) (:prop lowered))))
    (let [lowered (ansatz/lower {:law :t/some
                                 :expression [:some [:k 0 3] [:= [:var :k] 2]]})]
      (is (= :lowered (:status lowered)))
      (is (= '(Or (Or (= Int 0 2) (= Int 1 2)) (= Int 2 2)) (:prop lowered)))))
  (testing "a collection-valued read is outside the kernel and refused by name"
    (is (= :collection-not-in-the-kernel
           (:reason (ansatz/lower {:law :t/count
                                   :expression [:= [:count [:get [:var :state] :xs]] 2]}))))
    (is (= :collection-not-in-the-kernel
           (:reason (ansatz/lower {:law :t/nth
                                   :expression [:= [:nth [:get [:var :state] :xs] 0] 1]}))))
    (is (= :collection-not-in-the-kernel
           (:reason (ansatz/lower {:law :t/every
                                   :expression [:every [:x [:get [:var :state] :xs]]
                                               [:< [:var :x] 5]]})))))
  (testing "every other refusal is named too, never silently mistranslated"
    (is (= :index-not-static
           (:reason (ansatz/lower {:law :t/idx
                                   :expression [:= [:nth [:literal [1 2]] [:var :i]] 1]}))))
    (is (= :index-out-of-range
           (:reason (ansatz/lower {:law :t/oor
                                   :expression [:= [:nth [:literal [1 2]] 5] 1]}))))
    (is (= :range-not-static
           (:reason (ansatz/lower {:law :t/rng
                                   :expression [:every [:k 0 [:var :hi]] [:< [:var :k] 2]]}))))
    (is (= :unroll-limit
           (:reason (ansatz/lower {:law :t/lim
                                   :expression [:every [:k 0 (inc collection/unroll-limit)]
                                               [:< [:var :k] 2]]}))))
    (is (= :malformed-binder
           (:reason (ansatz/lower {:law :t/malformed
                                   :expression [:every [:x] true]}))))))

(deftest ansatz-kernel-stays-honest-on-a-collection-valued-state-domain
  (testing "a machine invariant over a collection-valued state field is not
            :ready-to-lower: the kernel refuses it by name, so it stays
            :tested/:model-checked and is never a false :proven"
    (let [refusal (expr/ansatz-refusal [:= [:count [:get [:var :state] :xs]] 2])]
      (is (= :collection-not-in-the-kernel (:reason refusal)))
      (is (not (expr/ansatz-compatible? [:= [:count [:get [:var :state] :xs]] 2]))))))

;; --------------------------------------------------------- parity with TLA+

(defn- tla-boolean [v] (if v "TRUE" "FALSE"))

(defn- tla-literal [v] (tla/expression [:literal v] {}))

(defn- tla-bound [text state]
  (if (seq state)
    (str "LET " (str/join " " (map (fn [[k v]] (str (name k) " == " (tla-literal v))) state))
         " IN " text)
    text))

(defmacro ^:private with-tla [& body]
  `(if (tools/tla-available?)
     (do ~@body)
     (println "SKIP TLC collection parity: tla2tools not on the classpath; add :test-tla.")))

(deftest ^:integration tlc-agrees-with-the-evaluator-on-collection-operators
  (with-tla
    (let [n [:get [:var :state] :n]
          operators (fn [v]
                      [[:every [:x [:literal v]] [:< [:var :x] n]]
                       [:some [:x [:literal v]] [:= [:var :x] n]]
                       [:= [:count [:literal v]] n]])
          cases (vec (for [v (take 10 (sample vector-of-ints))
                           k (take 3 (sample small-int))
                           e (operators v)]
                       {:expr e :state {:n k} :input {}}))
          texts (into {} (map-indexed
                          (fn [i {:keys [expr state input]}]
                            [i (tla-bound (tla/expression expr input) state)])
                          cases))
          tlc (tools/tlc-values texts)]
      (is (seq cases))
      (doseq [[i {:keys [expr state]}] (map-indexed vector cases)]
        (let [expected (tla-boolean (boolean (expr/evaluate expr {:state state})))
              actual (get tlc i)]
          (is (string? actual) (pr-str [i expr actual]))
          (is (= expected actual) (pr-str [i expr expected actual])))))))

(deftest tla-lowering-refuses-by-name-what-it-cannot-take
  (testing "a binder named :state or :input is refused, and a bad binder too"
    (is (= :binder-shadows-a-root
           (:reason (tla/expression [:every [:state [:literal [1 2]]] [:< [:var :state] 3]] {}))))
    (is (= :malformed-binder
           (:reason (tla/expression [:every [:x] true] {}))))
    (is (= :wrong-arity
           (:reason (tla/expression [:count 1 2] {}))))
    (is (= :unlowered-variable
           (:reason (tla/expression [:var :x] {})))))
  (testing "an out-of-range `:nth` is a TLC evaluation error, as the evaluator
            faults; the text is still rendered"
    (is (= "(<<1, 2>>)[5 + 1]"
           (tla/expression [:nth [:literal [1 2]] 5] {})))))

(deftest tla-count-requires-a-known-sequence
  (let [input-xs [:get [:var :input] :xs]
        state-xs [:get [:var :state] :xs]]
    (doseq [[source input] [[[:literal "abc"] {}]
                            [[:literal :abc] {}]
                            [input-xs {:xs "abc"}]
                            [state-xs {}]
                            [[:literal #{1}] {}]
                            [[:if true [:literal [1]] [:literal "abc"]] {}]]]
      (is (= {:status :unsupported :reason :unsupported-count-source
              :operator :count :source source}
             (tla/expression [:count source] input))))
    (is (= "Len(<<1>>)" (tla/expression [:count input-xs] {:xs [1]})))
    (is (= "Len(xs)" (tla/expression [:count state-xs] {} {:state-sequences #{:xs}})))
    (is (= "Len((IF TRUE THEN <<1>> ELSE <<>>))"
           (tla/expression [:count [:if true [:literal [1]] [:literal []]]] {})))
    (is (= :unsupported-literal (:reason (tla/expression [:count [:literal [nil]]] {}))))))

;; ------------------------------------------- parity with the Clojure lowering

(deftest recife-form-agrees-with-the-evaluator-on-generated-vectors
  (doseq [e [[:every [:db [:get [:var :state] :xs]] [:< [:var :db] [:get [:var :state] :n]]]
             [:some [:x [:get [:var :state] :xs]] [:= [:var :x] [:get [:var :state] :n]]]
             [:some [:x [:literal [nil false]]] [:var :x]]
             [:every [:x [:literal [true nil]]] [:var :x]]
             [:count [:get [:var :state] :xs]]]]
    (let [f (eval (list 'fn ['db] (recife/expression-form e {:state 'db})))]
      (doseq [[v n] (sample (gen/tuple vector-of-ints small-int))]
        (let [db {:xs v :n n}]
          (is (= (expr/evaluate e {:state db}) (f db)) (pr-str [e db])))))))

(defn- root-cause
  [e]
  (if-let [cause (.getCause e)] (recur cause) e))

(defn- defrefined-with
  "Expand and evaluate a single-assignment triple for `defrefined` and return
   the fn, or the refusal data: the expansion's own `ex-data`, keyed by
   `refine-lower/*` reasons, else the root cause of a compile or eval error."
  [sym triple]
  (try
    (let [form (:form (refine-lower/expansion sym triple {:require-stamp :unproven}))]
      (binding [*ns* (the-ns 'hive-domain.expr-collection-test)]
        (eval form))
      (ns-resolve 'hive-domain.expr-collection-test sym))
    (catch Throwable e
      (let [root (root-cause e)]
        (or (ex-data root) (ex-data e)
            {:error (or (ex-message root) (str root))})))))

(defn- generated-value [f & args]
  (try (apply f args)
       (catch clojure.lang.ExceptionInfo e (ex-data e))))

(defn- clojure-pair [expression]
  (let [recife (eval (list 'fn ['s] (recife/expression-form expression {:state 's})))
        refined (defrefined-with 'collection-result
                  {:pre true :post true :frame #{:r} :result [:var :r]
                   :stmt [:assign {:r expression}]})]
    (when-not (var? refined) (throw (ex-info "Refinement refused" refined)))
    [recife (if (contains? (expr/variables-in expression) :state)
              @refined (let [f @refined] (fn [_] (f))))]))

(deftest both-clojure-emitters-preserve-collection-checks-and-kleene
  (doseq [[e expected] [[[:nth [:literal [99]] 0.5] :non-integer-index]
                        [[:nth [:literal [99]] 4294967296] :index-out-of-range]
                        [[:nth [:literal [9]] 1] :index-out-of-range]
                        [[:count [:literal nil]] :not-a-collection]
                        [[:some [:x [:literal nil]] true] :not-a-collection]
                        [[:every [:x #{1 2}] true] :not-a-collection]
                        [[:some [:x 0.5 2] true] :non-integer-bound]
                        [[:nth [:literal '(9 10)] 0] 9]
                        [[:nth [:literal '[anything]] 0] 'anything]
                        [[:some [:x [:literal [false nil]]] [:or [:var :x] false]] nil]
                        [[:every [:x [:literal [true nil]]] [:and [:var :x] true]] nil]
                        [[:some [:x [:literal [nil]]] [:implies true [:var :x]]] nil]
                        [[:in nil [:literal [false nil]]] true]
                        [[:in false [:literal [false nil]]] true]
                        [[:in 0 [:literal [false nil]]] false]
                        [[:or true [:= [:nth [:literal []] 0] 2]] true]]]
    (testing (pr-str e)
      (let [value (expr/evaluate e {})]
        (is (= expected (if (expr/fault? value) (:hive-domain/fault value) value)))
        (doseq [f (clojure-pair e)]
          (is (= value (generated-value f {}))))))))

(deftest generated-negation-of-nil-is-true
  (doseq [e [[:not nil]
             [:and [:not nil] true]
             [:or [:not nil] false]
             [:implies [:not nil] true]
             [:implies true [:not nil]]
             [:every [:x [:literal [nil]]] [:not [:var :x]]]]]
    (is (true? (expr/evaluate e {})) (pr-str e))
    (doseq [f (clojure-pair e)]
      (is (true? (f {})) (pr-str e)))))

(deftest tla-membership-refuses-lossy-or-unknown-representations
  (let [read-xs [:get [:var :state] :xs]
        input-xs [:get [:var :input] :xs]]
    (is (= :unsupported-membership-source (:reason (tla/expression [:in false read-xs] {}))))
    (is (= :unsupported-literal (:reason (tla/expression [:in false #{nil}] {}))))
    (is (= :unsupported-literal (:reason (tla/expression [:in false [:literal [nil]]] {}))))
    (is (= :unsupported-input-value (:reason (tla/expression [:in false input-xs] {:xs [nil]}))))
    (is (= :unsupported-literal (:reason (tla/expression [:nth [:literal [99]] 0.5] {}))))))

(deftest ^:integration generated-membership-agrees-across-emitters
  (let [xs [:get [:var :state] :xs]
        needle [:get [:var :state] :needle]
        cases (vec (for [alphabet [[false true] [:a/key :b/key] [nil false true]]
                         :let [gen (gen/elements alphabet)]
                         [v x] (into [[[] (first alphabet)] [alphabet (first alphabet)]]
                                     (sample (gen/tuple (gen/vector gen 0 4) gen)))
                         e [[:in needle xs]
                            [:= [:some [:x xs] [:and [:in [:var :x] xs]
                                                 [:every [:x 0 2] [:in needle xs]]]]
                             [:in needle [:literal v]]]]]
                     {:expr e :state {:xs v :needle x}}))
        cases (into cases [{:expr [:every [:x [:literal [:a/key]]] [:= [:var :x] :b/key]]}
                           {:expr [:some [:x [:literal [:a/key :b/key]]] [:not= [:var :x] :a/key]]}
                           {:expr [:= :a/key "a/key"]}
                           {:expr [:= [:nth [:literal '(9 10)] 0] 9]}])
        probes (mapv (fn [{:keys [expr state] :as row}]
                       (let [expected (expr/evaluate expr {:state state})
                             nil-state? (and state (or (nil? (:needle state)) (some nil? (:xs state))))
                             text (when-not nil-state?
                                    (tla/expression expr {} {:state-sequences #{:xs}}))]
                         (doseq [f (clojure-pair expr)]
                           (is (= expected (generated-value f state)) (pr-str row)))
                         (if nil-state?
                           (is (= :unsupported-input-value
                                  (:reason (tla/expression [:in false [:get [:var :input] :xs]] {:xs [nil]}))))
                           (is (string? text) (pr-str [row text])))
                         (when (string? text) [(tla-bound text state) expected])))
                     cases)]
    (with-tla
      (let [texts (into {} (keep-indexed (fn [i row] (when row [i (first row)]))) probes)
            actual (tools/tlc-values texts)]
        (is (< 50 (count texts)))
        (doseq [[i text] texts]
          (is (= (tla-boolean (second (probes i))) (get actual i))
              (pr-str [(cases i) text])))))))

(deftest defrefined-lowers-collection-operators-to-running-clojure
  (testing "the generated function counts, indexes and quantifies as the
            evaluator reads the same expressions"
    (let [triple {:pre true
                  :post [:= [:var :r] [:count [:var :xs]]]
                  :frame #{:r}
                  :result [:var :r]
                  :stmt [:assign {:r [:count [:var :xs]]}]}
          f (defrefined-with 'coll-count triple)]
      (is (var? f) (pr-str f))
      (when (var? f)
        (doseq [v (sample vector-of-ints)]
          (is (= (count v) (f v)) (pr-str v)))))
    (let [triple {:pre true
                  :post true
                  :frame #{:r}
                  :result [:var :r]
                  :stmt [:assign {:r [:every [:x [:var :xs]] [:< [:var :x] [:var :n]]]}]}
          f (defrefined-with 'coll-every triple)]
      (is (var? f) (pr-str f))
      (when (var? f)
        (doseq [v (sample vector-of-ints) n (sample small-int)]
          ;; the generated function takes its arguments sorted by name: :n, :xs
          (is (= (boolean (expr/evaluate [:every [:x [:var :xs]] [:< [:var :x] [:var :n]]]
                                         {:xs v :n n}))
                 (boolean (f n v)))
              (pr-str [v n])))))
    (let [triple {:pre true
                  :post true
                  :frame #{:r}
                  :result [:var :r]
                  :stmt [:assign {:r [:nth [:var :xs] 0]}]}
          f (defrefined-with 'coll-nth triple)]
      (is (var? f) (pr-str f))
      (when (var? f)
        (doseq [v (sample vector-of-ints) :when (seq v)]
          (is (= (first v) (f v)) (pr-str v))))))
  (testing "an operator the fragment does not lower is refused by name"
    (let [triple {:pre true :post true :frame #{:r} :result [:var :r]
                  :stmt [:assign {:r [:quot [:var :xs] 2]}]}
          f (defrefined-with 'coll-quot triple)]
      (is (not (var? f)))
      (is (= :refine-lower/refused-condition (:reason (or (ex-data f) f))) (pr-str f)))))

;; --------------------------------------------------- mutation and cost

(deftest a-mutated-quantifier-body-is-killed
  (testing "a body mutated off its bound changes the evaluator's answer on a
            generated witness, so the mutation is killed"
    (let [original [:every [:x [:get [:var :state] :xs]] [:< [:var :x] [:get [:var :state] :n]]]
          mutant [:every [:x [:get [:var :state] :xs]] [:< [:var :x] 0]]]
      (is (not= original mutant))
      (is (some (fn [[v n]]
                  (not= (boolean (expr/evaluate original {:state {:xs v :n n}}))
                        (boolean (expr/evaluate mutant {:state {:xs v :n n}}))))
                (for [v (sample vector-of-ints) n (sample small-int)] [v n]))
          "a witness distinguishes the mutant"))))

(deftest state-domain-growth-is-measured-and-stated
  (testing "a bounded vector field enumerates every vector up to its `:max`"
    (let [type {:kind :list :element {:kind :int :min 0 :max 1} :max 2}]
      (is (= 7 (count (:values (neutral-values/values-of type))))))
    (let [n 10]
      (is (= 1 (count (:values (neutral-values/values-of
                                {:kind :list :element {:kind :bool} :max 0})))))
      ;; growth formula sum_{k=0..m} |elem|^k, measured at m = 1..4
      (doseq [m (range 1 5)]
        (let [elem-count 2
              measured (count (:values (neutral-values/values-of
                                        {:kind :list :element {:kind :bool} :max m})))
              expected (reduce + (map #(reduce * 1 (repeat % elem-count)) (range 0 (inc m))))]
          (is (= expected measured) (str "m=" m " measured " measured)))))
    (testing "the measured state domain of a vector field is quoted: a vector
              of 2 booleans up to length 3 is 15 states, up to length 4 is 31"
      (is (= 15 (count (:values (neutral-values/values-of
                                 {:kind :list :element {:kind :bool} :max 3})))))
      (is (= 31 (count (:values (neutral-values/values-of
                                 {:kind :list :element {:kind :bool} :max 4}))))))
    (testing "the Malli path refuses a vector without a `:max`, never approximating"
      (is (= :unsupported (:status (finite/values [:vector :int]))))
      (is (= :unsupported-schema (:reason (finite/values [:vector :int]))))
      (is (= :enumeration-limit
             (:reason (finite/values [:vector {:max 40} :boolean])))))
    (testing "the neutral path refuses an unbounded list and one past the limit"
      (is (= :unsupported-schema
             (:reason (neutral-values/values-of
                       {:kind :list :element {:kind :int :min 0 :max 1}}))))
      (is (= :enumeration-limit
             (:reason (neutral-values/values-of
                       {:kind :list :element {:kind :int :min 0 :max 9} :max 5})))))))

(deftest check-machine-types-the-collection-operators
  (testing "`:count` is an integer whatever it reads; `:nth` needs an integer index"
    (let [ctx {:types {} :env {}}
          kind (fn [e] (:kind (first (check-machine/infer ctx e))))]
      (is (= :int (kind [:count [:var :xs]])))
      (is (= :any (kind [:nth [:var :xs] 0])))
      (is (seq (second (check-machine/infer
                        ctx [:nth [:var :xs] [:literal :a]])))
          "a symbolic index is a type mismatch")
      (is (= :boolean (kind [:every [:x [:var :xs]] [:= [:var :x] 1]])))
      (is (= :boolean (kind [:some [:k 0 [:var :n]] [:< [:var :k] 1]])))
      (is (= :boolean (kind [:every [:k :a 3] true]))
          "the result type is boolean; the bounds are diagnosed"))))

(def prefix-domain [:vector {:max 2} [:int {:min 0 :max 2}]])

(def prefix-sum
  "A bounded fold, not a new sum primitive. At cursor i, sum equals the
   first i entries and each visited entry is nonnegative. The two guarded
   summands cover exactly the declared maximum, even on the empty vector."
  (let [xs [:var :xs] i [:var :i] total [:var :sum] n [:count xs]
        prefix [:= total [:+ [:if [:> i 0] [:nth xs 0] 0]
                             [:if [:> i 1] [:nth xs 1] 0]]]
        inv [:and [:<= 0 i] [:<= i n] prefix
             [:every [:k 0 i] [:>= [:nth xs [:var :k]] 0]]]]
    {:pre [:and [:<= n 2] [:every [:x xs] [:>= [:var :x] 0]]]
     :frame #{:sum :i} :post [:and [:= i n] prefix] :result total
     :stmt [:seq [:assign {:sum 0 :i 0}] inv
            [:loop {:guard [:< i n] :inv inv :variant [:- n i]
                    :body [:assign {:i [:+ i 1] :sum [:+ total [:nth xs i]]}]}]]}))

(defn- prefix-checks [values]
  (into {}
        (for [{:keys [id expression]} (refine/side-conditions prefix-sum)
              :let [states (reduce (fn [rows k]
                                     (for [row rows x (values k)] (assoc row k x)))
                                   [{}] (sort (expr/variables-in expression)))]]
          (do (assert (seq states))
              (assert (every? #(true? (expr/evaluate expression %)) states))
              [id {:seeds [0] :trials (count states)}]))))

(deftest bounded-prefix-sum-is-tested-not-proven
  (let [values {:xs (finite/values prefix-domain) :i (range 3) :sum (range 5)
                :refine/v0.s.3 (range 3)}
        tests (prefix-checks values)
        laws (into {} (map (fn [{:keys [id expression]}]
                             [id {:kind :refinement :params {} :assert expression}]))
                   (refine/side-conditions prefix-sum))
        spec {:domain/id :example/prefix :types {:example/vector {:schema prefix-domain}}
              :laws laws :machines {} :operations {}}
        artifact {:domain (domain/normalize spec) :laws laws :machines {}}
        bundle (evidence/bundle artifact {:module "prefix" :tests tests})
        opts {:values values :domain spec :bundle bundle :require-stamp :tested
              :vars {:xs :example/vector :i :int :sum :int}}
        {:keys [form stamps]} (refine-lower/expansion 'sum-prefix prefix-sum opts)
        f (binding [*ns* (the-ns 'hive-domain.expr-collection-test)] (eval form))]
    (is (m/validate refine/Triple prefix-sum))
    (is (empty? (evidence/audit bundle)))
    (is (= 6 (count stamps)))
    (is (= #{:tested} (set (map :status (vals stamps)))))
    (is (thrown? clojure.lang.ExceptionInfo
                 (refine-lower/expansion 'overclaim prefix-sum (assoc opts :require-stamp :proven))))
    (is (= 13 (count (:xs values))))
    (doseq [xs (:xs values)]
      (is (= (reduce + 0 xs) (f xs) (:sum (refine/run (:stmt prefix-sum) {:xs xs})))))))

(deftest ^:kernel ^:integration prefix-loop-agreement
  (let [inv (get-in prefix-sum [:stmt 3 1 :inv])
        mutant (assoc-in inv [4 2 0] :>)
        cases (vec (for [i [0 1 2] e [inv mutant]]
                     (refine/subst e {:xs [:literal [0 2]] :i i :sum (if (= i 2) 2 0)})))
        expected [true true true false true false]]
    (is (= :collection-not-in-the-kernel (:reason (ansatz/lower {:expression inv}))))
    (is (= expected (mapv #(expr/evaluate % {}) cases)))
    (with-tla
      (let [actual (tools/tlc-values (into {} (map-indexed (fn [i e] [i (tla/expression e {})]) cases)))]
        (is (= (mapv tla-boolean expected) (mapv actual (range (count cases)))))))
    (with-kernel [kernel]
      (doseq [[i e] (map-indexed vector cases)]
        (is (= (expected i) (kernel-proves? kernel "prefix" i e)) (pr-str e))))))

(deftest collection-bounds-and-binders
  (is (not (m/validate schema/Expression [:some [:var [:literal [true]]] true])))
  (is (= [[false] [true] [false false] [false true] [true false] [true true]]
         (finite/values [:vector {:min 1 :max 2} :boolean])))
  (is (= :enumeration-limit (:reason (finite/values [:vector {:max 1000000000} :boolean]))))
  (let [infer (fn [s] (check-machine/infer
                        {:types {} :closed? true :env {:state {:kind :record :fields {:v s}}}}
                        [:every [:x [:get [:var :state] :v]] [:var :x]]))]
    (is (= :unbounded-vector (-> (infer [:vector :boolean]) second first :found)))
    (is (empty? (second (infer [:vector {:max 2} :boolean]))))
    (is (= :int (-> (infer prefix-domain) second first :found))))
  (is (= :non-propositional-literal
         (:reason (ansatz/lower {:expression [:every [:x [:literal [1]]] [:var :x]]}))))
  (is (= :unsupported-literal (:reason (tla/expression [:literal [nil]] {}))))
  (is (= [[:xs]] (expr/read-paths [:every [:k [:var :xs]] [:= [:var :k] [:count [:var :xs]]]]))))

(deftest an-element-type-given-by-name-is-followed
  (let [errors (fn [literal]
                 (second (check-machine/infer
                          (assoc (check-machine/environment
                                  {:el/small {:schema [:int {:min 0 :max 1}]}
                                   :el/state {:schema [:map {:closed true}
                                                       [:xs [:vector {:max 1} :el/small]]]}}
                                  {:state :el/state})
                                 :closed? true)
                          [:every [:e [:get [:var :state] :xs]] [:not= [:var :e] literal]])))]
    (is (= [] (errors 7)))
    (is (= [{:reason :type-mismatch :expected :int :found :enum}]
           (mapv #(dissoc % :expression) (errors :a))))))

(def walk-declaration
  (let [v [:get [:var :state] :v] i [:get [:var :state] :i]]
    {:machine :loop/walk
     :domain {:domain/id :loop/v1
              :types {:loop/state [:map {:closed true} [:v [:vector {:max 2} :boolean]]
                                   [:i [:int {:min 0 :max 2}]]]
                      :loop/tick :boolean}
              :laws {:loop/sound {:kind :invariant :params {:state :loop/state}
                                  :assert [:<= i [:count v]]}}
              :machines {:loop/walk
                         {:state :loop/state :initial {:v [true true] :i 0}
                          :invariants [:loop/sound]
                          :transitions {:loop/advance
                                        {:id :loop/advance :state :loop/state :input :loop/tick
                                         :input-domain [true]
                                         :guard [:every [:x v] [:var :x]]
                                         :updates {:i [:if [:< i [:count v]] [:+ i 1] 0]}}}}}}}))

(deftest vector-state-machine
  (let [rendered (emit-tla/render (domain/compile-domain (:domain walk-declaration)) :loop/walk)
        {:keys [form]} (machine/expansion 'VectorWalk walk-declaration nil)]
    (is (= :rendered (:status rendered)))
    (is (str/includes? (:tla rendered) "EXTENDS Integers, Sequences"))
    (is (str/includes? (:tla rendered) "\\in DOMAIN (v)"))
    (binding [*ns* (the-ns 'hive-domain.expr-collection-test)]
      (eval form)
      (is (= {:v [true true] :i 1} (eval '(advance (->VectorWalk {:v [true true] :i 0}) true)))))))

(deftest nested-unroll-has-one-budget
  (is (= :unroll-limit
         (:reason (expr/ansatz-refusal [:some [:i 0 10] [:every [:k 0 10] true]]))))
  (is (= :index-out-of-range
         (:reason (expr/ansatz-refusal
                   [:every [:i 0 2] [:= [:nth [:literal [1]] [:var :i]] 1]])))))

(deftest ^:integration tlc-rejects-out-of-bounds
  (with-tla
    (let [e [:nth [:literal [9]] 1]
          result (tools/tlc-values {0 (tla/expression e {})})]
      (is (= :index-out-of-range (:hive-domain/fault (expr/evaluate e {}))))
      (is (str/includes? (get-in result [0 :rejected] "") "out of bounds")))))
