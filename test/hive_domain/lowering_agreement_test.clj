(ns hive-domain.lowering-agreement-test
  "The trust base of every proof stamp: for generated expressions over the
   supported fragment of `hive-domain.expr`, the pure evaluator, the TLA+
   lowering (checked by TLC on a one-state model) and the Ansatz lowering
   (checked by the real kernel: a true closed proposition is proven, a false
   one refused) give the same answer.

   TLC needs alias :test-tla. The kernel needs hive-ansatz and Ansatz 0.2.715,
   added to the REPL with clojure.repl.deps/add-libs (see
   `proof-ansatz-live-test`). Without either, its tests print SKIP.

   Every sample is drawn from a fixed seed (`gen/sample`), so a failure names a
   replayable case. Generators are never narrowed to dodge a disagreement."
  (:require [clojure.set :as set]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.emit.recife :as recife]
            [hive-domain.expr :as expr]
            [hive-domain.lower.ansatz :as ansatz]
            [hive-domain.lower.cases :as cases]
            [hive-domain.lower.tla :as tla]
            [hive-domain.lowering-agreement.gen :as gen]
            [hive-domain.lowering-agreement.tools :as tools]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def operator-support
  "Which backends support each `expr/operators` member, as data. `:tla` and
   `:ansatz` say how: `true` wholly, `:binary` with exactly two arguments,
   `:term` / `:prop` where an Ansatz lowering may place it, `:none` refused.
   `operator-support-is-measured` re-derives the rows by lowering probes, so
   the table cannot drift from the code."
  {:literal {:evaluator true :tla true :ansatz :term
             :notes "Ansatz: a term is an integer, any other literal is refused as a term (:non-integer-literal); a keyword or boolean literal is accepted only as an operand of := :not= :in (decided statically against another literal, or coded against an encoded path), and a boolean literal as a proposition"}
   :var     {:evaluator true :tla :via-get :ansatz :via-get
             :notes "TLA+ lowers only [:get [:var :state|:input] field]; Ansatz makes each read path an Int binder, ranging over 0..n-1 when the path is encoded"}
   :get     {:evaluator true :tla true :ansatz :term
             :notes "TLA+: target is [:var :state], or [:var :input] with that field given; Ansatz: static key"}
   :+       {:evaluator true :tla true :ansatz :term}
   :-       {:evaluator true :tla true :ansatz :term
             :notes "one argument negates it, two or more fold from the left"}
   :*       {:evaluator true :tla true :ansatz :term
             :notes "Ansatz refuses a product of two terms that each read a path (nonlinear)"}
   :quot    {:evaluator true :tla :binary :ansatz :refused
             :notes "truncates toward zero as clojure.core/quot at every sign: TLA+ divides the absolute values with `\\div` and sets the sign; a zero divisor raises here and is an evaluation error of TLC; TLA+ exactly two arguments; Ansatz refuses every application by name, :division-not-in-the-kernel"}
   :mod     {:evaluator true :tla :binary :ansatz :refused
             :notes "the floor modulus; `%` agrees at both signs of the dividend, and TLC has no value for a divisor that is not positive; refused by the Ansatz lowering as :quot"}
   :min     {:evaluator true :tla :binary :ansatz :case-split
             :notes "evaluator any number of arguments; TLA+ exactly two; Ansatz: [:if [:<= a b] a b], folded from the left, then split into cases (hive-domain.lower.cases)"}
   :max     {:evaluator true :tla :binary :ansatz :case-split
             :notes "as :min with [:>= a b]"}
   :=       {:evaluator true :tla :binary :ansatz :chain
             :notes "evaluator chains over many arguments; Ansatz: a chain is the conjunction of adjacent pairs; each pair is two integer terms, or two literals decided statically, or one encoded path against a member literal or a path of the same members (see encoded-support); a keyword literal against an unencoded path is refused"}
   :not=    {:evaluator true :tla :binary :ansatz :chain
             :notes "Ansatz: two arguments as := negated; three or more as [:not [:= ...]], clojure.core/not= (not all equal)"}
   :<       {:evaluator true :tla :binary :ansatz :chain :notes "a chain is the conjunction of adjacent pairs"}
   :<=      {:evaluator true :tla :binary :ansatz :chain :notes "a chain is the conjunction of adjacent pairs"}
   :>       {:evaluator true :tla :binary :ansatz :chain :notes "a chain is the conjunction of adjacent pairs"}
   :>=      {:evaluator true :tla :binary :ansatz :chain :notes "a chain is the conjunction of adjacent pairs"}
   :and     {:evaluator true :tla true :ansatz :prop
             :notes "any argument count; none is true and one is itself, as the evaluator reads it, so the Ansatz lowering states its closed truth and TLA+ writes TRUE"}
   :or      {:evaluator true :tla true :ansatz :prop
             :notes "as :and with false and FALSE"}
   :not     {:evaluator true :tla true :ansatz :prop}
   :implies {:evaluator true :tla true :ansatz :prop}
   :if      {:evaluator true :tla true :ansatz :case-split
             :notes "Ansatz: an atom P holding [:if c a b] is [:and [:implies c P[a]] [:implies [:not c] P[b]]]; an :if in the place of a proposition splits the same way"}
   :in      {:evaluator true :tla true :ansatz :prop
             :notes "Ansatz: an encoded path against a literal SET of its members, or an integer term against a literal set of integers (a disjunction of equalities), or two literals decided statically; a non-set collection is :membership-outside-a-literal-set"}
   :count   {:evaluator true :tla true :ansatz :unroll
             :notes "evaluator: length of a sequential value, fault :not-a-collection otherwise; TLA+: Len(c) when c is known to be a sequence, else :unsupported-count-source; Ansatz: unrolled to a numeral when c is a [:literal v] sequential, else refused by name :collection-not-in-the-kernel"}
   :nth     {:evaluator true :tla :binary :ansatz :unroll
             :notes "evaluator: 0-based element, fault :index-out-of-range / :non-integer-index / :not-a-collection; TLA+: (c)[(i) + 1], an out-of-range index a TLC evaluation error; Ansatz: unrolled when collection and index are literal (an out-of-range literal is :index-out-of-range), else :collection-not-in-the-kernel / :index-not-static"}
   :every   {:evaluator true :tla :binary :ansatz :unroll
             :notes "bounded quantifier over a collection [x c] or a range [k lo hi]; evaluator: Kleene over instances, empty is true; TLA+: \\A over DOMAIN or lo..hi-1 with a generated index expr_q<n>, a binder named :state/:input refused :binder-shadows-a-root; Ansatz: the :and of its instances when static, else :collection-not-in-the-kernel / :range-not-static / :unroll-limit / :malformed-binder"}
   :some    {:evaluator true :tla :binary :ansatz :unroll
             :notes "as :every with \\E and the :or of the instances; the empty collection or range is false"}})

(def encoding-table
  "The encoding the encoded-support probes lower under: path -> members, as
   `hive-domain.lower.bounds/encodings` reads them from a schema."
  {[:state :p] [:a :b :c]
   [:state :q] [:a :b :c]
   [:state :r] [:x :y]
   [:state :ok] [false true]})

(def encoded-support
  "When the Ansatz lowering accepts an operator on a path with an encoding
   table, and when it still refuses, as probe expression -> `:lowered` or the
   refusal reason. `p` and `q` share members, `r` has others, `ok` is boolean.
   `operator-support-is-measured` lowers every probe under `encoding-table`;
   the same probes without a table are in `without-encoding-support`."
  (let [p [:get [:var :state] :p]
        q [:get [:var :state] :q]
        r [:get [:var :state] :r]
        ok [:get [:var :state] :ok]
        n [:get [:var :state] :n]]
    {;; accepted
     [:= p :b] :lowered
     [:= :b p] :lowered
     [:= p [:literal :b]] :lowered
     [:not= p :b] :lowered
     [:= p q] :lowered
     [:not= p q] :lowered
     [:in p [:literal #{:a :c}]] :lowered
     [:in p [:literal #{}]] :lowered
     [:= ok true] :lowered
     [:not= ok false] :lowered
     [:= ok ok] :lowered
     [:in ok [:literal #{true}]] :lowered
     ok :lowered
     [:not ok] :lowered
     [:and ok [:= p :a]] :lowered
     [:or ok [:not ok]] :lowered
     [:implies ok [:= p :c]] :lowered
     ;; refused: ordering and arithmetic on an encoded path
     [:< p 1] :encoded-path-outside-equality
     [:>= ok 0] :encoded-path-outside-equality
     [:= [:+ p 1] 1] :encoded-path-outside-equality
     [:= [:* 2 p] 0] :encoded-path-outside-equality
     ;; refused: a literal that is not a member, an integer included
     [:= p :z] :literal-outside-encoding
     [:not= p :z] :literal-outside-encoding
     [:in p [:literal #{:a :z}]] :literal-outside-encoding
     [:= p 1] :literal-outside-encoding
     [:= ok 1] :literal-outside-encoding
     [:in ok [:literal #{:a}]] :literal-outside-encoding
     ;; refused: two different encodings, a term, a non-set, a chain
     [:= p r] :mixed-encodings
     [:not= p r] :mixed-encodings
     [:= ok p] :mixed-encodings
     [:= p n] :encoded-path-compared-with-a-term
     [:in p [:literal [:a]]] :membership-outside-a-literal-set
     [:in p :a] :membership-outside-a-literal-set
     ;; accepted: a chain is the conjunction of its adjacent pairs
     [:= p :a :b] :lowered
     [:not= p :a :b] :lowered
     [:= p q :a] :lowered
     ;; accepted: a conditional is split into cases on its condition
     [:= [:if ok 1 2] 1] :lowered
     [:= p [:if ok :a :b]] :lowered
     ;; refused: a non-boolean encoded path as a proposition
     [:and p true] :encoded-path-as-proposition
     [:not p] :encoded-path-as-proposition
     ;; refused: a case of a split that is itself refused
     [:< [:min p 1] 2] :encoded-path-outside-equality
     [:= p [:if ok :a :z]] :literal-outside-encoding}))

(def without-encoding-support
  "The same shapes with no encoding table: every path is an integer binder,
   so a symbolic literal, a set membership or a boolean path is refused."
  (let [p [:get [:var :state] :p]
        q [:get [:var :state] :q]
        ok [:get [:var :state] :ok]]
    {[:= p :b] :non-integer-literal
     [:not= p :b] :non-integer-literal
     [:= ok true] :non-integer-literal
     [:in p [:literal #{:a}]] :non-integer-literal
     [:in ok [:literal #{true}]] :non-integer-literal
     ok :path-as-proposition
     [:= p q] :lowered
     [:< p q] :lowered
     ;; two literals are decided statically, whatever their type
     [:= true false] :lowered
     [:not= :a :b] :lowered
     [:in :a [:literal #{:a}]] :lowered
     [:in 1 [:literal #{1 2}]] :lowered
     [:= [:literal :a] 1] :lowered
     ;; a term with a symbolic literal is still refused
     [:< [:literal :a] 1] :non-integer-literal
     ;; an integer path against a set of integers is a disjunction
     [:in [:get [:var :state] :x] [:literal #{1 2}]] :lowered}))

(def all-backends-fragment
  "Operators all three backends support: the closed generator draws from them."
  #{:literal :+ :- :* := :not= :< :<= :> :>= :and :or :not :implies})

(def encoded-support-summary
  "Per operator, what the Ansatz lowering accepts of a path with an encoding
   table and the refusal reasons it still gives. The prose is checked through
   the reasons: `encoded-support-names-every-probed-refusal`."
  {:= {:accepts "each adjacent pair of a chain: one encoded path against a member literal, or against a path of the same members"
       :refuses #{:literal-outside-encoding :mixed-encodings
                  :encoded-path-compared-with-a-term}}
   :not= {:accepts "as :=; a chain as the negation of the := chain"
          :refuses #{:literal-outside-encoding :mixed-encodings}}
   :in {:accepts "an encoded path against a literal set of its members"
        :refuses #{:literal-outside-encoding :membership-outside-a-literal-set}}
   :boolean-path {:accepts "a path whose members are [false true], as a proposition or an operand of :and :or :not :implies"
                  :refuses #{:encoded-path-as-proposition}}
   :ordering-and-arithmetic {:accepts "nothing"
                             :refuses #{:encoded-path-outside-equality}}
   :min-max-if {:accepts "a case split on the condition; each case is lowered as above and refused as above"
                :refuses #{:encoded-path-outside-equality :literal-outside-encoding}}})

(deftest encoded-support-names-every-probed-refusal
  (is (= (into #{} (mapcat :refuses) (vals encoded-support-summary))
         (set (remove #{:lowered} (vals encoded-support))))))

(defn- arg-for
  "The `i`-th argument of a probe application of `op`: well-formed wherever the
   expression language admits an argument there."
  [op i]
  (cond
    (and (= :get op) (zero? i)) [:var :state]
    (= :get op) :k
    (and (= :if op) (zero? i)) true
    (and (= :in op) (= 1 i)) [:literal #{1}]
    (#{:and :or :not :implies} op) true
    :else 1))

(deftest operator-support-covers-the-whole-vocabulary
  (is (= expr/operators (set (keys operator-support))))
  (is (= #{:quot :mod}
         (set (for [[op row] operator-support
                    :when (= :refused (:ansatz row))]
                op)))
      "only integer division is refused by the Ansatz lowering outright, by name")
  (is (set/subset? all-backends-fragment expr/operators))
  (testing "every row says something a probe can confirm"
    ;; `:tla` is `true` or `:binary`, never `:none`; the measured rows below
    ;; lower every one of them, `:quot` and `:mod` included, and refuse each at
    ;; a third argument.
    (doseq [[op {:keys [tla ansatz]}] operator-support]
      (is (not= :none ansatz) (str op " is not marked unlowerable by accident"))
      (is (not= :refused tla) (str op " is not marked unrenderable by TLA+")))
    ;; `:tla true` says wholly: the text must lower at exactly the arities the
    ;; expression language admits, so a row that only lowers at two arguments
    ;; cannot pass as `true`. `:literal` is exempt: its lowering reads only the
    ;; first argument and ignores the rest.
    (doseq [op (remove #{:literal}
                       (for [[op row] operator-support :when (true? (:tla row))] op))
            arity [0 1 2 3 4]
            :let [expression (into [op] (map #(arg-for op %) (range arity)))]]
      (is (= (expr/expression? expression)
             (not= :wrong-arity (:reason (tla/expression expression {}))))
          (str (pr-str expression) " lowers exactly when the language admits the arity")))
    ;; an `:ansatz :refused` row names its reason, and the lowering gives it.
    ;; (`ansatz-status` is defined below; call the lowering directly here.)
    (doseq [[op {:keys [ansatz]}] operator-support
            :when (= :refused ansatz)]
      (is (= {:status :unsupported :reason :division-not-in-the-kernel
              :operator op :law :probe/law}
             (ansatz/lower {:law :probe/law
                            :expression [op [:get [:var :state] :x] 2]}))
          (str op " is refused for the reason its row names")))))

(defn- tla-status [expression input]
  (let [lowered (tla/expression expression input)]
    (if (map? lowered) (:reason lowered) :lowered)))

(defn- ansatz-status
  ([expression] (ansatz-status expression nil))
  ([expression encodings]
   (let [lowered (ansatz/lower {:law :probe/law :expression expression
                                :encodings encodings})]
     (if (= :lowered (:status lowered)) :lowered (:reason lowered)))))

(deftest operator-support-is-measured
  (testing "TLA+ rows"
    (doseq [expression [[:+ 1 2] [:- 3 1] [:* 2 3] [:and true false] [:or true false]
                        [:not true] [:implies true false] [:if true 1 2]
                        [:in 1 [:literal #{1 2}]]]]
      (is (= :lowered (tla-status expression {})) (pr-str expression)))
    (doseq [op [:min :max := :not= :< :<= :> :>= :quot :mod]]
      (is (= :lowered (tla-status [op 1 2] {})) (str op))
      (is (= :wrong-arity (tla-status [op 1 2 3] {})) (str op " with three arguments")))
    (is (= :lowered (tla-status [:get [:var :state] :x] {})))
    (is (= :lowered (tla-status [:get [:var :input] :k] {:k 1})))
    (is (= :unlowered-variable (tla-status [:var :x] {}))))
  (testing "Ansatz rows"
    (doseq [expression [[:< 1 2] [:<= 1 2] [:> 1 2] [:>= 1 2] [:= 1 2] [:not= 1 2]
                        [:and [:< 1 2] [:< 2 3]] [:or [:< 1 2] [:< 2 3]]
                        [:not [:< 1 2]] [:implies [:< 1 2] [:< 2 3]]
                        [:< [:+ 1 2] [:- 5 1]] [:< [:* 2 3] 7]
                        [:< [:get [:var :state] :x] 3]
                        [:< [:* 2 [:get [:var :state] :x]] 3]]]
      (is (= :lowered (ansatz-status expression)) (pr-str expression)))
    (doseq [[expression reason]
            [[[:< [:min 1 2] 3] :lowered]
             [[:< [:max 1 2 [:get [:var :state] :x]] 3] :lowered]
             [[:< [:if true 1 2] 3] :lowered]
             [[:if [:< [:get [:var :state] :x] 0] true [:> [:get [:var :state] :x] 1]] :lowered]
             [[:< 1 2 3] :lowered]
             [[:= 1 2 3] :lowered]
             [[:not= 1 2 3] :lowered]
             [[:< [:literal :a] 1] :non-integer-literal]
             [[:< [:literal true] 1] :non-integer-literal]
             ;; integer division: lowered never, refused by name at every arity
             [[:quot 1 2] :division-not-in-the-kernel]
             [[:mod 1 2] :division-not-in-the-kernel]
             [[:quot [:get [:var :state] :x] 2] :division-not-in-the-kernel]
             [[:mod [:get [:var :state] :x] 2] :division-not-in-the-kernel]
             [[:< [:if true :a 1] 1] :non-integer-literal]
             [[:and [:min 1 2] true] :unsupported-operator]
             [[:< [:* [:get [:var :state] :x] [:get [:var :state] :y]] 3] :nonlinear-product]]]
      (is (= reason (ansatz-status expression)) (pr-str expression))))
  (testing "Ansatz rows on a path with an encoding table"
    (doseq [[expression expected] encoded-support]
      (is (= expected (ansatz-status expression encoding-table)) (pr-str expression))))
  (testing "the same shapes without an encoding table"
    (doseq [[expression expected] without-encoding-support]
      (is (= expected (ansatz-status expression)) (pr-str expression)))))

(deftest chained-comparisons-mean-what-the-evaluator-means
  (testing "the evaluator chains `<` over three arguments; the Ansatz lowering
            states the conjunction of adjacent pairs, `not=` as not all equal;
            the TLA+ text refuses the chain, and is handed `cases/unchained`"
    (is (true? (expr/evaluate [:< 1 2 3] {})))
    (is (false? (expr/evaluate [:< 1 3 2] {})))
    (is (true? (expr/evaluate [:not= 1 1 2] {})))
    (is (= :wrong-arity (tla-status [:< 1 2 3] {})))
    (is (= [:and [:< 1 2] [:< 2 3]] (cases/unchained [:< 1 2 3])))
    (is (= [:not [:= 1 1 2]] (cases/chain [:not= 1 1 2])))
    (is (= :lowered (ansatz-status [:< 1 2 3])))))

(def typing-refusals
  "The refusals that depend on the schema of a path, which
   `expr/ansatz-compatible?` (it sees no schema) cannot anticipate: a
   symbolic value against an integer path, a non-boolean path as a
   proposition, ordering or arithmetic on an encoded path, a member outside
   an encoding, two encodings compared."
  #{:non-integer-literal :path-as-proposition :encoded-path-as-proposition
    :encoded-path-outside-equality :encoded-path-compared-with-a-term
    :literal-outside-encoding :mixed-encodings})

(deftest the-recife-lowering-means-what-the-evaluator-means-on-the-widened-operators
  (testing "closed :if, :min, :max and chains retain their meaning"
    (doseq [e (gen/sample (gen/case-bool gen/literal-int 2) 100 900)]
      (is (= (expr/evaluate e {}) (eval (recife/expression-form e {}))) (pr-str e))))
  (testing "a declared field bound to nil is not coerced to false"
    (doseq [e (into [[:implies [:get [:var :state] :b] false]
                     [:implies true [:get [:var :state] :b]]]
                    (gen/sample (gen/nil-bool 2) 200 1300))]
      (is (= (expr/evaluate e {:state {:b nil}})
             (eval (list 'let ['db {:b nil}] (recife/expression-form e {:state 'db}))))
          (pr-str e)))))

(defn- compatibility-disagreements
  "Expressions on which `expr/ansatz-compatible?` and the Ansatz lowering
   under `encodings` disagree: incompatible but lowered, refused for another
   reason than `expr/ansatz-refusal` names, or compatible but refused for a
   reason that is not a typing refusal."
  ([expressions] (compatibility-disagreements expressions nil))
  ([expressions encodings]
   (vec (keep (fn [e]
                (let [status (ansatz-status e encodings)
                      refusal (expr/ansatz-refusal e)]
                  (when-not (if refusal
                              (= (:reason refusal) status)
                              (or (= :lowered status) (typing-refusals status)))
                    {:expr e :lowering status :compatibility refusal})))
              expressions))))

(deftest ansatz-compatible?-agrees-with-the-lowering
  (testing "on every fragment the generators draw, including :in, :if, :min,
            :max and chains: compatible exactly when lowered, and a refusal
            names the same reason"
    (doseq [[label generator seed] [["closed" (gen/closed-bool 2) 100]
                                    ["wide" (gen/wide-bool 2) 200]
                                    ["open" (gen/open-bool 2) 300]
                                    ["linear" (gen/linear-bool 2) 400]
                                    ["case-closed" (gen/case-bool gen/literal-int 2) 500]
                                    ["case-open" (gen/case-bool gen/open-int-leaf 2) 600]]]
      (let [sample (gen/sample generator 200 seed)]
        (is (= [] (compatibility-disagreements sample)) label)
        (is (< 60 (count (filter #(= :lowered (ansatz-status %)) sample)))
            (str label ": the agreement is not vacuous, many samples lower")))))
  (testing "the enum fragment, under its encoding table"
    (is (= [] (compatibility-disagreements (gen/sample (gen/enum-bool 2) 200 700)
                                           gen/enum-encodings)))
    (is (= [] (compatibility-disagreements (keys encoded-support) encoding-table))))
  (testing "fixed shapes, :in among them"
    (is (= [] (compatibility-disagreements
               (concat (keys without-encoding-support)
                       [[:in [:var :x] [:var :s]] [:in [:var :x] [:literal [1]]]
                        [:in [:+ [:var :x] 1] #{1 :a}] [:in [:if true 1 2] #{1}]
                        [:= [:get [:var :xs] [:var :i]] 1] [:< 1 2 3 4]
                        [:= [:if [:var :b] :a :b] 1] [:min 1 2] [:+ 1]
                        [:implies true] [:if true false]]))))))

(def every-lowering
  "Lowering label -> `(fn [expression] status)`, status being `:lowered` or
   the refusal reason. `operator-support` says which operators each lowering
   is expected to take; this re-derives the answer from the code."
  {:tla #(let [lowered (tla/expression % {})]
           (if (map? lowered) (:reason lowered) :lowered))
   :ansatz ansatz-status})

(defn- probe-of
  "A probe application of `op`: the narrowest shape the vocabulary accepts,
   which is one argument for a unary operator and two for the rest. A
   collection probe ranges over a literal collection so that the evaluator,
   TLA+ and the Ansatz unrolling each have a shape to answer."
  [op]
  (let [term [:get [:var :state] :x]]
    (case op
      :literal [:literal 1]
      :var [:var :x]
      :get [:get [:var :state] :k]
      :not [:not [:< term 1]]
      :and [:and [:< term 1]]
      :or [:or [:< term 1]]
      :in [:in term [:literal #{1}]]
      :if [:if [:< term 1] 1 2]
      :count [:count [:literal [1 2]]]
      :nth [:nth [:literal [1 2]] 0]
      :every [:every [:x [:literal [1 2]]] [:< [:var :x] 3]]
      :some [:some [:x [:literal [1 2]]] [:= [:var :x] 2]]
      [op term 1])))

(deftest every-evaluable-operator-is-answered-by-every-lowering
  (testing "the evaluator's table and the TLA+ lowering table are exactly the
            closed vocabulary, so no operator is left to a missing key"
    (is (= expr/operators (set (keys @#'expr/evaluators))))
    (is (= expr/operators (set (keys @#'tla/lowerings))))
    (is (= expr/operators expr/ansatz-operators)))
  (testing "each lowering gives every operator an answer: lowered, or a named
            refusal. A nil would be the missing-key crash this pins out"
    (doseq [[label status-of] every-lowering
            op expr/operators]
      (let [status (status-of (probe-of op))]
        (is (keyword? status)
            (str label " answers " op " with " (pr-str status))))))
  (testing "an operator outside the vocabulary is refused by name by the
            evaluator and by both lowerings"
    (is (= :unsupported-operator ((:tla every-lowering) [:bogus 1 2])))
    (is (= :unsupported-operator ((:ansatz every-lowering) [:bogus 1 2])))
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Invalid domain expression"
                          (expr/evaluate [:bogus 1 2] {}))))
  (testing "the operators the Ansatz lowering refuses outright are refused by
            name, never by an absent entry"
    (doseq [[op {:keys [ansatz]}] operator-support
            :when (= :refused ansatz)]
      (is (= :division-not-in-the-kernel ((:ansatz every-lowering) (probe-of op)))
          (str op " is refused by name")))))

(def colliding-fields
  "Field names that flatten to the one kernel identifier `a_b`."
  [:a-b :a_b :a.b :a/b :a+b])

(defn- colliding-law
  "A comparison reading two distinct fields of `colliding-fields`."
  [seed]
  (let [rng (java.util.Random. seed)
        i (.nextInt rng (count colliding-fields))
        j (mod (+ i 1 (.nextInt rng (dec (count colliding-fields))))
               (count colliding-fields))
        [f g] [(colliding-fields i) (colliding-fields j)]
        op (nth [:= :< :<= :not=] (.nextInt rng 4))]
    [op [:get [:var :state] f] [:+ [:get [:var :state] g] (.nextInt rng 5)]]))

(deftest colliding-binders-are-refused-by-ansatz-compatible?
  (testing "two paths that flatten to one binder are refused before lowering,
            for the reason the lowering gives"
    (let [laws (map colliding-law (range 40))]
      (is (= [] (compatibility-disagreements laws)))
      (doseq [law laws]
        (is (= :colliding-binders (:reason (expr/ansatz-refusal law))) (pr-str law))
        (is (not (expr/ansatz-compatible? law)))))
    (is (= {:reason :colliding-binders :symbol 'a_x_y :paths [[:a :x.y] [:a :x_y]]}
           (expr/ansatz-refusal [:= [:get [:var :a] :x.y] [:get [:var :a] :x_y]])))))

(deftest tla-text-is-unambiguous-without-tools
  ;; Disagreements the TLC agreement run found in the lowering, pinned without TLC.
  (testing "a negative literal beside `*` is parenthesized: TLA+ rejects `a * -b`"
    (is (= "(2 * (-3))" (tla/expression [:* 2 -3] {})))
    (is (= "((-2) * 3)" (tla/expression [:* -2 3] {}))))
  (testing "IF, \\in and => are parenthesized as operands, and min/max with them"
    (is (= "(IF TRUE THEN 3 ELSE 5) \\in {3}"
           (tla/expression [:in [:if true 3 5] [:literal #{3}]] {})))
    (is (= "((IF 5 < 2 THEN 5 ELSE 2) > 1)"
           (tla/expression [:> [:min 5 2] 1] {})))
    (is (= "((1 \\in {1}) \\/ TRUE)"
           (tla/expression [:or [:in 1 [:literal #{1}]] true] {})))
    (is (= "(((TRUE) => (FALSE)) /\\ TRUE)"
           (tla/expression [:and [:implies true false] true] {})))))
