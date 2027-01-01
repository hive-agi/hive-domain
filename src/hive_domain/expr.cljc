(ns hive-domain.expr
  "Small, closed, portable expression language for domain laws.

   Expressions are data, so the same law can be interpreted by CLJ/CLJS,
   sampled by hive-test, and lowered by proof/model backends. Arbitrary host
   functions are intentionally outside the language."
  (:refer-clojure :exclude [compile])
  (:require [clojure.string :as str]
            [hive-domain.expr.collection :as collection]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def operators
  "Closed operator vocabulary for expression AST v1.

   Comparisons of more than two arguments read as `clojure.core` reads
   them: `[:< a b c]` is a chain, `[:= a b c]` all equal, and `[:not= a b c]`
   NOT ALL EQUAL (`(not (= a b c))`), not pairwise distinct: `[:not= 1 1 2]`
   holds. `:-` with one argument negates it; `:and` and `:or` take any count,
   the empty conjunction being true and the empty disjunction false.

   `:quot` and `:mod` are integer division, as `clojure.core` reads them:
   `quot` truncates toward zero and raises at a zero divisor, `mod` takes the
   floor modulus. TLA+'s `\\div` rounds down instead, so an exported module
   writes `:quot` as a `LET` that truncates toward zero for every sign of the
   dividend and the divisor. `:mod` agrees with the emitted `%` at both signs.

   The collection operators `:count`, `:nth`, `:every` and `:some` are the
   closed vocabulary of `hive-domain.expr.collection`."
  (into #{:literal :var :get
          :+ :- :* :quot :mod :min :max
          := :not= :< :<= :> :>=
          :and :or :not :implies :if :in}
        collection/collection-operators))

(def ansatz-operators
  "Expression operators the Ansatz lowering has a lowering for: every one.
   `:if`, `:min`, `:max` and chained comparisons lower through the case
   split of `hive-domain.lower.cases`. `ansatz-compatible?` means ready to
   lower, never already proven."
  operators)

(def ^:private arity
  "Operator -> the argument counts it takes; an operator absent here and not
   in `variadic` takes two or more."
  {:literal #{1} :var #{1} :get #{2} :not #{1} :if #{3} :implies #{2} :in #{2}
   :quot #{2} :mod #{2}
   :count #{1} :nth #{2} :every #{2} :some #{2}})

(def ^:private variadic
  "Operators taking any argument count at all, none included."
  #{:and :or})

(def ^:private at-least-one
  "Operators taking one argument or more: `:-` negates one term, or folds
   from the left over several."
  #{:-})

(defn- arity-ok?
  [op n]
  (cond
    (contains? variadic op) true
    (contains? at-least-one op) (<= 1 n)
    :else (if-let [allowed (arity op)] (contains? allowed n) (<= 2 n))))

(defn- node-refusal
  "Why the operator application `x` itself is not well-shaped, or nil."
  [[op & args]]
  (cond
    (not (contains? operators op)) {:reason :unsupported-operator :operator op}
    (not (arity-ok? op (count args)))
    {:reason :wrong-arity :operator op :arity (count args)}
    (and (= :var op) (not (keyword? (first args))))
    {:reason :malformed-variable :variable (first args)}
    (and (collection/quantifier? op)
         (collection/binder-refusal (first args) operators))
    {:reason :malformed-binder :operator op :binder (first args)}
    :else nil))

(defn- children
  "The subexpressions of the application `x`: none for a literal or a
   variable, and for a quantifier its collection or range bounds and its
   body, never the binder's name."
  [[op :as x]]
  (cond
    (#{:literal :var} op) []
    (contains? collection/collection-operators op) (collection/children x)
    :else (rest x)))

(defn- first-refusal
  "The first refusal `refusal-of` gives for an application in `x`, depth
   first, or nil. A non-vector is a literal and never refused."
  [refusal-of x]
  (when (vector? x)
    (or (refusal-of x) (some #(first-refusal refusal-of %) (children x)))))

(defn expression?
  "True when `x` is a well-shaped expression AST v1.

   Non-vector EDN values are literals. Vectors are reserved for operator
   applications, removing ambiguity for every downstream compiler."
  [x]
  (nil? (first-refusal node-refusal x)))

(defn operators-in
  "Set of operators appearing in `expression`. A quantifier's binder vector
   is read as a binder, never as an application."
  [expression]
  (collection/operators-in expression))

(defn variables-in
  "Set of environment names `expression` reads through `:var`.

   A `[:literal x]` is a value, so nothing inside it counts as a read. A
   quantifier's bound name is not a read in its body: only the free names
   of `expression` are returned."
  [expression]
  (collection/free-names expression))

(defn- literal-value?
  "True when `expression` is a value known statically — a bare literal, or an
   explicit `[:literal x]` — rather than something computed at runtime."
  [expression]
  (if (vector? expression)
    (= :literal (first expression))
    true))

(defn- literal-set?
  "True for a bare set literal, or an explicit `[:literal #{...}]`. The
   lowering takes only a set as membership: `evaluate` searches a vector for
   an element but asks a map for a KEY, and only a set means the same to
   both readings."
  [expression]
  (and (literal-value? expression)
       (set? (if (vector? expression) (second expression) expression))))

(defn- read-path?
  "True when `x` reads a named variable, or a static key below such a read:
   the reads the Ansatz lowering turns into binders."
  [x]
  (and (vector? x)
       (case (first x)
         :var (keyword? (second x))
         :get (and (read-path? (second x)) (literal-value? (nth x 2 nil)))
         false)))

(def case-limit
  "The most conditional terms (`:if`, and each fold of `:min` / `:max`) one
   atomic proposition may hold. The Ansatz lowering splits an atom with k of
   them into 2^k cases, so past this limit it refuses rather than grow the
   theorem without bound."
  6)

(def ^:private comparison-atoms #{:= :not= :< :<= :> :>=})

(defn conditional-terms
  "How many conditional terms `x` holds anywhere below it: one per `:if`,
   one per fold of a `:min` / `:max` of n arguments (n - 1). A quantifier's
   binder vector is a binder, not an expression, so only its collection (or
   range bounds) and body are counted."
  [x]
  (if (and (vector? x) (not (literal-value? x)))
    (+ (case (first x)
         :if 1
         (:min :max) (dec (count (rest x)))
         0)
       (reduce + 0 (map conditional-terms (children x))))
    0))

(defn condition-nesting
  "The most `:if`s one part of `x` stands in the condition of. The case
   split states the condition of an `:if` twice, once and negated, so a part
   nested in n conditions is stated 2^n times."
  [x]
  (if (and (vector? x) (not (literal-value? x)))
    (if (= :if (first x))
      (let [[_ c a b] x]
        (max (inc (condition-nesting c)) (condition-nesting a) (condition-nesting b)))
      (reduce max 0 (map condition-nesting (children x))))
    0))

(defn- atom-cases-refusal
  "A refusal when the atom `x` holds more than `case-limit` conditional
   terms, or nil. `:in` reads only its element as a term."
  [[op & args]]
  (when (or (comparison-atoms op) (= :in op))
    (let [n (reduce + 0 (map conditional-terms (if (= :in op) (take 1 args) args)))]
      (when (< case-limit n)
        {:reason :too-many-cases :conditional-terms n :limit case-limit}))))

(defn- membership-condition
  [[_ _ members]]
  (when-not (literal-set? members)
    {:reason :membership-outside-a-literal-set}))

(defn- read-condition
  [[_ target key]]
  (cond
    (not (literal-value? key)) {:reason :non-static-key :key key}
    (not (read-path? target)) {:reason :read-outside-a-path :target target}
    :else nil))

(defn- product-condition
  [[_ & factors]]
  (when (< 1 (count (filter (comp seq variables-in) factors)))
    {:reason :nonlinear-product :operator :*}))

(defn- division-condition
  "The kernel's linear integer fragment has no division operator, and lowering
   a quotient to something else would state a law nobody wrote. Every
   `:quot` and `:mod` is therefore refused by name."
  [[op]]
  {:reason :division-not-in-the-kernel :operator op})

(declare side-condition-refusal)

(defn- conditional-condition
  [x]
  (let [n (condition-nesting x)]
    (when (< case-limit n)
      {:reason :too-many-cases :nested-conditions n :limit case-limit})))

(def ^:private side-conditions
  "Operator side conditions checked on the expanded kernel fragment."
  {:in membership-condition
   :get read-condition
   :* product-condition
   :quot division-condition
   :mod division-condition
   :if conditional-condition})

(defn- operator-side-condition
  "The refusal the side condition of the application `x`'s operator gives,
   or nil. An operator with no entry in `side-conditions` answers nil."
  [[op :as x]]
  (when-let [condition (get side-conditions op)]
    (condition x)))

(defn- side-condition-refusal
  "Why this application cannot lower after expansion. `:in` needs known
   members and `:get` a named field; neither can be computed at runtime."
  [[op :as x]]
  (or (node-refusal x)
      (when-not (ansatz-operators op)
        {:reason :unsupported-operator :operator op})
      (operator-side-condition x)
      (atom-cases-refusal x)))

(def ^:private operator-sort
  "Operator -> the sort of value it produces. `:if` takes its place's sort."
  (merge (zipmap [:+ :- :* :quot :mod :min :max :count :nth] (repeat :term))
         (zipmap [:= :not= :< :<= :> :>= :and :or :not :implies :in
                  :every :some]
                 (repeat :prop))))

(defn- computed?
  "True for an integer computed by arithmetic, `:min`, `:max` or `:count`, or a
   conditional with such a branch: a value that is necessarily an integer.
   A conditional over literals and reads takes the type of its branches."
  [x]
  (and (vector? x)
       (case (first x)
         (:+ :- :* :quot :mod :min :max :count) true
         :if (boolean (some computed? (drop 2 x)))
         false)))

(def ^:private proposition-operators
  "Operators whose application denotes a proposition (a Boolean value): such
   an application may stand as an operand of `:=` / `not=` or as the element
   of `:in`, where the operands then have the `:prop` sort."
  #{:= :not= :< :<= :> :>= :and :or :not :implies :in})

(defn- proposition-application?
  [x]
  (and (vector? x) (contains? proposition-operators (first x))))

(defn- operand-sorts
  "Sorts of the operands of `=` / `not=`: an `:operand` is a term or a
   literal of any kind, compared symbolically against a literal or an
   encoded path. Next to a computed term, every operand is a `:term`; next to
   a proposition application, every operand is a `:prop` (Boolean equality)."
  [args]
  (cond
    (some computed? args) (repeat :term)
    (some proposition-application? args) (repeat :prop)
    :else (repeat :operand)))

(defn- argument-sorts
  "The sort each argument of `[op & args]` must have where `expected` is.
   The branches of an `:if` stand where the `:if` stands; the members of
   `:in` must be integers when the element is a computed term; a
   quantifier's binder vector is checked as a binder, not an expression."
  [[op & args] expected]
  (case op
    (:and :or :not :implies) (repeat :prop)
    (:= :not=) (operand-sorts args)
    :in [:operand (if (computed? (first args)) :integer-set :collection)]
    :if [:prop expected expected]
    :count [:collection]
    :nth [:collection :term]
    (:every :some) [:binder :prop]
    (repeat :term)))

(defn- place-of
  "The sort `x` has standing where `expected` is: an operand that is an
   application is a term."
  [expected]
  (if (= :operand expected) :term expected))

(defn- literal-refusal
  "Why the literal `value` cannot stand where `expected` is, or nil."
  [expected value]
  (case expected
    :term (when-not (integer? value) {:reason :non-integer-literal :value value})
    :prop (when-not (boolean? value)
            {:reason :non-propositional-literal :value value})
    :integer-set (when-let [others (seq (remove integer? value))]
                   {:reason :non-integer-literal :value (first others)})
    nil))

(declare sort-refusal)

(defn- application-sort-refusal
  [expected [op & args :as x]]
  (let [place (place-of expected)
        actual (get operator-sort op place)]
    (cond
      (= actual place)
      (some identity (map sort-refusal (argument-sorts x expected) args))

      ;; In an operand position (`:=`, `:not=`, the element of `:in`) a
      ;; proposition-sorted application is a Boolean value: its arguments are
      ;; checked as propositions.
      (and (= :operand expected) (= :prop actual))
      (some identity (map sort-refusal (argument-sorts x :prop) args))

      :else
      {:reason :unsupported-operator :operator op :position place})))

(defn- sort-refusal
  "The first part of `x` that cannot stand where it does — a proposition
   where a term is expected or the converse, a non-integer literal as a term,
   a non-boolean literal as a proposition — or nil. A read takes the sort of
   its place, which only its type decides."
  [expected x]
  (let [value (if (vector? x) (when (= :literal (first x)) (second x)) x)]
    (cond
      (#{:collection :binder} expected) nil
      (not (vector? x)) (literal-refusal expected value)
      (= :literal (first x)) (literal-refusal expected value)
      (#{:var :get} (first x)) nil
      :else (application-sort-refusal expected x))))

(defn- static-key
  "The value of the static key `x`, or `::none` when it is computed."
  [x]
  (if (vector? x) (if (= :literal (first x)) (second x) ::none) x))

(defn read-path
  "The read path `x` denotes, or nil: `[:get [:var :state] :k]` is the path
   `[:state :k]`."
  [x]
  (when (vector? x)
    (case (first x)
      :var (let [[_ name] x] (when (keyword? name) [name]))
      :get (let [[_ target key] x
                 parent (read-path target)
                 k (static-key key)]
             (when (and parent (not= ::none k)) (conj parent k)))
      nil)))

(defn read-paths
  "Distinct free read paths in traversal order. A binder scopes only its body."
  [x]
  (if-not (vector? x)
    []
    (or (some-> (read-path x) vector)
        (let [parts (children x)]
          (if-let [bound (collection/bound-name x)]
            (into [] (distinct)
                  (concat (mapcat read-paths (butlast parts))
                          (remove #(= bound (first %)) (read-paths (last parts)))))
            (into [] (comp (mapcat read-paths) (distinct)) parts))))))

(defn- name-segment
  [x]
  (-> (if (keyword? x) (subs (str x) 1) (str x))
      (str/replace #"[^A-Za-z0-9]" "_")))

(defn binder-name
  "The kernel identifier of a read path: kernel names are dot-separated, so
   every non-alphanumeric character is flattened to `_`."
  [path]
  (str/join "_" (map name-segment path)))

(defn binder-collision
  "`{:reason :colliding-binders :symbol :paths}` when two read paths of
   `expression` flatten to one kernel identifier, else nil."
  [expression]
  (when-let [[name paths] (->> (read-paths expression)
                               (group-by binder-name)
                               (filter (fn [[_ ps]] (< 1 (count ps))))
                               first)]
    {:reason :colliding-binders :symbol (symbol name) :paths paths}))

(defn- expanded-proposition [expression]
  (if (some collection/collection-operators (operators-in expression))
    (if-let [failure (first-refusal node-refusal expression)]
      (assoc failure :status :refused)
      (collection/unroll expression operators))
    {:expression expression}))

(defn prepare-ansatz
  "Validate syntax before expansion (even in vacuous bodies), then check
   sorts, side conditions and binders on exactly the proposition to prove.
   A bound index may become static only inside an instance."
  [expression]
  (let [{expanded :expression :as result} (expanded-proposition expression)]
    (if-let [failure (or (when (= :refused (:status result)) (dissoc result :status))
                         (first-refusal side-condition-refusal expanded)
                         (sort-refusal :prop expanded)
                         (binder-collision expanded))]
      {:refusal failure}
      {:expression expanded})))

(defn ansatz-refusal
  "Why the Ansatz lowering refuses this proposition, independent of the
   schemas of its read paths. Nil means ready to lower, not proven."
  [expression]
  (:refusal (prepare-ansatz expression)))

(defn ansatz-compatible?
  "True when `ansatz-refusal` finds nothing: every operator is in
   `ansatz-operators`, every arity is right and every side condition holds.
   Means ready to lower, never already proven."
  [expression]
  (nil? (ansatz-refusal expression)))

(defn unrolled
  "The static expansion or its named refusal. Use `prepare-ansatz` for
   the kernel's additional sort, side-condition and binder checks."
  [expression]
  (let [result (expanded-proposition expression)]
    (if (= :refused (:status result)) (dissoc result :status) (:expression result))))

(defn substitute
  "`expression` with every free `[:var x]` bound in `bindings` replaced by
   the Expr `bindings` holds for it, all at once and capture-avoiding: a
   quantifier binder whose name is bound shadows that binding in its body,
   and a binder that would capture a free variable of a replacement is
   renamed (its body with it). A literal is a value and is left alone."
  [expression bindings]
  (collection/substitute expression bindings))

(declare evaluate)

(def fault-key
  "The key a fault carries its reason under. A fault is not a value: it comes
   back from `evaluate` where a value was due, and `fault?` tests it."
  :hive-domain/fault)

(defn- fault
  "A fault of `reason` with `details`."
  [reason details]
  (assoc details fault-key reason))

(defn fault?
  "True when `x` is a fault `evaluate` returned, never a value."
  [x]
  (and (map? x) (contains? x fault-key)))

(defn unbound-variable
  "The fault of reading the undeclared variable `name`."
  [name]
  (fault :unbound-variable {:variable name}))

(declare evaluate-valid)

(defn- evaluate-all
  [expressions environment]
  (map #(evaluate-valid % environment) expressions))

(defn- any-fault
  "The first fault among `values`, or nil."
  [values]
  (first (filter fault? values)))

(defn- valued
  "`values` when none is a fault, else the first fault found."
  [values]
  (or (any-fault values) values))

(defn- exact
  "The number `x` when it is exact. On the JVM an integer a Long holds is that
   Long. In ClojureScript an integer outside the safe integers of a double may
   already be rounded, and is refused as `:hive-domain/unsafe-integer`. It is
   asked with `Number.isInteger`: `integer?` is false from 1e21 on. Anything
   but an integer is itself."
  [x]
  #?(:clj (if (and (instance? clojure.lang.BigInt x) (<= Long/MIN_VALUE x Long/MAX_VALUE))
            (long x)
            x)
     :cljs (if (and (js/Number.isInteger x) (not (js/Number.isSafeInteger x)))
             (throw (ex-info "An integer past the safe integers of a double"
                             {:error :hive-domain/unsafe-integer :value x}))
             x)))

(defn- folded
  "The operator `f` folded from the left, every operand and every step `exact`."
  [f]
  (fn
    ([a] (exact (f (exact a))))
    ([a & more] (reduce (fn [acc b] (exact (f acc (exact b)))) (exact a) more))))

(defn- quotient
  "`quot`, exact where the least Long is divided by -1 and `quot` wraps."
  [a b]
  #?(:clj (if (and (integer? a) (= -1 b)) (-' a) (quot a b))
     :cljs (quot a b)))

(defn- ordered
  "The comparison or choice `f` of operands that are `exact`."
  [f]
  #?(:clj f
     :cljs (fn [& xs] (apply f (map exact xs)))))

(def ^:private primitives
  "Operator -> the function of the same meaning as in `clojure.core`, for the
   operators that are simply applied to their evaluated arguments. `:quot`
   and `:mod` are integer division and read exactly as `clojure.core` reads
   them (see `operators`)."
  (merge #?(:clj {:+ (folded +') :- (folded -') :* (folded *')}
            :cljs {:+ (folded +) :- (folded -) :* (folded *)})
         {:quot (folded quotient) :mod (folded mod)}
         (into {} (map (fn [[op f]] [op (ordered f)]))
               {:min min :max max := = :not= not= :< < :<= <= :> > :>= >=})))

(defn- operation
  "`f` applied to the evaluated `args`, or the first fault among them."
  [f args environment]
  (let [values (valued (evaluate-all args environment))]
    (if (fault? values) values (apply f values))))

(defn- interpreted
  "The value of the declared variable `name`, or the fault of reading it."
  [name environment]
  (if (contains? environment name)
    (get environment name)
    (unbound-variable name)))

(defn- accessed
  "`[:get target key]`, with `target` read before `key` and the first fault of
   either as the answer."
  [args environment]
  (let [evaluated (evaluate-all args environment)
        target (first evaluated)
        key (second evaluated)]
    (cond
      (fault? target) target
      (fault? key) key
      :else (get target key))))

(defn- conjoined
  "The Kleene conjunction of `args`, a nil argument (a declared path bound to
   nil) being undecided: false as soon as one is, nil when one is undecided
   and none is false, true otherwise. The empty form is true and the
   one-argument form is exactly its argument, so a nil never turns a decided
   answer into the wrong one."
  [args environment]
  (loop [remaining args undecided? false]
    (if (seq remaining)
      (let [value (evaluate-valid (first remaining) environment)]
        (cond
          (fault? value) value
          (false? value) false
          (nil? value) (recur (rest remaining) true)
          :else (recur (rest remaining) undecided?)))
      (if undecided? nil true))))

(defn- disjoined
  "The Kleene disjunction of `args`: true as soon as one is, nil when one is
   undecided and none is true, false otherwise. The empty form is false and
   the one-argument form is exactly its argument."
  [args environment]
  (loop [remaining args undecided? false]
    (if (seq remaining)
      (let [value (evaluate-valid (first remaining) environment)]
        (cond
          (fault? value) value
          (true? value) true
          (nil? value) (recur (rest remaining) true)
          :else (recur (rest remaining) undecided?)))
      (if undecided? nil false))))

(defn- negated
  "`[:not p]`: the negation of `p`, or its fault."
  [args environment]
  (let [value (evaluate-valid (first args) environment)]
    (if (fault? value) value (not value))))

(defn- implicated
  "`[:implies p q]`. A nil antecedent is undecided and an implication with one
   HOLDS, which is how base read it and how `:not` reads the same nil p. A
   decided antecedent reads the consequent; a nil consequent stays nil."
  [[antecedent consequent] environment]
  (let [antecedent (evaluate-valid antecedent environment)]
    (cond
      (fault? antecedent) antecedent
      (nil? antecedent) true
      (false? antecedent) true
      :else (let [consequent (evaluate-valid consequent environment)]
              (cond (fault? consequent) consequent
                    (nil? consequent) nil
                    :else (boolean consequent))))))

(defn- chosen
  "`[:if condition then else]`: the branch the condition selects, the other
   one never evaluated."
  [[condition then else] environment]
  (let [value (evaluate-valid condition environment)]
    (if (fault? value) value (evaluate-valid (if value then else) environment))))

(defn- contained
  "`[:in value members]`: sets and maps use membership or key lookup;
   sequential collections are searched for an equal element."
  [args environment]
  (let [[value members :as values] (evaluate-all args environment)]
    (or (any-fault values) (collection/member? value members))))

(defn- collection-operation
  "The collection operator `op` on `args`, evaluated through the expression
   evaluator, so a fault is the typed fault `hive-domain.expr.collection`
   gives and never a silent value."
  [op args environment]
  (collection/evaluate op args environment evaluate-valid))

(def ^:private evaluators
  "Operator -> the function interpreting its `args` in `environment`. Every
   entry has the one `[args environment]` contract, and the table is the whole
   dispatch, so an operator it has no entry for is refused by `evaluate`
   explicitly instead of failing on a missing key."
  (merge {:literal (fn [args _environment] (first args))
          :var (fn [[name] environment] (interpreted name environment))
          :get accessed
          :and conjoined
          :or disjoined
          :not negated
          :implies implicated
          :if chosen
          :in contained
          :count (fn [args environment] (collection-operation :count args environment))
          :nth (fn [args environment] (collection-operation :nth args environment))
          :every (fn [args environment] (collection-operation :every args environment))
          :some (fn [args environment] (collection-operation :some args environment))}
         (into {}
               (map (fn [[op f]]
                      [op (fn [args environment] (operation f args environment))]))
               primitives)))

(defn- invalid!
  "Throw the invalid-expression error for `expression` with `data`."
  [expression data]
  (throw (ex-info "Invalid domain expression"
                  (assoc data
                         :error :hive-domain/invalid-expression
                         :expression expression))))

(defn- unsupported!
  "The explicit refusal of an operator `evaluators` has no entry for: a
   missing key never reads as an answer."
  [expression]
  (invalid! expression {:reason :unsupported-operator
                        :operator (first expression)}))

(defn evaluate
  "Interpret an expression against an environment map.

   Example: `[:get [:var :input] :amount]` reads `:amount` from the value
   bound to `:input`. Invalid ASTs fail loudly instead of becoming vacuous.

   A variable the environment does not declare is a typed fault,
   `{:hive-domain/fault :unbound-variable :variable name}`, not a nil that
   goes on to fail somewhere else; an operator that reads one of its arguments
   passes the fault up unchanged. A declared variable bound to nil is a value,
   not a fault.

   An undecided (`nil`) proposition is read by Kleene rules: `[:and p]` and
   `[:or p]` are `p`, a decided argument decides them, and an implication with
   an undecided antecedent HOLDS, so `[:not p]` and `[:implies p false]` agree
   on the same nil p.

   INTEGERS. On the JVM `:+ :- :* :quot :mod` are exact at any size: a result
   past Long is a BigInt, one a Long holds is a Long. A ClojureScript number is
   a double, exact up to 2^53 - 1, so there an operand or a result of an
   arithmetic operator, `:min`, `:max` or a comparison outside that range throws
   `:hive-domain/unsafe-integer` where the JVM answers. That is a limit of the
   host. It is not looked for in what `:var`, `:get`, `:literal` and `:in` read,
   nor inside a collection that `:=` compares."
  [expression environment]
  (when-not (expression? expression) (invalid! expression {}))
  (evaluate-valid expression environment))

(defn- evaluate-valid
  "`evaluate` of an expression already known to be well-shaped: `expression?`
   walks every subexpression, so it is asked once, at the top."
  [expression environment]
  (if-not (vector? expression)
    expression
    (let [[op & args] expression]
      (if-let [evaluator (get evaluators op)]
        (evaluator args environment)
        (unsupported! expression)))))

(defn- holds-valid?
  "`holds?` of an expression already known to be well-shaped: no validation."
  [expression environment]
  (let [value (evaluate-valid expression environment)]
    (if (fault? value) false (boolean value))))

(defn holds?
  "True when `expression` holds in `environment`, exactly as
   `compile-predicate` reads it. A fault is false, as base read the nil it
   returned; an undecided nil is false too. The rule lives here so every
   machine consumer reads a guard position the same way."
  [expression environment]
  (when-not (expression? expression) (invalid! expression {}))
  (holds-valid? expression environment))

(defn compile-predicate
  "Compile expression data into an environment predicate.
   The returned host fn is a runtime projection, not canonical domain data.
   A fault is false rather than truthy, so `true?` of the answer still reads
   as `it holds` and `false?` only ever means a decided false.

   The expression is validated here, once: the returned fn does not walk it
   again on each call."
  [expression]
  (when-not (expression? expression)
    (throw (ex-info "Cannot compile invalid domain expression"
                    {:error :hive-domain/invalid-expression
                     :expression expression})))
  (fn [environment] (holds-valid? expression environment)))

(defn compile-expression
  "Compile expression data into `(fn [environment] value)`, which answers what
   `evaluate` answers, a fault included. The expression is validated here, once,
   and an invalid one throws here: the returned fn does not walk it again."
  [expression]
  (when-not (expression? expression) (invalid! expression {}))
  (fn [environment] (evaluate-valid expression environment)))

(m/=> compile-expression [:=> [:cat :any] fn?])
