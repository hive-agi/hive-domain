(ns hive-domain.expr.collection
  "The collection operators of the expression language: `:count`, `:nth`
   and the bounded quantifiers `:every` / `:some`.

   Syntax:
     [:count c]                 length of the sequential value c
     [:nth c i]                 element at 0-based index i
     [:every [x c] body]        body for every element x of c
     [:some [x c] body]         body for some element x of c
     [:every [k lo hi] body]    body for every integer lo <= k < hi
     [:some [k lo hi] body]     body for some integer lo <= k < hi

   Every quantifier is BOUNDED: it ranges over a finite collection or a
   finite integer range, so an enumerator or model checker stays finite.

   The evaluator reads a collection as any sequential value of scalars, a
   range as the half-open `clojure.core/range` `lo hi`. A value that is not
   one is a typed fault, never a silent answer. Quantifiers read their bodies
   by Kleene rules, as `:and` / `:or` read their arguments: a false instance
   decides `:every`, a true one `:some`, and an undecided (`nil`) instance
   leaves the quantifier undecided only when no instance decides it. The
   empty collection or range is true for `:every` and false for `:some`.

   This namespace also owns `substitute`, the capture-avoiding substitution
   every consumer of Expr shares (bound names are respected and a binder
   that would capture a free variable of a replacement is renamed), and
   `unroll`, the honest reading of a collection operator by the Ansatz
   kernel: the kernel is a linear integer fragment with no sequences, so an
   operator whose collection, index or range is static is expanded into
   finitely many instances, and anything else is refused by name."
  (:require [clojure.string :as str]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def collection-operators
  "The collection operators this namespace owns."
  #{:count :nth :every :some})

(def unroll-limit
  "Most instances a quantifier may be expanded into by `unroll`."
  64)

(def fault-key
  "The key of a typed fault `evaluate` returns, as `hive-domain.expr` reads
   it."
  :hive-domain/fault)

(defn- fault
  "A fault of `reason` with `details`."
  [reason details]
  (assoc details fault-key reason))

(defn fault?
  "True when `x` is a fault `evaluate` returned, never a value."
  [x]
  (and (map? x) (contains? x fault-key)))

(defn quantifier?
  "True when `op` is a bounded quantifier."
  [op]
  (or (= :every op) (= :some op)))

(defn binder
  "The parsed binder of a quantifier's binder vector: `{:kind :collection
   :name x :collection c}` for `[x c]`, `{:kind :range :name k :lo lo :hi hi}`
   for `[k lo hi]`, or `{:refusal :malformed-binder}` when it is neither."
  [vector]
  (let [candidate (when (vector? vector) (first vector))
        n (when (vector? vector) (count vector))]
    (cond
      (not (vector? vector)) {:refusal :malformed-binder}
      (not (keyword? candidate)) {:refusal :malformed-binder}
      (= 2 n) {:kind :collection :name candidate :collection (second vector)}
      (= 3 n) {:kind :range :name candidate :lo (second vector) :hi (nth vector 2)}
      :else {:refusal :malformed-binder})))

(defn binder-refusal
  "Why the quantifier's binder vector is not well-shaped, or nil. A binder
   name is a plain keyword that is not one of the vocabulary `operators`."
  [binder-vector operators]
  (let [name (when (vector? binder-vector) (first binder-vector))]
    (cond
      (not (vector? binder-vector)) :malformed-binder
      (not (keyword? name)) :malformed-binder
      (contains? operators name) :malformed-binder
      (not (<= 2 (count binder-vector) 3)) :malformed-binder
      :else nil)))

(defn- binder-sources
  "The source expressions a parsed binder ranges over: the collection, or the
   two range bounds."
  [parsed]
  (if (= :collection (:kind parsed))
    [(:collection parsed)]
    [(:lo parsed) (:hi parsed)]))

(defn children
  "Operand expressions, excluding the binder's name."
  [[op binder-vector body :as x]]
  (if (quantifier? op)
    (let [parsed (binder binder-vector)]
      (if (:refusal parsed) [] (conj (binder-sources parsed) body)))
    (rest x)))

(defn bound-name
  "The name a quantifier binds, or nil for any other expression."
  [expression]
  (when (and (vector? expression) (quantifier? (first expression)))
    (let [parsed (binder (second expression))]
      (when-not (:refusal parsed) (:name parsed)))))

;; ------------------------------------------------------------ free names

(declare free-names* free-names)

(defn- free-across
  "Free names of every expression in `expressions`, with `bound` excluded."
  [expressions bound]
  (into #{} (mapcat #(free-names* % bound)) expressions))

(defn- free-names*
  "Free names of `expression`, with `bound` excluded."
  [expression bound]
  (cond
    (not (vector? expression)) #{}
    (= :literal (first expression)) #{}
    (= :var (first expression))
    (let [name (second expression)]
      (if (contains? bound name) #{} #{name}))
    (contains? collection-operators (first expression))
    (if (quantifier? (first expression))
      (let [[_ binder-vector body] expression
            parsed (binder binder-vector)]
        (if (:refusal parsed)
          (free-across (rest expression) bound)
          (let [sources (if (= :collection (:kind parsed))
                          [(:collection parsed)]
                          [(:lo parsed) (:hi parsed)])]
            (into (free-across sources bound)
                  (free-names* body (conj bound (:name parsed)))))))
      (free-across (rest expression) bound))
    :else (free-across (rest expression) bound)))

(defn free-names
  "The names `expression` reads through `:var` that no binder of it binds."
  [expression]
  (free-names* expression #{}))

(defn operators-in
  "Every operator of `expression`, descending a quantifier's binder vector as
   a binder rather than an application."
  [expression]
  (cond
    (not (vector? expression)) #{}
    (= :literal (first expression)) #{(first expression)}
    (contains? collection-operators (first expression))
    (into #{(first expression)} (mapcat operators-in) (children expression))
    :else (into #{(first expression)} (mapcat operators-in) (rest expression))))

;; ----------------------------------------------------------- substitution

(defn- keyword-names-in
  "Every keyword `expression` uses as a `:var` read or as a binder name; the
   names a fresh binder name must avoid."
  [expression]
  (cond
    (not (vector? expression)) #{}
    (= :literal (first expression)) #{}
    (= :var (first expression)) (if (keyword? (second expression)) #{(second expression)} #{})
    (and (vector? expression) (quantifier? (first expression)))
    (let [[_ binder-vector body] expression
          parsed (binder binder-vector)]
      (if (:refusal parsed)
        (into #{} (mapcat keyword-names-in) (rest expression))
        (into (conj (keyword-names-in body) (:name parsed))
              (mapcat keyword-names-in)
              (if (= :collection (:kind parsed))
                [(:collection parsed)]
                [(:lo parsed) (:hi parsed)]))))
    :else (into #{} (mapcat keyword-names-in) (rest expression))))

(defn- fresh-name
  "A keyword like `name` with a suffix no name of `taken` holds."
  [name taken]
  (let [base (clojure.core/name name)
        ns-part (namespace name)]
    (loop [n 1]
      (let [candidate (if ns-part
                        (keyword ns-part (str base "_" n))
                        (keyword (str base "_" n)))]
        (if (contains? taken candidate)
          (recur (inc n))
          candidate)))))

(defn- rebuild
  "The quantifier `[op binder-vector body]` with `name` bound over `sources`;
   one source is a collection binder, two are a range binder."
  [op name sources body]
  (if (= 1 (count sources))
    [op [name (first sources)] body]
    [op [name (first sources) (second sources)] body]))

(declare substitute-in)

(defn- substitute-quantifier
  "`expression`, a quantifier, with every free variable in `active` replaced.
   A binder whose name is in `active` shadows that binding in its body; a
   binder that would capture a free variable of a replacement that enters its
   body is renamed, its body with it."
  [[op binder-vector body :as expression] active]
  (let [parsed (binder binder-vector)]
    (if (:refusal parsed)
      (into [op] (map #(substitute-in % active)) (rest expression))
      (let [sources' (mapv #(substitute-in % active) (binder-sources parsed))
            name (:name parsed)
            inner (dissoc active name)
            replacement-names (free-across (vals inner) #{})]
        (if (contains? replacement-names name)
          (let [taken (into (into (conj replacement-names name) (keys active))
                            (keyword-names-in expression))
                z (fresh-name name taken)]
            (rebuild op z sources'
                     (substitute-in body (assoc inner name [:var z]))))
          (rebuild op name sources' (substitute-in body inner)))))))

(defn- substitute-in
  "`expression` with every free `[:var k]` whose `k` is in `active` replaced by
   the expression `active` holds, all at once and capture-avoiding.

   A binder whose name is in `active` shadows that binding in its body: the
   body is substituted under `active` minus the bound name. A binder that
   would capture a free variable of a replacement that DOES enter its body is
   renamed, its body with it, so no free variable of a replacement is ever
   captured."
  [expression active]
  (cond
    (not (vector? expression)) expression
    (= :literal (first expression)) expression
    (= :var (first expression))
    (let [name (second expression)]
      (if (contains? active name) (get active name) expression))
    (and (contains? collection-operators (first expression))
         (quantifier? (first expression)))
    (substitute-quantifier expression active)
    :else
    (into [(first expression)] (map #(substitute-in % active)) (rest expression))))

(defn substitute
  "`expression` with every free `[:var x]` bound in `bindings` replaced by
   the expression `bindings` holds for it, all at once and capture-avoiding.
   A literal is a value and is left alone."
  [expression bindings]
  (substitute-in expression bindings))

(defn avoid-binder-capture
  "Rename the binder of a quantifier if an expression to be inserted could
   contribute a free variable of the same name. Its sources are unchanged;
   within the body the existing substitution handles nested shadowing."
  [[op binder-vector body :as expression] replacements]
  (let [{:keys [name refusal] :as parsed} (binder binder-vector)
        replacement-names (when-not refusal (free-across replacements #{}))]
    (if (contains? replacement-names name)
      (let [fresh (fresh-name name (into replacement-names (keyword-names-in expression)))]
        (rebuild op fresh (binder-sources parsed) (substitute body {name [:var fresh]})))
      expression)))

;; ------------------------------------------------------------- evaluation

(defn- evaluate-list
  "Evaluate `expressions` through `interpret`, the first fault short-circuiting."
  [interpret expressions environment]
  (reduce (fn [acc expression]
            (let [value (interpret expression environment)]
              (if (fault? value) (reduced value) (conj acc value))))
          [] expressions))

(defn- sequential-value
  "`value` when it is sequential, else the `:not-a-collection` fault of `op`."
  [value op]
  (if (sequential? value)
    value
    (fault :not-a-collection {:operator op :value value})))

(defn- count-value
  [args environment interpret]
  (let [value (interpret (first args) environment)]
    (cond
      (fault? value) value
      :else (let [checked (sequential-value value :count)]
              (if (fault? checked) checked (count checked))))))

(defn- nth-value
  [args environment interpret]
  (let [evaluated (evaluate-list interpret args environment)]
    (if (fault? evaluated)
      evaluated
      (let [[coll i] evaluated
            checked (sequential-value coll :nth)]
        (cond
          (fault? checked) checked
          (not (integer? i)) (fault :non-integer-index {:index i})
          (or (neg? i) (<= (count checked) i))
          (fault :index-out-of-range {:index i :count (count checked)})
          :else (nth checked i))))))

(defn- range-members [lo hi]
  (cond
    (not (integer? lo)) (fault :non-integer-bound {:bound lo})
    (not (integer? hi)) (fault :non-integer-bound {:bound hi})
    :else {:values (range lo hi)}))

(defn- quantify
  "Fold `step` over `members` by Kleene rules: `decider` decides at once,
   `nil` is undecided, a fault is answered at once, and `identity` is the
   answer when nothing decided. `step` is `(fn [element] value-or-fault)`."
  [members step decider identity]
  (loop [remaining (seq members) undecided? false]
    (if remaining
      (let [value (step (first remaining))]
        (cond
          (fault? value) value
          (= value decider) decider
          (nil? value) (recur (next remaining) true)
          :else (recur (next remaining) undecided?)))
      (if undecided? nil identity))))

(defn- quantifier-members [parsed op environment interpret]
  (let [args (evaluate-list interpret (binder-sources parsed) environment)]
    (cond
      (fault? args) args
      (= :range (:kind parsed)) (apply range-members args)
      :else (let [checked (sequential-value (first args) op)]
              (if (fault? checked) checked {:values checked})))))

(defn- quantified-value
  "Evaluate the bounded quantifier `op` on its `[binder-vector body]`, or a
   fault."
  [op [binder-vector body] environment interpret]
  (let [parsed (binder binder-vector)]
    (if (:refusal parsed)
      (fault :malformed-binder {:operator op :binder binder-vector})
      (let [members (quantifier-members parsed op environment interpret)
            name (:name parsed)
            every? (= :every op)]
        (if (fault? members)
          members
          (quantify (:values members)
                    (fn [element] (interpret body (assoc environment name element)))
                    (if every? false true)
                    (if every? true false)))))))

(defn evaluate
  "Interpret the collection application `op` on `args` in `environment`,
   through `interpret` (the expression evaluator, answering a fault map or a
   value). Returns the value or a typed fault:
     :not-a-collection    a collection operator applied to a non-sequential
     :non-integer-index   an `:nth` index that is not an integer
     :index-out-of-range  an `:nth` index below 0 or past the last element
     :non-integer-bound   a range bound that is not an integer
     :malformed-binder    a binder vector that is neither `[x c]` nor
                          `[k lo hi]`"
  [op args environment interpret]
  (case op
    :count (count-value args environment interpret)
    :nth (nth-value args environment interpret)
    (:every :some) (quantified-value op args environment interpret)))

(defn member?
  "Expr membership of a value. Vectors and lists contain elements, not
   indices. Sets and maps use their ordinary membership/key semantics."
  [value members]
  (if (sequential? members)
    (boolean (some #(= value %) members))
    (contains? members value)))

(defn- value-or-throw [value]
  (if (fault? value)
    (throw (ex-info "Invalid Expr operand" value))
    value))

(defn checked-collection
  "Collection operands in generated Clojure. Reuse the evaluator's checks,
   but throw its fault data instead of passing a fault map as a value."
  [op & args]
  (case op
    (:count :nth) (value-or-throw (evaluate op args nil (fn [value _] value)))
    :range (:values (value-or-throw (apply range-members args)))
    (:every :some) (value-or-throw (sequential-value (first args) op))))

(defn kleene-fold
  "Run generated Boolean operands lazily, stopping at a decision or fault."
  [op members step]
  (let [decider (contains? #{:or :some} op)]
    (value-or-throw (quantify members step decider (not decider)))))

(defn kleene-operands
  "Evaluate thunks in order, with Expr's short-circuit and nil rules."
  [op operands]
  (kleene-fold op operands (fn [operand] (operand))))

(defn consequent-value
  "The value of an implication's consequent, once it is reached."
  [value]
  (when (some? value) (boolean (value-or-throw value))))

(defn literal-form
  "Emit an EDN value, not a call, a variable, or evaluated container contents."
  [value]
  (if (or (coll? value) (symbol? value)) (list 'quote value) value))

;; ------------------------------------------------------------- unrolling

(defn quantifier-form
  "Checked Clojure shared by both emitters. Source positions precede the
   body position; only the body gains the fresh, position-derived local. It is
   no symbol of any form in `bindings`."
  [[op binder-vector body] bindings path emit]
  (let [{:keys [name kind refusal] :as parsed} (binder binder-vector)
        stem (str "element__" (str/join "_" path))
        occupied (into #{} (filter symbol?) (tree-seq coll? seq (vec (vals bindings))))
        bound (first (remove occupied (map symbol (iterate #(str % "_") stem))))]
    (when refusal
      (throw (ex-info "Malformed binder" {:reason refusal :binder binder-vector})))
    (let [sources (mapv #(emit bindings (conj path %1) %2)
                        (range) (binder-sources parsed))
          members (list* `checked-collection (if (= kind :range) :range op) sources)
          step (emit (assoc bindings name bound) (conj path (count sources)) body)]
      `(kleene-fold ~op ~members (fn [~bound] ~step)))))

(defn operator-form
  "Shared Clojure form for checked collection operations and nil-aware logic.
   `emit` lowers an operand at its index. Thunks retain short-circuiting."
  [[op & args] emit]
  (case op
    (:count :nth) (list* `checked-collection op (mapv emit (range) args))
    :in (list* `member? (mapv emit (range) args))
    (:and :or) `(kleene-operands ~op ~(mapv (fn [i arg] `(fn [] ~(emit i arg))) (range) args))
    :implies `(if ~(emit 0 (first args)) (consequent-value ~(emit 1 (second args))) true)))

(defn- literal-sequential
  "The sequential value `expression` is statically, or `::none`. Only a
   `[:literal v]` whose `v` is sequential is a collection literal: the
   evaluator never evaluates inside a literal."
  [expression]
  (if (and (vector? expression)
           (= :literal (first expression))
           (sequential? (second expression)))
    (second expression)
    ::none))

(defn- static-int
  "The integer `expression` is statically, or `::none`."
  [expression]
  (cond
    (integer? expression) expression
    (and (vector? expression) (= :literal (first expression))
         (integer? (second expression))) (second expression)
    :else ::none))

(defn- value-expression
  "`value` as an Expr: a vector is an operator application unless wrapped."
  [value]
  (if (vector? value) [:literal value] value))

(defn- refused [reason detail] (merge {:status :refused :reason reason} detail))

(declare unroll)

(declare expand-node)

(defn- unroll-body
  "Thread the remaining instance budget through all siblings."
  [head bodies context]
  (loop [remaining (seq bodies) done [head] budget (:budget context)]
    (if remaining
      (let [result (expand-node (first remaining) (assoc context :budget budget))]
        (if (= :refused (:status result))
          result
          (recur (next remaining) (conj done (:expression result)) (:budget result))))
      {:status :ok :expression done :budget budget})))

(defn- unroll-collection-instances [op {:keys [name collection]} body]
  (let [literal (literal-sequential collection)]
    (cond
      (= ::none literal)
      (refused :collection-not-in-the-kernel {:operator op :collection collection})
      (< unroll-limit (count literal))
      (refused :unroll-limit {:operator op :limit unroll-limit :size (count literal)})
      :else {:instances (map #(substitute body {name (value-expression %)}) literal)})))

(defn- unroll-range-instances [op name body parsed]
  (let [lo (static-int (:lo parsed))
        hi (static-int (:hi parsed))]
    (cond
      (= ::none lo) (refused :range-not-static {:operator op :bound :lo :value (:lo parsed)})
      (= ::none hi) (refused :range-not-static {:operator op :bound :hi :value (:hi parsed)})
      :else (let [size (max 0 (#?(:clj -' :cljs -) hi lo))]
              (if (> size unroll-limit)
                (refused :unroll-limit {:operator op :limit unroll-limit :size size})
                {:instances (map #(substitute body {name %}) (range lo hi))})))))

(defn- unroll-quantifier [[op binder-vector body] {:keys [operators budget] :as context}]
  (let [parsed (binder binder-vector)]
    (if (binder-refusal binder-vector operators)
      (refused :malformed-binder {:operator op :binder binder-vector})
      (let [found (if (= :collection (:kind parsed))
                    (unroll-collection-instances op parsed body)
                    (unroll-range-instances op (:name parsed) body parsed))
            remaining (- budget (count (:instances found)))]
        (cond
          (:status found) found
          (neg? remaining) (refused :unroll-limit {:operator op :limit unroll-limit})
          :else (unroll-body (if (= :every op) :and :or) (:instances found)
                             (assoc context :budget remaining)))))))

(defn- unroll-count
  "Unroll `[:count c]`: a static sequential literal is its length, anything
   else is refused `:collection-not-in-the-kernel`."
  [[_ collection]]
  (let [literal (literal-sequential collection)]
    (if (= ::none literal)
      (refused :collection-not-in-the-kernel {:operator :count :collection collection})
      {:status :ok :expression (count literal)})))

(defn- unroll-nth [[_ collection index]]
  (let [literal (literal-sequential collection)
        i (static-int index)]
    (cond
      (= ::none literal) (refused :collection-not-in-the-kernel {:operator :nth :collection collection})
      (= ::none i) (refused :index-not-static {:operator :nth :index index})
      (or (neg? i) (<= (count literal) i))
      (refused :index-out-of-range {:operator :nth :index i :count (count literal)})
      :else {:status :ok :expression (value-expression (nth literal i))})))

(defn- unroll-application [[op & args] context]
  (unroll-body op args context))

(defn- expand-node [expression context]
  (let [op (when (vector? expression) (first expression))]
    (case op
      (:every :some) (unroll-quantifier expression context)
      :count (assoc (unroll-count expression) :budget (:budget context))
      :nth (assoc (unroll-nth expression) :budget (:budget context))
      (:literal :var nil) {:status :ok :expression expression :budget (:budget context)}
      (unroll-application expression context))))

(defn unroll
  "Expand literal counts, literal in-bounds indices and bounded literal
   quantifiers. The entire expansion shares `unroll-limit` instances.
   A dynamic read, index or range is refused, never approximated."
  [expression operators]
  (dissoc (expand-node expression {:operators operators :budget unroll-limit}) :budget))
