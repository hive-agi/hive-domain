(ns hive-domain.lower.tla
  "Lower domain expressions and finite Malli schemas to TLA+ data.

   This namespace does not invoke TLC. Unsupported or unbounded schemas are
   refused with a reason rather than approximated."
  (:require [clojure.string :as str]
            [hive-domain.values :as finite]
            [malli.core :as m]
            [hive-domain.adapter.malli :as adapter]
            [hive-domain.core.values :as neutral]
            [hive-domain.core.type :as t]
            [hive-domain.expr.collection :as collection]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private operators
  "Domain operator -> TLA+ text.

   `:quot` is `\\div`, which is EUCLIDEAN, while `hive-domain.expr` reads
   `:quot` as `clojure.core/quot` and truncates toward zero. The two disagree
   on a negative dividend (-7 \\div 2 is -4 in TLC, -3 in the evaluator), so a
   law with one proves a different statement under TLA+ than it runs. `%` and
   `mod` agree at both signs. `gen/division` draws a non-negative dividend;
   the divergence is open."
  {:+ "+" :- "-" :* "*" :quot "\\div" :mod "%" := "=" :not= "/="
   :< "<" :<= "<=" :> ">" :>= ">="
   :and "/\\" :or "\\/"})

(defn- identifier [field]
  (let [text (if (keyword? field) (subs (str field) 1) (str field))
        allowed "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_"]
    (apply str
           (map (fn [ch]
                  (if (some? (str/index-of allowed (str ch))) ch \_))
                text))))

(defn- literal-collection [value parts]
  (when (every? some? parts)
    (cond
      (set? value) (str "{" (str/join ", " (sort parts)) "}")
      (sequential? value) (str "<<" (str/join ", " parts) ">>"))))

(defn- quoted-string [value]
  (str "\"" (str/escape value {\" "\\\"" \\ "\\\\" \newline "\\n"
                               \return "\\r" \tab "\\t" \formfeed "\\f"}) "\""))

(defn- literal [value]
  (cond
    (boolean? value) (if value "TRUE" "FALSE")
    (keyword? value) (quoted-string (str value))
    (string? value) (quoted-string (str "s:" value))
    (integer? value) (str value)
    (or (set? value) (sequential? value)) (literal-collection value (mapv literal value))
    :else nil))

(defn- refuse [reason detail]
  (merge {:status :unsupported :reason reason} detail))

(def ^:private loose-operators
  "Operators whose TLA+ text binds more loosely than the operator it can be an
   operand of, so it is parenthesized as an operand: `IF` runs to the end of
   the expression, `\\in` and `=>` do not mix with `=` or `\\/` bare, and a
   quantifier lowers to a `LET ... IN (\\A ...)`."
  #{:in :if :min :max :implies :every :some})

(def ^:dynamic ^:private *binders*
  "Binder name -> the TLA+ text a quantifier binds it to, while a quantifier
   body is lowered. A `:var` reads it before refusing an unlowered variable."
  {})

(def ^:dynamic ^:private *depth*
  "How many quantifiers the expression being lowered stands inside: the
   generated index variables are numbered by it, since TLA+ forbids a nested
   quantifier from re-binding one name."
  0)

(def ^:dynamic ^:private *state-sequences*
  "State fields declared to be vectors, never inferred from sampled values."
  #{})

(declare expression*)

(defn- operand
  "`arg` lowered for use as an operand of another operator."
  [arg input]
  (let [text (expression* arg input)]
    (if (and (string? text) (vector? arg) (contains? loose-operators (first arg)))
      (str "(" text ")")
      text)))

(defn- lower-args
  "Every argument of `args` lowered as an operand, in order."
  [args input]
  (mapv (fn [arg] (operand arg input)) args))

(defn- bad
  "The first refusal among the lowered `parts`, or nil."
  [parts]
  (first (filter map? parts)))

(defn- wrong-arity
  "The refusal of `op` applied to `args`, a count it does not take."
  [op args]
  (refuse :wrong-arity {:operator op :arity (count args)}))

(defn- exactly
  "The lowering `lower`, run only on exactly `n` arguments: the arity is
   checked before any argument is read."
  [op n lower]
  (fn [args input]
    (if (= n (count args)) (lower args input) (wrong-arity op args))))

(defn- at-least
  "The lowering `lower`, run only on `n` arguments or more."
  [op n lower]
  (fn [args input]
    (if (<= n (count args)) (lower args input) (wrong-arity op args))))

(defn- negated
  "`text` parenthesized when `op` is multiplicative and `text` is a negative
   number: TLA+ refuses a bare negative number beside a multiplicative
   operator, `a * -b`."
  [op text]
  (if (and (contains? #{:* :quot :mod} op) (string? text)
           (str/starts-with? text "-"))
    (str "(" text ")")
    text))

(defn- join
  "`args` lowered and joined with the infix text of `op`, in parentheses; the
   first refusal among them otherwise."
  [op args input]
  (let [parts (mapv (partial negated op) (lower-args args input))]
    (if-let [failure (bad parts)]
      failure
      (str "(" (str/join (str " " (operators op) " ") parts) ")"))))

(defn- infix
  "The lowering of `op` as its infix text between its arguments."
  [op]
  (fn [args input] (join op args input)))

(defn- connective
  "`args` joined by `/\\` or `\\/`, or the first refusal among them. A
   connective of no argument is its closed identity and one of a single
   argument is that argument, as `hive-domain.expr/evaluate` reads them."
  [op args input]
  (let [parts (lower-args args input)
        failure (bad parts)]
    (cond
      failure failure
      (empty? parts) (if (= :and op) "(TRUE)" "(FALSE)")
      (= 1 (count parts)) (str "(" (first parts) ")")
      :else (str "(" (str/join (if (= :and op) " /\\ " " \\/ ") parts) ")"))))

(defn- negation
  "`[:not a]` as `~(a)`, the operand always parenthesized so a negative
   literal never reads `~-5`."
  [[arg] input]
  (let [part (expression* arg input)]
    (if (map? part) part (str "~(" part ")"))))

(defn- implication
  "`[:implies a b]` as `(a) => (b)`."
  [args input]
  (let [parts (lower-args args input)]
    (if-let [failure (bad parts)]
      failure
      (str "(" (first parts) ") => (" (second parts) ")"))))

(defn- alternation
  "`[:if c a b]` as `IF c THEN a ELSE b`."
  [args input]
  (let [parts (lower-args args input)]
    (if-let [failure (bad parts)]
      failure
      (str "IF " (nth parts 0) " THEN " (nth parts 1) " ELSE " (nth parts 2)))))

(defn- extremum
  "`[:min a b]` / `[:max a b]` as the `IF` that keeps the smaller / larger
   one, `compared` being `<` / `>`."
  [compared args input]
  (let [parts (lower-args args input)]
    (if-let [failure (bad parts)]
      failure
      (str "IF " (first parts) " " compared " " (second parts)
           " THEN " (first parts) " ELSE " (second parts)))))

(defn- collection-kind [value]
  (cond (sequential? value) :sequence (set? value) :set :else nil))

(defn- field-membership-kind [target key-expression input]
  (let [field (if (and (vector? key-expression) (= :literal (first key-expression)))
                (second key-expression) key-expression)]
    (case target
      [:var :state] (when (contains? *state-sequences* field) :sequence)
      [:var :input] (collection-kind (get input field))
      nil)))

(defn- membership-kind
  "The expression's membership representation, when known. Literals and
   exact substituted inputs have a concrete representation; state reads
   need a declaration. Never guess from the printed TLA+ text."
  [form input]
  (if-not (vector? form)
    (collection-kind form)
    (let [[op a b c] form]
      (case op
        :literal (collection-kind a)
        :get (field-membership-kind a b input)
        :if (let [left (membership-kind b input) right (membership-kind c input)]
              (when (= left right) left))
        nil))))

(declare tla-bound-name)

(defn- membership
  "Set membership, projecting tuple elements into a set when needed. The
   needle is evaluated even for an empty sequence. A missing kind is a
   refusal, not a guess that the RHS is a TLA+ set."
  [[value members] input]
  (let [kind (membership-kind members input)
        left (operand value input)
        right (if (= :sequence kind)
                (binding [*depth* (inc *depth*)] (operand members input))
                (operand members input))]
    (or (bad [left right])
        (case kind
          :set (str left " \\in " right)
          :sequence (let [i (tla-bound-name "q" (inc *depth*))]
                      (str left " \\in { (" right ")[" i "] : " i " \\in DOMAIN (" right ") }"))
          (refuse :unsupported-membership-source {:operator :in :source members})))))

(defn- input-field
  "The literal `input` binds `field` to, or the refusal of a missing or
   unrenderable one."
  [field input]
  (if (contains? input field)
    (or (literal (get input field))
        (refuse :unsupported-input-value {:field field :value (get input field)}))
    (refuse :missing-input-value {:field field})))

(defn- read-field
  "A static root field read. The key may itself be a wrapped literal."
  [[target key-expression] input]
  (let [field (cond
                (not (vector? key-expression)) key-expression
                (= :literal (first key-expression)) (second key-expression))]
    (cond
      (not (or (keyword? field) (string? field))) (refuse :unsupported-get-key {:key key-expression})
      (= [:var :state] target) (identifier field)
      (= [:var :input] target) (input-field field input)
      :else (refuse :unsupported-get-target {:target target}))))

(defn- unary-minus
  "`[:- a]` as `(-a)`, a negative operand parenthesized as an operand, as
   `operand` parenthesizes the loose operators: a negative literal reads
   `(-(-5))`, never `--5`."
  [[arg] input]
  (let [part (operand arg input)]
    (if (map? part)
      part
      (str "(-" (if (str/starts-with? part "-") (str "(" part ")") part) ")"))))

(defn- subtraction
  "`[:- a]` negates and `[:- a b & more]` folds from the left."
  [args input]
  (case (count args)
    0 (wrong-arity :- args)
    1 (unary-minus args input)
    (join :- args input)))

(defn- length-of
  "`[:count c]` as `Len(c)`. TLA+ `Len` is defined on sequences only, so a
   non-sequential value is a TLC evaluation error, as `evaluate` faults
   `:not-a-collection`."
  [[collection] input]
  (let [part (operand collection input)]
    (if (map? part) part (str "Len(" part ")"))))

(defn- element-at
  "`[:nth c i]` as `(c)[(i) + 1]`: TLA+ sequences are indexed from 1, and an
   index out of `DOMAIN` is a TLC evaluation error, as `evaluate` faults
   `:index-out-of-range`."
  [[collection index] input]
  (let [parts (lower-args [collection index] input)]
    (if-let [failure (bad parts)]
      failure
      (str "(" (first parts) ")[" (second parts) " + 1]"))))

(defn- tla-bound-name [prefix depth]
  (str "expr_" prefix depth))

(defn- binder-body
  "Lower the quantifier `body` one quantifier deeper than `*depth*`, with the
   binder keyword `name` mapped to the TLA+ text `text`."
  [name text body input]
  (binding [*binders* (assoc *binders* name text)
            *depth* (inc *depth*)]
    (expression* body input)))

(defn- tla-collection-quantifier
  "Quantify over sequence indices, not the set of distinct values."
  [quant parsed body input]
  (let [source (operand (:collection parsed) input)
        index (tla-bound-name "q" (inc *depth*))]
    (if (map? source)
      source
      (let [part (binder-body (:name parsed) (str "(" source ")[" index "]") body input)]
        (if (map? part) part
            (str "(" quant " " index " \\in DOMAIN (" source ") : (" part "))"))))))

(defn- tla-range-quantifier
  "The TLA+ text of a range quantifier:
   `(\\A i \\in (lo)..((hi) - 1) : (body with k read as i))`."
  [quant parsed body input]
  (let [parts (lower-args [(:lo parsed) (:hi parsed)] input)]
    (if-let [failure (bad parts)]
      failure
      (let [index (tla-bound-name "q" (inc *depth*))
            part (binder-body (:name parsed) index body input)]
        (if (map? part)
          part
          (str "(" quant " " index " \\in (" (first parts) ")..((" (second parts)
               ") - 1) : (" part "))"))))))

(defn- tla-quantifier
  "Lower every `:every` as `\\A` and every `:some` as `\\E`, over the
   collection or the range the binder names (see the two lowerings above).
   The bound name is generated (`q<n>`), so no binder is shadowed and a user
   binder never names a state identifier. A binder named `:state` or
   `:input` is refused `:binder-shadows-a-root`: those name the TLA+ roots."
  [op]
  (let [quant (if (= :every op) "\\A" "\\E")]
    (fn [[binder-vector body] input]
      (let [parsed (collection/binder binder-vector)]
        (cond
          (:refusal parsed)
          (refuse :malformed-binder {:operator op :binder binder-vector})

          (contains? #{:state :input} (:name parsed))
          (refuse :binder-shadows-a-root {:operator op :binder (:name parsed)})

          (= :collection (:kind parsed))
          (tla-collection-quantifier quant parsed body input)

          :else
          (tla-range-quantifier quant parsed body input))))))

(defn- variable
  "`[:var x]`: a quantifier binder read, else the refusal of an unlowered
   variable."
  [[variable] _input]
  (if-let [bound (get *binders* variable)]
    bound
    (refuse :unlowered-variable {:variable variable})))

(def ^:private lowerings
  "Operator -> renderer of `[args input]`. A wrapped literal is data, never
   interpreted as another expression."
  (merge
   {:literal (fn [[value] _]
               (or (literal value) (refuse :unsupported-literal {:value value})))
    :var (exactly :var 1 variable)
    :get (exactly :get 2 read-field)
    :in (exactly :in 2 membership)
    :not (exactly :not 1 negation)
    :implies (exactly :implies 2 implication)
    :if (exactly :if 3 alternation)
    :min (exactly :min 2 (partial extremum "<"))
    :max (exactly :max 2 (partial extremum ">"))
    :and (partial connective :and)
    :or (partial connective :or)
    :- subtraction
    :+ (at-least :+ 2 (infix :+))
    :* (at-least :* 2 (infix :*))
    :count (exactly :count 1 length-of)
    :nth (exactly :nth 2 element-at)
    :every (exactly :every 2 (tla-quantifier :every))
    :some (exactly :some 2 (tla-quantifier :some))}
   (into {}
         (map (fn [op] [op (exactly op 2 (infix op))]))
         [:= :not= :< :<= :> :>= :quot :mod])))

(defn- expression* [form input]
  (if-not (vector? form)
    (or (literal form) (refuse :unsupported-literal {:value form}))
    (let [[op & args] form]
      (if-let [lowering (get lowerings op)]
        (lowering args input)
        (refuse :unsupported-operator {:operator op})))))

(defn expression
  "Render an Expr as TLA+ text, or return a named refusal. The three-argument
   form supplies `:state-sequences`, the set of fields known from the state
   schema to be vectors. The two-argument form has no schema knowledge.
   Nil has no representation in this lowering."
  ([form input] (expression form input nil))
  ([form input {:keys [state-sequences]}]
   (binding [*state-sequences* (or state-sequences #{})]
     (expression* form (or input {})))))

(def enumeration-limit
  "Most values any finite enumeration may produce, owned by `hive-domain.values`."
  finite/enumeration-limit)

(defn values
  "Enumerate Clojure values admitted by a finite Malli schema, through
   `hive-domain.values/values`, which owns the enumeration and its limit."
  [schema]
  (finite/values schema))

(defn- tla-value [value]
  (if (map? value)
    (let [fields (mapv (fn [[field item]]
                         (when-let [rendered (literal item)]
                           (str (identifier field) " |-> " rendered)))
                       (sort-by (comp str key) value))]
      (when (every? some? fields)
        (str "[" (str/join ", " fields) "]")))
    (literal value)))

(defn- refused
  "`answer` of the neutral enumeration, with the refused neutral type under
   `:schema` lowered back to the Malli form a report shows; a reference stays
   the keyword it names."
  [answer]
  (if-let [type (:schema answer)]
    (assoc answer :schema (if (t/type? type) (adapter/lower type) type))
    answer))

(defn value-set
  "Render a Malli schema's finite denotation as a TLA+ set.

   The values are enumerated through the neutral type
   (`hive-domain.core.values`), which is what `hive-domain.values` reads; a
   schema it does not read whole keeps that reader's own answer unchanged.

   Returns `{:status :lowered :text ...}` or an unsupported result with a
   reason, its `:schema` the form it refused. No unbounded schema is
   approximated."
  [schema]
  (let [raised (adapter/raise schema)
        answer (if (neutral/readable? raised)
                 (neutral/values-of raised)
                 (let [found (finite/values schema)]
                   (if (map? found) found {:values found})))
        found (if (:status answer) (refused answer) (:values answer))]
    (if (:status found)
      found
      (let [rendered (mapv tla-value found)
            invalid (first (keep-indexed (fn [i value] (when-not value i)) rendered))]
        (if (some? invalid)
          (refuse :unsupported-value {:schema (m/form (m/schema schema))
                                      :value (nth found invalid)})
          {:status :lowered
           :text (str "{" (str/join ", " (distinct rendered)) "}")})))))

(m/=> expression [:function
                  [:=> [:cat :any [:maybe :map]] [:or :string :map]]
                  [:=> [:cat :any [:maybe :map] [:maybe :map]] [:or :string :map]]])
(m/=> values [:=> [:cat :any] [:or [:vector :any] :map]])
(m/=> value-set [:=> [:cat :any] :map])
