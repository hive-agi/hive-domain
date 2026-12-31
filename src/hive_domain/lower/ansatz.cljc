(ns hive-domain.lower.ansatz
  "Lower a proof obligation's portable AST into an Ansatz surface theorem.

   Produces the ARGUMENTS of a `prove-theorem` call — name, typed binders,
   proposition, tactics — as data. Nothing here invokes a prover, and Ansatz is
   never on this namespace's classpath.

   Every read path (`[:get [:var :state] :k]`) becomes one universally
   quantified `Int` binder. Quantifying over the fields instead of over the
   record is sound but strictly weaker: it forgets any correlation between two
   fields of the same value. The binders are reported so a caller can see
   exactly what was quantified.

   The bounds a schema places on a path enter the theorem as leading
   antecedents, so a law is stated for the values its schemas admit and for no
   others.

   A path whose schema is a closed `:enum` or `:boolean` is ENCODED: its
   binder ranges over `0..n-1` and member i is coded i (`:encodings` on the
   obligation, as `hive-domain.lower.bounds/encodings` reads them). On such a
   path `=`, `not=` and `:in` against literal members, and `=` against a path
   of the same members, lower to integer comparisons; a boolean path in the
   place of a proposition means `= 1`. Ordering, arithmetic, a literal outside
   the members and a comparison across two encodings are refused. The
   encoding table is reported on the theorem.

   Anything outside the linear integer fragment is REFUSED with a reason. A
   lowering that silently approximated the law would produce a certificate for
   a statement nobody wrote."
  (:require [clojure.string :as str]
            [hive-domain.expr :as expr]
            [hive-domain.lower.cases :as cases]
            [malli.core :as m]
            [hive-domain.lower.boolterm :as boolterm]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def integer-type
  "Ansatz type every lowered binder and literal is given.

   `:-` on Nat is truncated, so a law that subtracts is only faithful over Int."
  'Int)

(def ^:private arithmetic
  "Domain operator -> Ansatz surface head, for Int-valued terms."
  {:+ '+ :- '- :* '*})

(def ^:private comparisons
  "Domain operator -> Ansatz surface head, for the 4-arg Prop comparison form."
  {:= '= :< '< :<= '<= :> '> :>=  '>=})

(defn- literal-value
  "The statically known value `expression` denotes, or `::none`."
  [expression]
  (if (vector? expression)
    (if (= :literal (first expression)) (second expression) ::none)
    expression))

(defn- path-of
  "The read path `expression` denotes, or nil when it denotes something else.

   `[:get [:var :state] :k]` is the path `[:state :k]`."
  [expression]
  (when (vector? expression)
    (case (first expression)
      :var (let [[_ name] expression] (when (keyword? name) [name]))
      :get (let [[_ target key] expression
                 parent (path-of target)
                 k (literal-value key)]
             (when (and parent (not= ::none k)) (conj parent k)))
      nil)))

(defn- segment
  [x]
  (-> (if (keyword? x) (subs (str x) 1) (str x))
      (str/replace #"[^A-Za-z0-9]" "_")))

(defn binder-symbol
  "Ansatz identifier for a read path.

   Kernel names are dot-separated, so every non-alphanumeric character is
   flattened to `_` — `[:state :bazaar.parcela/due-cents]` becomes
   `state_bazaar_parcela_due_cents`."
  [path]
  (symbol (str/join "_" (map segment path))))

(defn paths
  "Every distinct read path in `expression`, in a stable order."
  [expression]
  (if-not (vector? expression)
    []
    (or (some-> (path-of expression) vector)
        (into [] (comp (mapcat paths) (distinct)) (rest expression)))))

(defn- binders
  "Path -> binder symbol for `expression`, or a collision report."
  [expression]
  (let [found (paths expression)
        named (map (juxt identity binder-symbol) found)
        by-symbol (group-by second named)]
    (if-let [clash (first (filter (fn [[_ v]] (< 1 (count v))) by-symbol))]
      {:error :colliding-binders
       :symbol (first clash)
       :paths (mapv first (second clash))}
      (into {} named))))

(defn- refuse
  [reason detail]
  (reduce-kv assoc {:status :unsupported :reason reason} detail))

(def ^:private truth
  "A closed proposition that holds."
  (list '= integer-type 0 0))

(def ^:private falsity
  "A closed proposition that does not hold."
  (list '= integer-type 0 1))

(defn- encoding-of
  "`{:path :members :binder}` when `expression` reads a path the environment
   encodes, else nil."
  [expression environment]
  (when-let [path (path-of expression)]
    (when-let [members (get-in environment [::encodings path])]
      {:path path :members members :binder (get environment path)})))

(defn- code-of
  "The index of `value` in `members`, or nil when it is not one of them."
  [members value]
  (first (keep-indexed (fn [index member] (when (= member value) index))
                       members)))

(defn- symbolic-literal?
  [value]
  (or (keyword? value) (boolean? value) (string? value)))

(defn- encoded-equality
  "`(= Int ...)` for `=` over two operands of which at least one reads an
   encoded path, or a refusal."
  [[a b] environment]
  (let [ea (encoding-of a environment)
        eb (encoding-of b environment)
        [encoded other] (if ea [ea b] [eb a])]
    (if (and ea eb)
      (if (= (:members ea) (:members eb))
        (list '= integer-type (:binder ea) (:binder eb))
        (refuse :mixed-encodings {:paths [(:path ea) (:path eb)]}))
      (let [value (literal-value other)
            code (when (not= ::none value) (code-of (:members encoded) value))]
        (cond
          (= ::none value) (refuse :encoded-path-compared-with-a-term
                                   {:path (:path encoded)})
          (nil? code) (refuse :literal-outside-encoding
                              {:path (:path encoded)
                               :value value
                               :members (:members encoded)})
          :else (list '= integer-type (:binder encoded) code))))))

(declare numeral)

(defn- disjunction
  "`(Or (= Int t c0) ...)` over the sorted distinct `codes`; `falsity` when
   there are none."
  [lowered codes]
  ;; `codes` are integers here, so the sort is numeric; `numeral` runs after it
  ;; because a constant past `Long` is stated as a symbol.
  (let [equalities (map #(list '= integer-type lowered (numeral %))
                        (sort (distinct codes)))]
    (if (seq equalities)
      (reduce (fn [acc p] (list 'Or acc p)) equalities)
      falsity)))

(defn- encoded-membership
  "`[:in path members]` over an encoded path, or a refusal."
  [encoded collection]
  (let [value (literal-value collection)]
    ;; `expr/evaluate` reads `:in` as `contains?`, which asks a vector or a
    ;; map for a KEY; only a set is membership.
    (if (not (set? value))
      (refuse :membership-outside-a-literal-set {:path (:path encoded)})
      (let [outside (vec (remove #(code-of (:members encoded) %) value))]
        (if (seq outside)
          (refuse :literal-outside-encoding {:path (:path encoded)
                                             :value (first outside)
                                             :members (:members encoded)})
          (disjunction (:binder encoded)
                       (map #(code-of (:members encoded) %) value)))))))

(declare term)

(defn- terms
  "Lower every argument, short-circuiting on the first refusal."
  [expressions environment]
  (reduce (fn [acc expression]
            (let [lowered (term expression environment)]
              (if (map? lowered) (reduced lowered) (conj acc lowered))))
          [] expressions))

(defn- fold-left
  "`(+ a b c)` as the nested binary applications Ansatz elaborates."
  [head args]
  (reduce (fn [acc arg] (list head acc arg)) args))

(def ^:private evaluated
  "Surface head -> the integer function it denotes: arbitrary precision on
   the JVM; ClojureScript has no such operators and computes in doubles, so
   there `exact?` guards every fold (see `numeral`)."
  #?(:clj {'+ +' '- -' '* *'}
     :cljs {'+ + '- - '* *}))

(defn- exact?
  "True when the integer `value` is carried exactly by this platform, so a
   fold over it cannot introduce a wrong constant.

   A JVM `Long` or `BigInt` is exact. In ClojureScript every number is a
   double: past `2^53` the digits are approximate, and a fold over two of them
   silently rounds (`2^63 + 1` comes back as `2^63`). Such a value is not
   folded; the application stays in the theorem and the kernel, which reads
   decimal digits exactly, computes it."
  [value]
  #?(:clj (integer? value)
     :cljs (and (integer? value) (js/Number.isSafeInteger value))))

(defn- numeral
  "The constant to state the integer `value` by: a `Long` when one holds it,
   else the `BigInt` itself (which the reader writes back with the `N` suffix).

   Probing 0.2.715 with `[:+ Long/MAX_VALUE 1]` decided this shape. The kernel
   reads a `N`-suffixed numeral EXACTLY — it elaborates `9223372036854775808N`
   as `OfNat.ofNat Int 9223372036854775808` and proves laws that hold only
   because the digits are exact past `2^63`. A bare decimal text does not work:
   the reader yields the SYMBOL `9223372036854775808`, and the kernel rejects
   it with `For input string: \"9223372036854775808\"`.

   So the `N` is what carries a constant past `Long`, and it must not be
   stripped. A `Long` (ordinary law, unchanged surface form) and a `BigInt`
   within `Long` are stated as a `Long`; only a true `BigInt` keeps the suffix."
  [value]
  (if #?(:clj (<= Long/MIN_VALUE value Long/MAX_VALUE)
         :cljs (<= (- (js/Math.pow 2 63)) value (js/Math.pow 2 63)))
    #?(:clj (long value) :cljs value)
    value))

(defn- applied
  "`head` applied to the lowered `args`, as nested binary applications. An
   application whose two operands are both exact integers is computed here:
   Ansatz 0.2.715 elaborates an operator applied to numerals alone over Nat,
   whatever type the comparison around it names. One argument to `-` negates
   it."
  [head args]
  (if (and (= '- head) (not (next args)))
    (let [operand (first args)]
      (if (integer? operand)
        (numeral ((evaluated '-) operand))
        (list '- 0 operand)))
    (let [folded (reduce (fn [acc arg]
                           (if (and (integer? acc) (exact? acc) (exact? arg))
                             ((evaluated head) acc arg)
                             (list head acc arg)))
                         args)]
      (if (integer? folded) (numeral folded) folded))))

(defn- path-term
  "The binder of `path`, or a refusal. Codes are indices, not magnitudes:
   ordering or arithmetic on an encoded path would state something of the
   encoding, not of the law."
  [path environment]
  (cond
    (get-in environment [::encodings path])
    (refuse :encoded-path-outside-equality {:path path})
    (get environment path) (get environment path)
    :else (refuse :unbound-path {:path path})))

(defn- literal-term
  "An integer literal as its numeral (see `numeral`); any other literal is
   refused."
  [value]
  (if (integer? value) (numeral value) (refuse :non-integer-literal {:value value})))

(defn- nonlinear?
  "True for a product of two terms that each read a path."
  [op args]
  (and (= :* op) (< 1 (count (remove (comp empty? paths) args)))))

(defn- arithmetic-term
  "`[op & args]` for an arithmetic `op`, lowered, or a refusal."
  [[op & args] environment]
  (cond
    (empty? args) (refuse :empty-arithmetic {:operator op})
    (nonlinear? op args) (refuse :nonlinear-product {:operator op})
    :else (let [lowered (terms args environment)]
            (if (map? lowered) lowered (applied (arithmetic op) lowered)))))

(defn- division-term
  "`[:quot a b]` / `[:mod a b]`: refused by name. The kernel's triangle has
   no division operator, and the quotient's arguments are terms, so nothing
   is gained by lowering them first. `hive-domain.expr/ansatz-refusal` gives
   the same reason before a law ever reaches here.

   The refusal also keeps the evaluator's own divergence out of Ansatz:
   `:quot` truncates toward zero while TLA+'s `\\div` is Euclidean, so a
   guessed lowering would not match the text either (see
   `hive-domain.lower.tla`)."
  [[op]]
  (refuse :division-not-in-the-kernel {:operator op}))

(def ^:private term-lowerings
  "Operator -> the function that lowers its application in term position.
   Closed: no other namespace can add or replace an entry."
  {:+ arithmetic-term
   :- arithmetic-term
   :* arithmetic-term
   :quot division-term
   :mod division-term})

(defn- operator-term
  "An operator application in term position, lowered, or a refusal. An
   operator with no entry in `term-lowerings` is refused, never guessed."
  [[op :as expression] environment]
  (if-let [lowering (get term-lowerings op)]
    (lowering expression environment)
    (refuse :unsupported-operator {:operator op :position :term})))

(defn term
  "Lower an Int-valued expression, or return a refusal map."
  [expression environment]
  (let [path (path-of expression)
        value (literal-value expression)]
    (cond
      path (path-term path environment)
      (not= ::none value) (literal-term value)
      :else (operator-term expression environment))))

(declare proposition)

(defn- propositions
  [expressions environment]
  (reduce (fn [acc expression]
            (let [lowered (proposition expression environment)]
              (if (:status lowered) (reduced lowered) (conj acc lowered))))
          [] expressions))

(defn- comparison
  "`(<= Int a b)` — the 4-arg surface form that elaborates to a Prop."
  [head args environment]
  (let [lowered (terms args environment)]
    (cond
      (map? lowered) lowered
      ;; `(< a b c)` means a chain; Ansatz comparison is strictly binary.
      (not= 2 (count lowered)) (refuse :non-binary-comparison
                                       {:operator head :arity (count lowered)})
      :else (list* head integer-type lowered))))

(defn- connective
  [head args environment]
  (let [lowered (propositions args environment)]
    (if (:status lowered) lowered (fold-left head lowered))))

(declare operator-proposition)

(defn proposition
  "Lower a Prop-valued expression, or return a refusal map. A boolean literal
   is a closed proposition; a path encoding `:boolean` means its code is 1."
  [expression environment]
  (let [value (literal-value expression)
        encoded (encoding-of expression environment)]
    (cond
      (boolean? value) (if value truth falsity)
      (not= ::none value) (refuse :non-propositional-literal {:value value})
      encoded (if (= [false true] (:members encoded))
                (list '= integer-type (:binder encoded) 1)
                (refuse :encoded-path-as-proposition {:path (:path encoded)}))
      :else (operator-proposition expression environment))))

(defn- negated
  "`(Not p)` for a lowered `p`; a refusal passes through."
  [lowered]
  (if (:status lowered) lowered (list 'Not lowered)))

(defn- statically-decided
  "`truth` or `falsity` when both operands of `op` (`:=` `:not=` `:in`) are
   known statically and one is not an integer — a substituted initial state,
   update or input — decided exactly as `hive-domain.expr/evaluate` decides
   it; nil otherwise."
  [op args]
  (let [values (map literal-value args)]
    (when (and (= 2 (count args))
               (not-any? #{::none} values)
               (not-every? integer? values))
      (let [[a b] values]
        (if (case op
              := (= a b)
              :not= (not= a b)
              :in (and (coll? b) (contains? b a)))
          truth
          falsity)))))

(defn- encoded-comparison
  "`=` over operands of which one reads an encoded path, or nil when none
   does."
  [op args environment]
  (when (some #(encoding-of % environment) args)
    (if (not= 2 (count args))
      (refuse :non-binary-comparison {:operator op :arity (count args)})
      (encoded-equality args environment))))

(defn- boolean-comparison
  "`=` / `not=` over operands of which one is a Boolean-valued operator
   application (`[:not x]`, `[:or a b]`, ...): the proposition the equality
   states, or nil when no operand is such an application."
  [op args environment]
  (when (some boolterm/proposition-application? args)
    (if (not= 2 (count args))
      (refuse :non-binary-comparison {:operator op :arity (count args)})
      ((if (= op :=) boolterm/equality boolterm/inequality)
       args #(proposition % environment)))))

(defn- equality-proposition
  "`[:= a b]`: a Boolean-valued comparison, an encoded comparison, a static
   decision, or `(= Int a b)`."
  [[op & args] environment]
  (or (boolean-comparison op args environment)
      (encoded-comparison op args environment)
      (statically-decided op args)
      (comparison '= args environment)))

(defn- inequality-proposition
  "`[:not= a b]`: the negation of what `equality-proposition` states."
  [[op & args] environment]
  (or (boolean-comparison :not= args environment)
      (some-> (encoded-comparison op args environment) negated)
      (statically-decided op args)
      (negated (comparison '= args environment))))

(defn- integer-membership
  "`[:in t members]` over an integer term `t` and a literal set of integers:
   the disjunction of `t` equal to each member, or a refusal."
  [value collection environment]
  (let [members (literal-value collection)
        lowered (term value environment)]
    (cond
      (map? lowered) lowered
      (not (set? members)) (refuse :membership-outside-a-literal-set {})
      (not-every? integer? members)
      (refuse :non-integer-literal {:value (first (remove integer? members))})
      :else (disjunction lowered (seq members)))))

(defn- boolean-membership
  "`[:in value members]` where `value` is a Boolean-valued operator
   application: the proposition `value` is one of the Boolean `members`, or
   nil when `value` is not such an application."
  [value collection environment]
  (when (boolterm/proposition-application? value)
    (boolterm/membership value (literal-value collection)
                         #(proposition % environment))))

(defn- membership-proposition
  "`[:in t members]`: a static decision, a Boolean-valued membership, an
   encoded membership, or a disjunction over integer members."
  [[op value collection :as expression] environment]
  (let [encoded (encoding-of value environment)]
    (or (statically-decided op (rest expression))
        (boolean-membership value collection environment)
        (if encoded
          (encoded-membership encoded collection)
          (integer-membership value collection environment)))))

(defn- ordering-proposition
  "`[:< a b]`, `[:<= a b]`, `[:> a b]`, `[:>= a b]` as the comparison of
   the same head."
  [[op & args] environment]
  (comparison (comparisons op) args environment))

(defn- path-proposition
  "A read in the place of a proposition is one only when its schema is
   `:boolean`; `proposition` lowers that case before dispatching here."
  [expression _environment]
  (refuse :path-as-proposition {:path (path-of expression)}))

(defn- junction
  "`head` over the lowered `args`: the closed identity with no argument, the
   argument itself with one, the left fold otherwise. A one-argument `(And p)`
   is not a surface form, so it is never stated."
  [head identity args environment]
  (case (count args)
    0 identity
    1 (proposition (first args) environment)
    (connective head args environment)))

(defn- conjunction-proposition
  [[_ & args] environment]
  (junction 'And truth args environment))

(defn- disjunction-proposition
  [[_ & args] environment]
  (junction 'Or falsity args environment))

(defn- negation-proposition
  [[_ & args] environment]
  (if (= 1 (count args))
    (negated (proposition (first args) environment))
    (refuse :non-unary-negation {:arity (count args)})))

;; Lean states implication as a function type. The Ansatz surface writes it
;; `(=> a b)`; `(-> a b)` is not read as one.
(defn- implication-proposition
  [[_ & args] environment]
  (if (not= 2 (count args))
    (refuse :non-binary-implication {:arity (count args)})
    (let [lowered (propositions args environment)]
      (if (:status lowered) lowered (cons '=> lowered)))))

(def ^:private proposition-lowerings
  "Operator -> the function that lowers its application in the place of a
   proposition. Closed: no other namespace can add or replace an entry."
  {:= equality-proposition
   :not= inequality-proposition
   :in membership-proposition
   :< ordering-proposition
   :<= ordering-proposition
   :> ordering-proposition
   :>= ordering-proposition
   :get path-proposition
   :var path-proposition
   :and conjunction-proposition
   :or disjunction-proposition
   :not negation-proposition
   :implies implication-proposition})

(defn- operator-proposition
  "Lower the Prop-valued operator application `expression`. An operator with
   no entry in `proposition-lowerings` is refused, never guessed."
  [[op :as expression] environment]
  (if-let [lowering (get proposition-lowerings op)]
    (lowering expression environment)
    (refuse :unsupported-operator {:operator op :position :prop})))

(defn- bound-hypotheses
  "The schema `bounds` (path -> `{:min :max}`) of the `ordered` paths as
   propositions over their binders. A bound is a numeral, never a raw literal:
   a schema may bound a path past `Long`."
  [bounds ordered environment]
  (for [path ordered
        [side head] [[:min '>=] [:max '<=]]
        :let [limit (get-in bounds [path side])]
        :when limit]
    (list head integer-type (get environment path) (numeral limit))))

(defn- parameter-list
  "`[x :- Int, y :- Int]` in the order the paths were found."
  [environment ordered-paths]
  (into [] (mapcat (fn [path] [(get environment path) :- integer-type]))
        ordered-paths))

(defn- introduced-name
  "The name `hN` of the next hypothesis introduced in `script`: no two
   introductions of one script share a name."
  [script]
  (symbol (str "h" (count (filter #(= 'intro (first %)) script)))))

(defn- frame
  "`(exact hN)` for the hypothesis of `scope` whose lowered proposition is
   `prop`, else nil.

   The match is SYNTACTIC on the lowered proposition: `exact` names a term
   the kernel re-checks, so a goal that is an assumption verbatim is closed
   without asking omega to case-split the hypotheses. A goal that merely
   follows from one is not this case, and is never closed here."
  [prop scope]
  (some (fn [[name stated]] (when (= stated prop) (list 'exact name))) scope))

(defn- goal-script
  "`script` extended with the steps that close the goal `prop`, `scope` the
   hypotheses in scope at that goal as `[name lowered]`, outermost first.

   Hypotheses are numbered by the introductions already in `script`, so no
   two share a name. A goal equal to a hypothesis in scope closes with
   `(exact hN)`; the two halves of a conjunction are closed on their own, each
   with the hypotheses that were introduced before the split, so a hypothesis
   introduced in one half is never named in the other."
  [script prop scope]
  (let [head (when (seq? prop) (first prop))
        framed (frame prop scope)]
    (cond
      framed (conj script framed)
      (= head '=>) (let [name (introduced-name script)]
                     (recur (conj script (list 'intro name))
                            (nth prop 2)
                            (conj scope [name (nth prop 1)])))
      (= head 'And) (-> script
                        (conj '(constructor))
                        (goal-script (nth prop 1) scope)
                        (goal-script (nth prop 2) scope))
      :else (conj script '(omega)))))

(defn tactics
  "The tactic script for a lowered `prop`: `(intro hN)` for each antecedent,
   `(constructor)` for each conjunction, whose two halves are closed in order,
   `(exact hN)` for a goal that is a hypothesis in scope verbatim, and
   `(omega)` for each remaining linear goal."
  [prop]
  (goal-script [] prop []))

(defn theorem-symbol
  "Ansatz theorem name for a law id."
  [law-id]
  (symbol (str (segment (namespace law-id)) "_" (segment (name law-id)))))

(defn- encoding-table
  "Path -> member -> code for the `encodings` of the `ordered` paths."
  [encodings ordered]
  (into {}
        (keep (fn [path]
                (when-let [members (get encodings path)]
                  [path (into {} (map-indexed (fn [code member] [member code]))
                              members)])))
        ordered))

(defn- encoded-ranges
  "Path -> `{:min 0 :max n-1}` for each path of the encoding `table`."
  [table]
  (into {} (map (fn [[path codes]] [path {:min 0 :max (dec (count codes))}]))
        table))

(defn- antecedents
  "`goal` under each of `hypotheses`, outermost first."
  [hypotheses goal]
  (reduce (fn [consequent hypothesis] (list '=> hypothesis consequent))
          goal
          (reverse hypotheses)))

(defn- theorem
  "The lowered theorem of `obligation` stating `stated-law` over the
   `ordered` paths of `environment`, with the encoding `table`."
  [{:keys [law bounds theorem-name]} {:keys [environment ordered table stated-law]}]
  (let [stated (select-keys (apply dissoc bounds (keys table)) ordered)
        prop (antecedents (bound-hypotheses (merge stated (encoded-ranges table))
                                            ordered environment)
                          stated-law)]
    (cond-> {:status :lowered
             :law law
             :theorem (or theorem-name (theorem-symbol (or law :hive-domain/anonymous)))
             :params (parameter-list environment ordered)
             :prop prop
             :tactics (tactics prop)
             :binders environment}
      (seq stated) (assoc :bounds stated)
      (seq table) (assoc :encodings table))))

(defn- stated
  "State the already expanded obligation after splitting conditional terms."
  [{:keys [law expression encodings] :as obligation} environment]
  (let [split (cases/proposition expression)
        ordered (paths split)
        stated-law (proposition split
                                (assoc environment ::encodings
                                       (select-keys encodings ordered)))]
    (if (:status stated-law)
      (assoc stated-law :law law)
      (theorem obligation {:environment environment
                           :ordered ordered
                           :table (encoding-table encodings ordered)
                           :stated-law stated-law}))))

(defn lower
  "The `prove-theorem` arguments for `obligation`, or a refusal. Only
   literal sequences and static indices/ranges expand before binding paths;
   the kernel never models a vector read as an integer.

   `:bounds` on the obligation is path -> `{:min :max}`, as
   `hive-domain.lower.bounds/of-paths` reads it from the schemas; `:encodings`
   is path -> members, as `hive-domain.lower.bounds/encodings` reads it.

   On success: `{:status :lowered :theorem sym :params [...] :prop form
   :tactics [...] :binders {path sym}}`. `:binders` is the record-to-field
   weakening made explicit; `:bounds`, present when a schema bounds a path
   the law reads, and the range `0..n-1` of every encoded path are what the
   leading antecedents of `:prop` state. `:encodings`, present when the law
   reads an encoded path, is path -> member -> the integer it is coded by."
  [{:keys [law expression] :as obligation}]
  (let [{shape :refusal expanded :expression} (expr/prepare-ansatz expression)]
    (if shape
      (assoc (refuse (:reason shape) (dissoc shape :reason)) :law law)
      (let [environment (binders expanded)]
        (if (:error environment)
          (refuse (:error environment) (dissoc environment :error))
          (stated (assoc obligation :expression expanded) environment))))))

(m/=> lower
  [:=> [:cat [:map [:expression :any]]]
   [:map [:status [:enum :lowered :unsupported]]]])
