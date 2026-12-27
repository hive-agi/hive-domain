(ns hive-domain.emit.web.expr
  "Lower one hive-domain expression to the text of a web target, with its type
   and, for an integer, the interval of every value it can take.

   The typing, the interval proof and the refusals are written ONCE here; a
   target only says how it spells an operator, through the DIALECT map under
   `:dialect` of the environment, every entry required:

     :int :bool   value -> text (an int may be negative)
     :enum        enum-id, member -> text
     :read        root (:state | :input), field model -> text
     :arith       operator (:+ :- :*), a, b -> text
     :negate      a -> text
     :extremum    :min | :max, [text ...] (two or more) -> text
     :compare     operator (:= :< :<= :> :>=), a, b -> text
     :all :any    [text ...] (two or more) -> text
     :not         a -> text
     :if          condition, then, else -> text

   A text given to a dialect function stands as an operand there, so each
   function answers a text that is safe as an operand: it brings its own
   parentheses.

   A term is `{:text :type}`, where `:type` is `:int` (with `:lo` `:hi`),
   `:bool`, `[:enum id]`, or `:keyword` (an enum literal not yet resolved, with
   `:value`). The interval of every intermediate of `+ - *` over the TYPE
   bounds must stay in the safe integers of a double, so the plain arithmetic
   of the target is exact with no check at run time. A product or a negation
   can still answer the double -0: every comparison of the targets reads it as
   0, `Object.is` and `assert.deepStrictEqual` do not. Anything outside the
   slice is refused by name."
  (:require [hive-domain.emit.web.types :as types :refer [refuse!]]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- operator-of [x]
  (if (vector? x) (first x) :literal))

(defmulti term
  "The term of the expression `x` in `env`: `{:dialect :state :input :enums
   :context}`, records as `hive-domain.emit.web.types/record-model` answers."
  (fn [x _env] (operator-of x)))

(defn- spell [env part & args]
  (apply (get-in env [:dialect part]) args))

(defn- int-term [text lo hi env]
  (when-not (and (types/safe-int? lo) (types/safe-int? hi))
    (refuse! :web/unsafe-integer (assoc (:context env) :expression text :lo lo :hi hi)))
  {:text text :type :int :lo lo :hi hi})

(defn- bool-term [text] {:text text :type :bool})

(defn- require-type [t expected env]
  (when-not (= expected (:type t))
    (refuse! :web/type-mismatch (assoc (:context env) :expected expected
                                       :actual (:type t) :expression (:text t))))
  t)

(defn- terms
  "The terms of the operands `xs`. An operand never stands where the operator's
   own expected type is, so the hint is dropped."
  [xs env]
  (mapv #(term % (dissoc env :expected)) xs))

(defn- literal-term [value env]
  (cond
    (boolean? value) (bool-term (spell env :bool value))
    (integer? value) (int-term (spell env :int value) value value env)
    (simple-keyword? value) {:text (str value) :type :keyword :value value}
    :else (refuse! :web/unsupported-literal (assoc (:context env) :value value))))

(defmethod term :literal [x env]
  (literal-term (if (vector? x) (second x) x) env))

(defn- field-term [root {:keys [kind min max enum-id] :as field} env]
  (let [text (spell env :read root field)]
    (case kind
      :int (int-term text min max env)
      :bool (bool-term text)
      :enum {:text text :type [:enum enum-id]})))

(defmethod term :get [[_ target key :as x] env]
  (let [root (when (and (vector? target) (= :var (first target))) (second target))]
    (when-not (#{:state :input} root)
      (refuse! :web/unsupported-read (assoc (:context env) :expression x)))
    (if-let [field (some-> (get env root) (types/field key))]
      (field-term root field env)
      (refuse! :web/unknown-field (assoc (:context env) :root root :field key)))))

(defmethod term :default [x env]
  (let [operator (operator-of x)
        context (:context env)]
    (case operator
      (:quot :mod) (refuse! :web/division-not-in-the-slice (assoc context :operator operator))
      :var (refuse! :web/unsupported-read (assoc context :expression x))
      (refuse! :web/unsupported-operator (assoc context :operator operator)))))

(defn- int-terms [xs env]
  (mapv #(require-type % :int env) (terms xs env)))

(defn- fold-interval
  "Fold `combine` over the intervals of `ts` from the left, checking every
   prefix as the target evaluates it; the term of the whole fold."
  [op combine ts env]
  (reduce (fn [acc t]
            (let [[lo hi] (combine [(:lo acc) (:hi acc)] [(:lo t) (:hi t)])]
              (int-term (spell env :arith op (:text acc) (:text t)) lo hi env)))
          (first ts) (rest ts)))

(defn- sum-interval [[a b] [c d]] [(+' a c) (+' b d)])

(defn- difference-interval [[a b] [c d]] [(-' a d) (-' b c)])

(defn- product-interval [[a b] [c d]]
  (let [corners [(*' a c) (*' a d) (*' b c) (*' b d)]]
    [(apply min corners) (apply max corners)]))

(defmethod term :+ [[_ & xs] env]
  (fold-interval :+ sum-interval (int-terms xs env) env))

(defmethod term :* [[_ & xs] env]
  (fold-interval :* product-interval (int-terms xs env) env))

(defmethod term :- [[_ & xs] env]
  (let [ts (int-terms xs env)]
    (if (= 1 (count ts))
      (let [{:keys [text lo hi]} (first ts)]
        (int-term (spell env :negate text) (-' hi) (-' lo) env))
      (fold-interval :- difference-interval ts env))))

(defn- extremum [which pick [_ & xs] env]
  (let [ts (int-terms xs env)]
    (int-term (spell env :extremum which (mapv :text ts))
              (apply pick (map :lo ts)) (apply pick (map :hi ts)) env)))

(defmethod term :min [x env] (extremum :min min x env))

(defmethod term :max [x env] (extremum :max max x env))

(defn- enum-type-of [ts env]
  (let [enum-types (distinct (filter vector? (map :type ts)))]
    (when (< 1 (count enum-types))
      (refuse! :web/type-mismatch (assoc (:context env) :types (vec enum-types))))
    (first enum-types)))

(defn- as-enum
  "`t` with an enum literal resolved against `enum-type`, refused when the
   keyword is not a member."
  [t [_ enum-id :as enum-type] env]
  (if (= :keyword (:type t))
    (do (when-not (some #{(:value t)} (get-in env [:enums enum-id]))
          (refuse! :web/not-an-enum-member
                   (assoc (:context env) :enum enum-id :value (:value t))))
        {:text (spell env :enum enum-id (:value t)) :type enum-type})
    t))

(defn- unified
  "The terms `ts`, enum literals resolved, all of one type."
  [ts env]
  (let [enum-type (enum-type-of ts env)
        resolved (if enum-type (mapv #(as-enum % enum-type env) ts) ts)
        kinds (distinct (map :type resolved))]
    (when (some #{:keyword} kinds)
      (refuse! :web/untyped-enum-literal (assoc (:context env) :values (mapv :value ts))))
    (when (< 1 (count kinds))
      (refuse! :web/type-mismatch (assoc (:context env) :types (vec kinds))))
    resolved))

(defn- connect
  "`:all` or `:any` over `texts`, or the neutral literal when there is none."
  [part neutral texts env]
  (bool-term (case (count texts)
               0 (spell env :bool neutral)
               1 (first texts)
               (spell env part (vec texts)))))

(defn- chain [op ts env]
  (connect :all true
           (map (fn [[a b]] (spell env :compare op (:text a) (:text b))) (partition 2 1 ts))
           env))

(defmethod term := [[_ & xs] env]
  (chain := (unified (terms xs env) env) env))

(defmethod term :not= [[_ & xs] env]
  (bool-term (spell env :not (:text (chain := (unified (terms xs env) env) env)))))

(defmethod term :< [[_ & xs] env] (chain :< (int-terms xs env) env))
(defmethod term :<= [[_ & xs] env] (chain :<= (int-terms xs env) env))
(defmethod term :> [[_ & xs] env] (chain :> (int-terms xs env) env))
(defmethod term :>= [[_ & xs] env] (chain :>= (int-terms xs env) env))

(defn- bool-texts [xs env]
  (mapv #(:text (require-type % :bool env)) (terms xs env)))

(defmethod term :and [[_ & xs] env] (connect :all true (bool-texts xs env) env))

(defmethod term :or [[_ & xs] env] (connect :any false (bool-texts xs env) env))

(defmethod term :not [[_ x] env]
  (bool-term (spell env :not (first (bool-texts [x] env)))))

(defmethod term :implies [[_ a b] env]
  (let [[ta tb] (bool-texts [a b] env)]
    (bool-term (spell env :any [(spell env :not ta) tb]))))

(defmethod term :if [[_ c a b] env]
  (let [condition (first (bool-texts [c] env))
        branches (mapv #(term % env) [a b])
        expected (:expected env)
        hinted (if (vector? expected) (mapv #(as-enum % expected env) branches) branches)
        [ta tb] (unified hinted env)
        text (spell env :if condition (:text ta) (:text tb))]
    (if (= :int (:type ta))
      (int-term text (min (:lo ta) (:lo tb)) (max (:hi ta) (:hi tb)) env)
      {:text text :type (:type ta)})))

(defn- member-terms
  "The literal members of the set of an `:in`, in a stable order. The model
   never evaluates inside the set, so a vector member is data and is refused."
  [members env]
  (let [values (if (vector? members) (second members) members)]
    (when-not (set? values)
      (refuse! :web/membership-outside-a-literal-set (assoc (:context env) :members members)))
    (when-let [expressions (seq (filter vector? values))]
      (refuse! :web/expression-inside-a-literal-set
               (assoc (:context env) :members members :expressions (vec expressions))))
    (mapv #(term % env) (sort-by pr-str values))))

(defmethod term :in [[_ x members] env]
  (let [operands (dissoc env :expected)
        [element & ts] (unified (into [(term x operands)] (member-terms members operands)) env)]
    (connect :any false
             (map #(spell env :compare := (:text element) (:text %)) ts)
             env)))

(defn lower
  "The term of `x` where a value of type `expected` is due (`:int`, `:bool` or
   `[:enum id]`), an enum literal resolved against it."
  [x expected env]
  (let [raw (term x (assoc env :expected expected))
        resolved (if (vector? expected) (as-enum raw expected env) raw)]
    (require-type resolved expected env)))

(defn value-text
  "The text of the value `x` of the field model `field` in `dialect`: how an
   emitter writes the initial state and the states and inputs of a case."
  [dialect {:keys [kind enum-id]} x]
  (case kind
    :int ((:int dialect) x)
    :bool ((:bool dialect) x)
    :enum ((:enum dialect) enum-id x)))
