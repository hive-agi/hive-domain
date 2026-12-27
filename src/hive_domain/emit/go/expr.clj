(ns hive-domain.emit.go.expr
  "Lower one hive-domain expression to a Go expression, with its type and,
   for an integer, the interval of every value it can take.

   `term` is a multimethod on the operator, so each operator is one small
   method. A term is `{:text :type}`, where `:type` is `:int` (with `:lo`
   `:hi`), `:bool`, `[:enum id]`, or `:keyword` (an enum literal, with
   `:value`). The interval is computed over the TYPE bounds of the fields, the
   run-time contract, and every intermediate of `+ - *` is checked to stay in
   int64: plain Go int64 arithmetic is then exact, with no check at run time.
   Anything outside the slice is refused by name."
  (:require [clojure.string :as str]
            [hive-domain.emit.go.names :as names]
            [hive-domain.emit.go.types :as types :refer [refuse!]]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def receivers
  "The Go parameter each read root is bound to in a generated function."
  {:state "s" :input "in"})

(defn- operator-of
  "The operator of `x`: its head for an application, `:literal` for a bare
   value."
  [x]
  (if (vector? x) (first x) :literal))

(defmulti term
  "The Go term of the expression `x` in `env`: `{:state record :input record
   :context {...}}`, records as `hive-domain.emit.go.types/record-model`
   answers them."
  (fn [x _env] (operator-of x)))

(defn int-term
  "An integer term of `text` over [lo, hi]; refuses one that leaves int64."
  [text lo hi env]
  (when-not (and (types/int64? lo) (types/int64? hi))
    (refuse! :go/int64-overflow (assoc (:context env) :expression text :lo lo :hi hi)))
  {:text text :type :int :lo lo :hi hi})

(defn require-type
  "`t` when it has the type `expected`, else the refusal :go/type-mismatch."
  [t expected env]
  (when-not (= expected (:type t))
    (refuse! :go/type-mismatch (assoc (:context env) :expected expected
                                      :actual (:type t) :expression (:text t))))
  t)

(defn terms
  "The terms of `xs`, in order. An operand of an operator never stands where
   the operator's own expected type is, so the hint is dropped."
  [xs env]
  (mapv #(term % (dissoc env :expected)) xs))

(defn parenthesized [op texts]
  (str "(" (str/join (str " " op " ") texts) ")"))

(defn- literal-value
  "The value of a literal expression: `x` itself, or the `v` of `[:literal v]`."
  [x]
  (if (vector? x) (second x) x))

(defn- literal-term [value env]
  (cond
    (boolean? value) {:text (str value) :type :bool}
    (integer? value) (int-term (str "int64(" value ")") value value env)
    (simple-keyword? value) {:text (str value) :type :keyword :value value}
    :else (refuse! :go/unsupported-literal (assoc (:context env) :value value))))

(defmethod term :literal [x env]
  (literal-term (literal-value x) env))

(defn enum-constant
  "The Go constant naming `member` of the enum `enum-id`."
  [enum-id member]
  (names/joined enum-id member))

(defn- field-term [root {:keys [go-name kind min max enum-id]} env]
  (let [text (str (receivers root) "." go-name)]
    (case kind
      :int (int-term text min max env)
      :bool {:text text :type :bool}
      :enum {:text text :type [:enum enum-id]})))

(defmethod term :get [[_ target key :as x] env]
  (let [root (when (and (vector? target) (= :var (first target))) (second target))
        record (get env root)
        field (when (and record (simple-keyword? key)) (types/field record key))]
    (when-not (contains? receivers root)
      (refuse! :go/unsupported-read (assoc (:context env) :expression x)))
    (when-not field
      (refuse! :go/unknown-field (assoc (:context env) :root root :field key)))
    (field-term root field env)))

(defmethod term :var [x env]
  (refuse! :go/unsupported-read (assoc (:context env) :expression x)))

(defmethod term :quot [_ env]
  (refuse! :go/division-not-in-the-slice (assoc (:context env) :operator :quot)))

(defmethod term :mod [_ env]
  (refuse! :go/division-not-in-the-slice (assoc (:context env) :operator :mod)))

(defmethod term :default [x env]
  (refuse! :go/unsupported-operator (assoc (:context env) :operator (operator-of x))))

(defn- int-terms
  "The terms of `xs`, every one an integer."
  [xs env]
  (mapv #(require-type % :int env) (terms xs env)))

(defn- fold-interval
  "Fold `combine` over the intervals of `ts` from the left, checking every
   prefix against int64 as Go evaluates it; the term of the whole fold."
  [op combine ts env]
  (let [step (fn [acc t]
               (let [[lo hi] (combine [(:lo acc) (:hi acc)] [(:lo t) (:hi t)])]
                 (int-term (parenthesized op [(:text acc) (:text t)]) lo hi env)))]
    (reduce step (first ts) (rest ts))))

(defn- sum-interval [[a b] [c d]] [(+' a c) (+' b d)])

(defn- difference-interval [[a b] [c d]] [(-' a d) (-' b c)])

(defn- product-interval [[a b] [c d]]
  (let [corners [(*' a c) (*' a d) (*' b c) (*' b d)]]
    [(apply min corners) (apply max corners)]))

(defmethod term :+ [[_ & xs] env]
  (fold-interval "+" sum-interval (int-terms xs env) env))

(defmethod term :* [[_ & xs] env]
  (fold-interval "*" product-interval (int-terms xs env) env))

(defmethod term :- [[_ & xs] env]
  (let [ts (int-terms xs env)]
    (if (= 1 (count ts))
      (let [{:keys [text lo hi]} (first ts)]
        (int-term (str "(-" text ")") (-' hi) (-' lo) env))
      (fold-interval "-" difference-interval ts env))))

(defn- extremum [go-name pick [_ & xs] env]
  (let [ts (int-terms xs env)]
    (int-term (str go-name "(" (str/join ", " (map :text ts)) ")")
              (apply pick (map :lo ts)) (apply pick (map :hi ts)) env)))

(defmethod term :min [x env] (extremum "min" min x env))

(defmethod term :max [x env] (extremum "max" max x env))

(defn- enum-type-of
  "The one enum type among `ts`, or nil; refuses two different enums."
  [ts env]
  (let [enum-types (distinct (filter vector? (map :type ts)))]
    (when (< 1 (count enum-types))
      (refuse! :go/type-mismatch (assoc (:context env) :types (vec enum-types))))
    (first enum-types)))

(defn- as-enum
  "`t` with an enum literal resolved against `enum-type`: the Go constant of
   the member, refused when the keyword is not one."
  [t [_ enum-id :as enum-type] env]
  (if (= :keyword (:type t))
    (let [members (set (get-in env [:enums enum-id]))]
      (when-not (contains? members (:value t))
        (refuse! :go/not-an-enum-member (assoc (:context env) :enum enum-id :value (:value t))))
      {:text (enum-constant enum-id (:value t)) :type enum-type})
    t))

(defn unified
  "The terms `ts`, enum literals resolved, all of one type; refuses mixed
   types and an enum literal with no enum to belong to."
  [ts env]
  (let [enum-type (enum-type-of ts env)
        resolved (if enum-type (mapv #(as-enum % enum-type env) ts) ts)
        kinds (distinct (map :type resolved))]
    (when (some #{:keyword} kinds)
      (refuse! :go/untyped-enum-literal (assoc (:context env) :values (mapv :value ts))))
    (when (< 1 (count kinds))
      (refuse! :go/type-mismatch (assoc (:context env) :types (vec kinds))))
    resolved))

(defn- bool-term [text] {:text text :type :bool})

(defn- chain
  "`a op b && b op c ...` over the texts of `ts`."
  [op ts]
  (bool-term (parenthesized "&&" (map (fn [[a b]] (str (:text a) " " op " " (:text b)))
                                      (partition 2 1 ts)))))

(defmethod term := [[_ & xs] env]
  (chain "==" (unified (terms xs env) env)))

(defmethod term :not= [[_ & xs] env]
  (bool-term (str "!" (:text (chain "==" (unified (terms xs env) env))))))

(defn- order-chain [op xs env]
  (chain op (int-terms xs env)))

(defmethod term :< [[_ & xs] env] (order-chain "<" xs env))
(defmethod term :<= [[_ & xs] env] (order-chain "<=" xs env))
(defmethod term :> [[_ & xs] env] (order-chain ">" xs env))
(defmethod term :>= [[_ & xs] env] (order-chain ">=" xs env))

(defn- bool-terms [xs env]
  (mapv #(require-type % :bool env) (terms xs env)))

(defn- connective
  "`&&` or `||` over `xs`, or `empty` (`true` / `false`) when there is none."
  [op empty xs env]
  (if (empty? xs)
    (bool-term empty)
    (bool-term (parenthesized op (map :text (bool-terms xs env))))))

(defmethod term :and [[_ & xs] env] (connective "&&" "true" xs env))

(defmethod term :or [[_ & xs] env] (connective "||" "false" xs env))

(defmethod term :not [[_ x] env]
  (bool-term (str "!" (:text (require-type (term x env) :bool env)))))

(defmethod term :implies [[_ a b] env]
  (let [[ta tb] (bool-terms [a b] env)]
    (bool-term (str "(!" (:text ta) " || " (:text tb) ")"))))

(defmethod term :if [[_ c a b] env]
  (let [tc (require-type (term c (dissoc env :expected)) :bool env)
        branches (mapv #(term % env) [a b])
        hinted (if (vector? (:expected env))
                 (mapv #(as-enum % (:expected env) env) branches)
                 branches)
        [ta tb] (unified hinted env)
        text (str "choose(" (:text tc) ", " (:text ta) ", " (:text tb) ")")]
    (if (= :int (:type ta))
      (int-term text (min (:lo ta) (:lo tb)) (max (:hi ta) (:hi tb)) env)
      {:text text :type (:type ta)})))

(defn- member-terms
  "The literal members of the set of an `:in`, in a stable order.

   Law (Go = model): `hive-domain.expr/evaluate` never evaluates inside the
   set, so a member is a VALUE. A vector member (`[:get ...]`, `[:+ ...]`,
   even `[:literal 2]`) is a vector the model compares as data, never equal
   to an int, bool or enum element; lowering it as an expression would make Go
   disagree with the model. It is refused (:go/expression-inside-a-literal-set)
   before any member is lowered."
  [members env]
  (let [values (if (vector? members) (second members) members)]
    (when-not (set? values)
      (refuse! :go/membership-outside-a-literal-set (assoc (:context env) :members members)))
    (when-let [expressions (seq (filter vector? values))]
      (refuse! :go/expression-inside-a-literal-set
               (assoc (:context env) :members members :expressions (vec expressions))))
    (mapv #(term % env) (sort-by pr-str values))))

(defmethod term :in [[_ x members] env]
  (let [[element & ts] (unified (into [(term x env)] (member-terms members env)) env)]
    (if (empty? ts)
      (bool-term "false")
      (bool-term (parenthesized "||" (map #(str (:text element) " == " (:text %)) ts))))))

(defn lower
  "The Go term of `x` where a value of type `expected` is due (`:int`,
   `:bool` or `[:enum id]`), an enum literal resolved against it. The branches
   of an `:if` stand where the `:if` stands, so the hint reaches them."
  [x expected env]
  (let [raw (term x (assoc env :expected expected))
        resolved (if (vector? expected) (as-enum raw expected env) raw)]
    (require-type resolved expected env)))
