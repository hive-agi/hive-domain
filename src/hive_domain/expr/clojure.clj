(ns hive-domain.expr.clojure
  "How an emitted `:and` or `:or` is written in Clojure: as the ordinary macro
   when no operand can be nil, else as the three-valued call of
   `hive-domain.expr.collection`."
  (:require [hive-domain.expr.collection :as collection]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def operators
  "Operator -> what an emitted form calls for it. Each is qualified, so no
   variable, argument or law of the same name can shadow it; `if` is a special
   form, which nothing shadows."
  {:+ `+ :- `- :* `* :quot `quot :mod `mod :min `min :max `max
   := `= :not= `not= :< `< :<= `<= :> `> :>= `>=
   :not `not :if 'if :get `get})

(def plain-nodes
  "Most nodes of a form that may hold the macro. The macro nests once per
   operand and keeps every operand in the method around it, so a large form
   overflows the stack of the compiler or the size of a method. The operands of
   the call are functions of their own."
  256)

(defn within-budget
  "The form `emit` gives for `booleans`, or, when it has more than
   `plain-nodes` nodes, the one it gives for nil: three-valued throughout."
  [booleans emit]
  (let [form (emit booleans)]
    (if (<= (bounded-count (inc plain-nodes) (tree-seq coll? seq form)) plain-nodes)
      form
      (emit nil))))

(defn- boolean-form?
  "True when the Clojure emitted for `expression` returns true or false, or
   throws. `booleans` names the variables that hold true or false. False means
   not known."
  [booleans expression]
  (if (vector? expression)
    (let [[op & args] expression]
      (case op
        :literal (boolean? (first args))
        :var (contains? booleans (first args))
        (:= :not= :< :<= :> :>= :in :not) true
        (:if :implies) (every? #(boolean-form? booleans %) (rest args))
        (:and :or) (every? #(boolean-form? booleans %) args)
        false))
    (boolean? expression)))

(defn fold-form
  "The Clojure form of the `:and` or `:or` `expression`. `emit` lowers an
   operand at its index; `booleans` names the variables in scope that hold
   true or false and never nil, and is nil to ask for the call."
  [[op & args :as expression] booleans emit]
  (if (and booleans
           (seq args)
           (every? #(boolean-form? booleans %) args))
    (cons (symbol "clojure.core" (name op)) (mapv emit (range) args))
    (collection/operator-form expression emit)))

(m/=> within-budget [:=> [:cat [:set :keyword] fn?] :any])
(m/=> fold-form [:=> [:cat vector? [:maybe [:set :keyword]] fn?] seq?])
