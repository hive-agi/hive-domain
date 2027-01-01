(ns hive-domain.emit.web.python.source
  "The text of a generated Python core, from a plan of
   `hive-domain.emit.web.plan` for `target`. Pure: no section reads the
   machine.

   A transition may be called `state` or `input`, like a parameter of the
   generated text: a function reads the module's transitions only through
   `_TRANSITIONS`, so no parameter hides one. A private name of the text starts
   with an underscore, which no name of the plan does."
  (:require [clojure.string :as str]
            [hive-domain.emit.web.expr :as expr]
            [hive-domain.emit.web.names :as names]
            [hive-domain.emit.web.python.spelling :as spelling]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn field-name
  "The attribute the field model `field` has on a generated record."
  [field]
  (spelling/snake (:key field)))

(defn member-path
  "The Python name of `member` of the enum `enum-id`: `Verdict.NONE`."
  [enum-id member]
  (str (names/pascal enum-id) "." (spelling/constant member)))

(defn refusal-path
  "The Python name of the refusal `refusal-id`: `Refusal.AT_LIMIT`."
  [refusal-id]
  (str "Refusal." (spelling/constant refusal-id)))

(defn id-text
  "The Python string that stands for the keyword `k`: `\"counter/bump\"`."
  [k]
  (spelling/string-literal (names/keyword-text k)))

(defn- joined [separator texts]
  (str "(" (str/join separator texts) ")"))

(defn- tuple-text [texts]
  (if (= 1 (count texts))
    (str "(" (first texts) ",)")
    (joined ", " texts)))

(defn- infix [op a b]
  (joined (str " " op " ") [a b]))

(defn- call [head & args]
  (str head (joined ", " args)))

(defn- negated
  "The operand that is true when the operand `a` is false. Only a negation starts
   with `(not `, so two of them are none."
  [a]
  (if (str/starts-with? a "(not ")
    (subs a 5 (dec (count a)))
    (str "(not " a ")")))

(defn- equal
  "A bool is not compared with a literal: it is the answer, or its negation."
  [a b]
  (case a
    "True" b
    "False" (negated b)
    (case b
      "True" a
      "False" (negated a)
      (infix "==" a b))))

(def dialect
  "How Python spells the operators of `hive-domain.emit.web.expr`."
  {:int str
   :bool {true "True" false "False"}
   :enum member-path
   :read (fn [root field] (str (name root) "." (field-name field)))
   :arith (fn [op a b] (infix (name op) a b))
   :negate (fn [a] (str "(-" a ")"))
   :extremum (fn [which texts] (apply call (name which) texts))
   :compare (fn [op a b] (if (= := op) (equal a b) (infix (name op) a b)))
   :all (partial joined " and ")
   :any (partial joined " or ")
   :not negated
   :if (fn [c a b] (str "(" a " if " c " else " b ")"))})

(def target
  "The Python target of `hive-domain.emit.web.plan/machine-plan`."
  {:dialect dialect
   :value-name spelling/snake
   :reserved spelling/reserved})

(def oldest-python
  "The first version the text runs on: `dataclass` takes `slots` and `kw_only`, and
   classes are joined with `|`, from there on."
  "3.10")

(def nesting-limit
  "Most brackets inside one another that Python reads, in every version from
   `oldest-python` to 3.15."
  200)

(defn- bare
  "The operand `text` where nothing stands beside it. One that starts with a
   bracket ends with its pair."
  [text]
  (if (str/starts-with? text "(") (subs text 1 (dec (count text))) text))

(defn- failing
  "The condition that the operand `text` is false."
  [text]
  (bare (negated text)))

(defn- brackets
  "How deep the brackets of `text` stand inside one another."
  [text]
  (reduce max 0 (reductions + (keep {\( 1 \) -1} text))))

(defn nesting
  "How deep the brackets of the expressions of `plan` stand inside one another in
   the text."
  [{:keys [transitions invariants]}]
  (reduce max 0 (concat (map (comp brackets failing :text) (mapcat :checks transitions))
                        (map (comp inc brackets bare :text) (mapcat :updates transitions))
                        (map (comp brackets bare :text) invariants))))

;; --- blocks ------------------------------------------------------------------

(defn- indented [text]
  (names/lines (map #(if (str/blank? %) % (str "    " %)) (str/split-lines text))))

(defn- block [head & parts]
  (names/lines (cons (str head ":") (map indented parts))))

(defn- docstring [& text-lines]
  (str "\"\"\""
       (names/lines (map spelling/escaped text-lines))
       (when (next text-lines) "\n")
       "\"\"\""))

(defn- function [signature doc & body]
  (apply block (str "def " signature) (docstring doc) body))

(defn- when-returning [condition answer]
  (block (str "if " condition) (str "return " answer)))

(defn- unless-none
  "Return `answer` when `expression`, bound to `local`, is not None."
  [local expression answer]
  (names/lines [(str local " = " expression)
                (when-returning (str local " is not None") answer)]))

(defn- data-class [type-name doc & fields]
  (block (str "@dataclass(frozen=True, slots=True)\nclass " type-name)
         (docstring doc) "" (names/lines fields)))

;; --- the module --------------------------------------------------------------

(defn exported-names
  "The names `__all__` of the module of `plan` lists, sorted."
  [{:keys [records enums transitions invariants]}]
  (sort (concat ["INITIAL" "Invalid" "Ok" "Problem" "Refusal" "Refused" "Step" "step"]
                (mapcat (juxt :type-name :validate-name) records)
                (map :enum-name enums)
                (mapcat (juxt :name :refusal-name :enabled-name) transitions)
                (map :name invariants))))

(defn- transition-line [{:keys [id name input-record]}]
  (str "  " (names/keyword-text id) "  " name "(state, input: " (:type-name input-record) ")"))

(defn- module-doc
  [{:keys [machine state-record transitions invariants]} {:keys [header plan-hash]}]
  (concat
   [(str "Machine " (names/keyword-text machine) " of " (names/keyword-text (:domain-id header)) " "
         (:domain-version header) " as pure functions over frozen records.")
    ""
    "Generated by hive-domain.emit.web.python. DO NOT EDIT."
    (str "Python " oldest-python " or later.")
    ""
    "INITIAL is the initial state."
    ""
    "step(transition, state, input) takes one step and answers data; a refused step"
    "is never an exception:"
    "  Ok(next)                the state after the step"
    "  Refused(refusal)        the first guard conjunct that is false"
    "  Invalid(part, problem)  part is transition, state, input or next"
    "The transitions, each also a function with the same answer:"]
   (map transition-line transitions)
   ["For a transition t, t_refusal answers the Refusal or None, and t_enabled a bool,"
    "False for a state or an input outside its type. t_refusal and the invariants"
    "expect values of their types."
    ""
    (str (:validate-name state-record) " and its siblings answer None for a value of the type, else")
    "the first Problem, so None is the good answer. A type is exact: neither True nor"
    "1.0 is an int, an int has the limits stated at its class, and the text of an enum"
    "member is not the member."
    ""
    "R.from_wire(data) reads a dict whose keys are the model's own names, as JSON"
    "carries it, and answers the record R or a Problem. to_wire() is that dict."
    "Nothing is filled in or dropped, so a record written by another version is"
    "refused by name."]
   (when (seq invariants)
     ["" "Invariants, each a predicate of a state:" (str "  " (str/join ", " (map :name invariants)))])
   [""
    (str "The model exports " (:count header) " cases, every reachable state of the check scope with")
    "every input tried there. The emitter writes this file only after its text"
    "answered each of them, and a sample from outside the check scope."
    (str "plan-hash " plan-hash)
    (str "case-table hash " (:spec-hash header))]))

(defn- head-section [plan claims]
  [(names/lines
    [(apply docstring (module-doc plan claims))
     ""
     "from __future__ import annotations"
     ""
     "from collections.abc import Callable"
     "from dataclasses import dataclass"
     "from enum import Enum"
     "from typing import Any, Literal"
     ""
     "__all__ = ["
     (names/lines (map #(str "    " (names/string-literal %) ",") (exported-names plan)))
     "]"])])

;; --- types -------------------------------------------------------------------

(defn- enum-text [enum-name doc values]
  (apply block (str "class " enum-name "(Enum)") (docstring doc) ""
         (map #(str (spelling/constant %) " = " (id-text %)) values)))

(defn- enums-section [{:keys [enums]}]
  (map (fn [{:keys [enum-id enum-name members]}]
         (enum-text enum-name (str "The enum " (names/keyword-text enum-id) ".")
                    (map :member members)))
       enums))

(defn- refusals-section [{:keys [refusals]}]
  [(enum-text "Refusal" "Why a step is refused." (map :refusal refusals))])

(def ^:private problems
  ["not-a-record" "not-a-map" "missing-field" "unknown-fields" "out-of-type"
   "unknown-transition"])

(defn- problem-section [_plan]
  [(data-class
    "Problem" "The first reason a value is not of its type."
    "problem: Literal["
    (names/lines (map #(str "    " (names/string-literal %) ",") problems))
    "]"
    "field: str | None = None"
    "extra: tuple[Any, ...] = ()")])

(defn- annotation [{:keys [kind enum-name]}]
  (case kind :int "int" :bool "bool" :enum enum-name))

(defn- to-wire-entry [{:keys [key kind] :as field}]
  (str (id-text key) ": self." (field-name field) (when (= :enum kind) ".value")))

(defn- to-wire-text [{:keys [fields]}]
  (function "to_wire(self) -> dict[str, int | bool | str]"
            "The record as a dict keyed by the model's own names."
            (str "return {" (str/join ", " (map to-wire-entry fields)) "}")))

(defn- from-wire-value [{:keys [key kind enum-name]}]
  (let [entry (str "entries[" (id-text key) "]")]
    (if (= :enum kind) (call "_member" enum-name entry) entry)))

(defn- constructed
  "The text that makes a `record`, each field of it from `text-of`."
  [{:keys [type-name fields]} text-of]
  (apply call type-name (map #(str (field-name %) "=" (text-of %)) fields)))

(defn- from-wire-text [{:keys [type-name validate-name fields] :as record}]
  (names/lines
   ["@staticmethod"
    (function
     (str "from_wire(data: object) -> " type-name " | Problem")
     (str "The " type-name " a dict keyed by the model's own names holds.")
     (str "entries = _entries(data, " (tuple-text (map (comp id-text :key) fields)) ")")
     (when-returning "isinstance(entries, Problem)" "entries")
     (str "value = " (constructed record from-wire-value))
     (str "return " validate-name "(value) or value"))]))

(defn- limits-text
  "What the docstring of a record says of its integers: the limits of each."
  [{:keys [type-id fields]}]
  (let [limits (for [{:keys [kind min max] :as field} fields :when (= :int kind)]
                 (str (field-name field) " from " min " to " max))]
    (str "The record " (names/keyword-text type-id)
         (when (seq limits) (str ": " (str/join ", " limits))) ".")))

(defn- record-text [{:keys [type-name fields] :as record}]
  (apply block (str "@dataclass(frozen=True, slots=True, kw_only=True)\nclass " type-name)
         (docstring (limits-text record))
         (concat (when (seq fields)
                   ["" (names/lines (map #(str (field-name %) ": " (annotation %)) fields))])
                 ["" (to-wire-text record) "" (from-wire-text record)])))

(defn- records-section [{:keys [records]}]
  (map record-text records))

(defn- answers-section [{:keys [state-record]}]
  [(data-class "Ok" "The step was taken." (str "next: " (:type-name state-record)))
   (data-class "Refused" "The guard does not hold." "refusal: Refusal")
   (data-class "Invalid" "A value outside its type, or no such transition."
               "part: Literal[\"transition\", \"state\", \"input\", \"next\"]"
               "problem: Problem")
   "Step = Ok | Refused | Invalid"])

(defn- initial-section [{:keys [state-record initial]}]
  [(str "INITIAL = "
        (constructed state-record #(expr/value-text dialect % (get initial (:key %)))))])

;; --- validation --------------------------------------------------------------

(def ^:private entries-text
  (function
   "_entries(data: object, names: tuple[str, ...]) -> dict[Any, Any] | Problem"
   "The dict data when its keys are exactly names, else its first problem."
   (when-returning "not isinstance(data, dict)" "Problem(\"not-a-map\")")
   (block "for name in names"
          (when-returning "name not in data" "Problem(\"missing-field\", name)"))
   "extra = tuple(key for key in data if key not in names)"
   "return Problem(\"unknown-fields\", None, extra) if extra else data"))

(def ^:private member-text
  (function
   "_member(enum: type[Enum], text: object) -> Any"
   "The member of enum whose value is text, or None."
   (block "for member in enum"
          (when-returning "member.value == text" "member"))
   "return None"))

(defn- outside-text
  "The condition that the attribute of `field` is outside its type."
  [{:keys [kind min max enum-name] :as field}]
  (let [value (str "value." (field-name field))]
    (str "type(" value ") is not "
         (case kind
           :int (str "int or not " min " <= " value " <= " max)
           :bool "bool"
           :enum enum-name))))

(defn- validate-text [{:keys [type-name validate-name fields]}]
  (apply function
         (str validate-name "(value: object) -> Problem | None")
         (str "None when value is a " type-name " of the model, else its first problem.")
         (concat [(when-returning (str "type(value) is not " type-name) "Problem(\"not-a-record\")")]
                 (map #(when-returning (outside-text %)
                         (call "Problem" "\"out-of-type\"" (id-text (:key %))))
                      fields)
                 ["return None"])))

(defn- validation-section [{:keys [records enums]}]
  (concat [entries-text] (when (seq enums) [member-text]) (map validate-text records)))

;; --- transitions and invariants ----------------------------------------------

(defn- parameters [state-record input-record]
  (str "(state: " (:type-name state-record) ", input: " (:type-name input-record) ")"))

(defn- refusal-text [state-record {:keys [id refusal-name input-record checks]}]
  (apply function
         (str refusal-name (parameters state-record input-record) " -> Refusal | None")
         (str "The first refusal of " (names/keyword-text id) ", or None when its guard holds.")
         (concat (map (fn [{:keys [refusal text]}]
                        (when-returning (failing text) (refusal-path refusal)))
                      checks)
                 ["return None"])))

(defn- enabled-text
  "True only for values of the types: a guard that does not read the input would
   hold for a missing one, and one that reads it would raise."
  [state-record {:keys [id refusal-name enabled-name input-record]}]
  (function (str enabled-name (parameters state-record input-record) " -> bool")
            (str "True when the guard of " (names/keyword-text id)
                 " holds. False for a value outside its type.")
            "return ("
            (names/lines
             (map #(str "    " %)
                  [(str (:validate-name state-record) "(state) is None")
                   (str "and " (:validate-name input-record) "(input) is None")
                   (str "and " refusal-name "(state, input) is None")]))
            ")"))

(defn- after-text
  "The state the updates of a transition make from `state`."
  [state-record updates]
  (let [texts (into {} (map (juxt (comp :key :field) (comp bare :text))) updates)]
    (if (seq updates)
      (constructed state-record #(get texts (:key %) (str "state." (field-name %))))
      "state")))

(defn- transition-text [state-record {:keys [id name refusal-name input-record updates]}]
  (let [validate-state (:validate-name state-record)]
    (function
     (str name (parameters state-record input-record) " -> Step")
     (str "Takes the step " (names/keyword-text id) "; answers as step does.")
     (unless-none "problem" (str validate-state "(state)") "Invalid(\"state\", problem)")
     (unless-none "problem" (str (:validate-name input-record) "(input)")
                  "Invalid(\"input\", problem)")
     (unless-none "refusal" (str refusal-name "(state, input)") "Refused(refusal)")
     (str "after = " (after-text state-record updates))
     (unless-none "problem" (str validate-state "(after)") "Invalid(\"next\", problem)")
     "return Ok(after)")))

(defn- transitions-section [{:keys [state-record transitions]}]
  (mapcat (juxt (partial refusal-text state-record)
                (partial enabled-text state-record)
                (partial transition-text state-record))
          transitions))

(defn- input-type
  "The annotation of the input `step` takes: every input record, or object when
   no transition takes one."
  [transitions]
  (if-let [inputs (seq (distinct (map (comp :type-name :input-record) transitions)))]
    (str/join " | " inputs)
    "object"))

(defn- step-section [{:keys [state-record transitions]}]
  (let [state-type (:type-name state-record)]
    [(names/lines
      [(str "_TRANSITIONS: dict[str, Callable[[" state-type ", Any], Step]] = {")
       (names/lines (map #(str "    " (id-text (:id %)) ": " (:name %) ",") transitions))
       "}"])
     (function
      (str "step(transition: str, state: " state-type ", input: " (input-type transitions) ") -> Step")
      "Takes the step the transition names. The answers are stated in the module."
      "take = _TRANSITIONS.get(transition) if isinstance(transition, str) else None"
      (when-returning "take is None" "Invalid(\"transition\", Problem(\"unknown-transition\"))")
      "return take(state, input)")]))

(defn- invariants-section [{:keys [state-record invariants]}]
  (map (fn [{:keys [id name text]}]
         (function (str name "(state: " (:type-name state-record) ") -> bool")
                   (str "The invariant " (names/keyword-text id) ".")
                   (str "return " (bare text))))
       invariants))

(defn core-text
  "The whole module of `plan`. `claims` is `{:header the header of the exported
   cases, :plan-hash text}`."
  [plan claims]
  (names/sections
   "\n\n\n"
   (map str/trimr
        (concat (head-section plan claims)
                (mapcat #(% plan) [enums-section refusals-section problem-section
                                   records-section answers-section validation-section
                                   initial-section transitions-section step-section
                                   invariants-section])))))
