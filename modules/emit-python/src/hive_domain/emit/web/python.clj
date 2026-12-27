(ns hive-domain.emit.web.python
  "Emitter :python/core: one compiled DomainSpec machine as a Python module that
   imports the standard library only, for a worker or an agent that runs the same
   rules as the server. Python 3.10 or later.

   The generated module works over frozen slotted dataclasses, made by keyword,
   and enums whose value is the model's own name. It declares:

     INITIAL                  the initial state
     step(id, state, input)   one step of the transition `id`, a string such as
                              \"counter/bump\", as data:
                                Ok(next)
                                Refused(refusal)
                                Invalid(part, problem)
                              part is \"transition\", \"state\", \"input\" or \"next\".
                              A refused step is never an exception.
     t(state, input)          the same answer, for the transition t
     t_refusal(state, input)  the first false guard conjunct's Refusal, or None
     t_enabled(state, input)  True when the guard holds
     validate_r(value)        None for a value of the record type r, else its
                              first Problem: None is the good answer
     invariant_i(state)       one predicate per invariant
     R.from_wire(data)        the record a dict keyed by the model's own names
                              holds, as JSON carries it, or a Problem
     r.to_wire()              that dict

   `t_refusal`, `t_enabled`, `invariant_i` and `to_wire` expect values of their
   types; `step` and `t` check them first. The answers and the problems are those
   of `hive-domain.emit.web.cljc`, a keyword as its text without the colon, with
   one more: \"not-a-record\", for a value that is no instance of the class. A
   Problem names a field by the model's own name, and holds the names alone of
   unknown fields. A guard with no refusal table refuses as
   `hive-domain.emit.web.plan/unnamed-refusal`.

   Types are exact. Python holds True == 1 == 1.0, so `validate_r` refuses a
   bool or a float where an int is due, and an int where a bool is. The text of
   an enum member is not the member.

   Names are `hive-domain.emit.web.python.spelling/snake` of the name part of an
   id, and `constant` for the members of an enum. A transition may not be named
   `step`, a Python keyword or a builtin the text reads."
  (:require [clojure.string :as str]
            [hive-domain.emit.web :as web]
            [hive-domain.emit.web.names :as names]
            [hive-domain.emit.web.port :as port]
            [hive-domain.emit.web.python.gate :as gate]
            [hive-domain.emit.web.python.source :as source]
            [hive-domain.emit.web.python.spelling :as spelling]
            [hive-domain.fs :as fs]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- package-name?
  "True when `segment` is a lower snake case name and no Python keyword."
  [segment]
  (and (= segment (spelling/snake segment) (str/lower-case segment))
       (not (contains? spelling/keywords segment))))

(defn- require-module!
  "`module` is a symbol of two or more names, such as `demo.counter`: a file at
   the source root could hide a module of the standard library."
  [module]
  (let [segments (when (simple-symbol? module) (str/split (name module) #"\." -1))]
    (when-not (and (next segments) (every? package-name? segments))
      (port/refuse! :python/core :python/invalid-module {:module module}))))

(defn- require-distinct-members!
  "Upper case can make one name of two members the plan holds apart."
  [{:keys [machine enums refusals]}]
  (doseq [[enum-name members] (cons ["Refusal" (map :refusal refusals)]
                                    (map (juxt :enum-name #(map :member (:members %))) enums))]
    (when-let [twins (seq (names/collisions (map spelling/constant members)))]
      (port/refuse! :python/core :python/member-collision
                    {:machine machine :enum enum-name :names (vec twins)}))))

(defn- require-parsable!
  "Python gives up on brackets nested past `source/nesting-limit`."
  [{:keys [machine] :as plan}]
  (let [depth (source/nesting plan)]
    (when (< source/nesting-limit depth)
      (port/refuse! :python/core :python/nested-too-deep
                    {:machine machine :depth depth :limit source/nesting-limit}))))

(def emitter
  "The `ICoreEmitter` of Python. Its one text is `:python`."
  (reify port/ICoreEmitter
    (emitter-id [_] :python/core)
    (target [_] source/target)
    (described [_ options]
      (require-module! (:module options))
      (select-keys options [:module]))
    (texts [_ plan claims _options]
      (require-distinct-members! plan)
      (require-parsable! plan)
      {:python (source/core-text plan claims)})
    (files [_ texts {:keys [module]}]
      {(str (fs/namespace-path module) ".py") (:python texts)})
    (gate! [_ built]
      (gate/check! built))))

(defn render
  "The Python core of machine `machine-id` of `compiled`, as
   `hive-domain.emit.web/render` answers it. `opts`: `:module` (required, a symbol
   of two or more lower snake case names) and what every language takes. Nothing
   is run: the gate is in `emit!`."
  [compiled machine-id opts]
  (web/render emitter compiled machine-id opts))

(defn emit!
  "Render, replay every exported case, drawn cases outside the check scope and
   steps out of the state type with python3, and only then write the file under
   the source root `dir`. Answers as `hive-domain.emit.web/emit!`, with
   `:gate {:host :python :version text :cases n :drawn n :exits n :checks n}`."
  [compiled machine-id opts dir]
  (web/emit! emitter compiled machine-id (assoc opts :dir dir)))
