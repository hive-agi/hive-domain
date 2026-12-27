(ns hive-domain.emit.web.elm
  "Emitter :elm/core: one compiled DomainSpec machine as an Elm module that imports
   nothing, for a frontend that runs the same rules as the server. Elm 0.19.

   Every record type R of the machine is a type of its own around a plain record,
   and an enum a custom type. The generated module declares:

     initial                  the initial state
     step                     Transition -> State -> Step, over all transitions
     t                        Input -> State -> Step, for the transition t
     tRefusal                 Input -> State -> Maybe Refusal, the first false
                              guard conjunct
     tEnabled                 Input -> State -> Bool
     validateR                RFields -> Result Problem R, the checked constructor
     rFields                  R -> RFields
     invariantI               State -> Bool, one for each invariant
     eToString eFromString    an enum value and the model's own name
     refusalToString          the same for a refusal

   `Step` is `Result Stop State`, and a `Stop` is `Refused refusal`, or `Invalid
   problem` when the update leaves the type of the state. The exported cases have
   none of the second kind, but a state no step reaches is a State too, so the
   answer needs a place for it. The state comes last, so steps chain with
   `Result.andThen`.

   A record with an Int is opaque: its bounds, and that it is whole, are checked by
   `validateR`, since an Int of Elm can hold a fraction, NaN and Infinity. A record
   with none shows its constructor, because the compiler already refuses every
   wrong value of it. So no function of the module meets a value outside its type,
   which the other cores have to answer.

   -0 is 0: Elm's `==` and `String.fromInt` read it so, and the gate does.

   Names are upper and lower camel case of the name part of an id. A transition may
   not be named `step`, `main`, an Elm keyword or a function of Basics the text
   reads, the module not like one of elm/core, elm/json, elm/html or elm/browser,
   and a machine without a transition is refused."
  (:require [clojure.string :as str]
            [hive-domain.emit.web :as web]
            [hive-domain.emit.web.elm.gate :as gate]
            [hive-domain.emit.web.elm.source :as source]
            [hive-domain.emit.web.names :as names]
            [hive-domain.emit.web.port :as port]
            [hive-domain.fs :as fs]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private package-modules
  "The modules of elm/core, elm/json, elm/html, elm/browser and what these bring.
   Elm refuses to import a module that a package and the application both have."
  #{"Array" "Basics" "Bitwise" "Char" "Debug" "Dict" "List" "Maybe" "Platform"
    "Platform.Cmd" "Platform.Sub" "Process" "Result" "Set" "String" "Task" "Tuple"
    "Json.Decode" "Json.Encode"
    "Html" "Html.Attributes" "Html.Events" "Html.Keyed" "Html.Lazy" "VirtualDom"
    "Browser" "Browser.Dom" "Browser.Events" "Browser.Navigation"
    "Time" "Url" "Url.Builder" "Url.Parser" "Url.Parser.Query"})

(defn- require-module!
  "`module` is a symbol of upper camel case names, such as `Demo.Counter`."
  [module]
  (let [segments (when (simple-symbol? module)
                   (map #(apply str %) (take-nth 2 (partition-by #{\.} (name module)))))]
    (when-not (and (seq segments)
                   (= (name module) (str/join "." segments))
                   (every? #(= % (names/pascal %)) segments))
      (port/refuse! :elm/core :elm/invalid-module {:module module}))
    (when (contains? package-modules (name module))
      (port/refuse! :elm/core :elm/module-taken {:module module}))))

(defn- require-transitions!
  "The type Transition has a variant for each, and Elm has no type without one."
  [{:keys [machine transitions]}]
  (when (empty? transitions)
    (port/refuse! :elm/core :elm/no-transitions {:machine machine})))

(defn- require-distinct-names!
  "The text declares names the plan does not know, such as `stateFields`."
  [plan]
  (doseq [[space declared] [[:types (source/declared-types plan)]
                            [:values (source/declared-values plan)]]]
    (when-let [twins (seq (names/collisions declared))]
      (port/refuse! :elm/core :elm/name-collision
                    {:machine (:machine plan) :space space :names (vec twins)}))))

(def emitter
  "The `ICoreEmitter` of Elm. Its one text is `:elm`."
  (reify port/ICoreEmitter
    (emitter-id [_] :elm/core)
    (target [_] source/target)
    (described [_ options]
      (require-module! (:module options))
      (select-keys options [:module]))
    (texts [_ plan claims options]
      (require-transitions! plan)
      (require-distinct-names! plan)
      {:elm (source/core-text (name (:module options)) plan claims)})
    (files [_ texts options]
      {(str (fs/namespace-path (:module options)) ".elm") (:elm texts)})
    (gate! [_ built]
      (gate/check! built))))

(defn render
  "The Elm core of machine `machine-id` of `compiled`, as
   `hive-domain.emit.web/render` answers it. `opts`: `:module` (required, a symbol
   of upper camel case names) and what every language takes. Nothing is run: the
   gate is in `emit!`."
  [compiled machine-id opts]
  (web/render emitter compiled machine-id opts))

(defn emit!
  "Render, compile with elm, replay every exported case and every kind of value
   outside a type in node, and only then write the file under the source directory
   `dir`. Answers as `hive-domain.emit.web/emit!`, with `:gate {:host :elm :version
   text :node text :cases n :checks n}`."
  [compiled machine-id opts dir]
  (web/emit! emitter compiled machine-id (assoc opts :dir dir)))
