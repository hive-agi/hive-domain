(ns hive-domain.emit.web.elm.source
  "The text of a generated Elm core, from a plan of `hive-domain.emit.web.plan`
   for `target`. Pure: no section reads the machine.

   A private name of the text ends with an underscore, which no name of the plan
   does, so no transition or field hides one."
  (:require [clojure.string :as str]
            [hive-domain.emit.web.elm.form :refer [bracketed branches conditions custom-type doc
                                                   function indented record-literal]]
            [hive-domain.emit.web.expr :as expr]
            [hive-domain.emit.web.names :as names]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; --- names -------------------------------------------------------------------

(defn fields-type
  "The alias of the plain record inside `record`: `StateFields`."
  [record]
  (names/pascal (:type-id record) "fields"))

(defn fields-name
  "The function that answers the plain record inside `record`: `stateFields`."
  [record]
  (names/camel (:type-id record) "fields"))

(defn to-string-name
  "The function that spells a value of the enum type `enum-id`: `statusToString`."
  [enum-id]
  (names/camel enum-id "toString"))

(defn from-string-name
  "The function that reads a value of the enum type `enum-id`: `statusFromString`."
  [enum-id]
  (names/camel enum-id "fromString"))

(defn transition-constructor
  "The value of the type Transition that stands for the transition `id`:
   `TransitionBump`."
  [id]
  (names/pascal "transition" id))

(defn id-text
  "The Elm string that stands for the keyword `k`: `\"counter/bump\"`."
  [k]
  (names/string-literal (names/keyword-text k)))

(defn- checked?
  "True when the Elm type of `record` holds values the model does not: an Int
   outside its bounds."
  [{:keys [fields]}]
  (boolean (some #(= :int (:kind %)) fields)))

(def refusal-to-string
  "The function that spells a refusal."
  (to-string-name :refusal))

;; --- the target --------------------------------------------------------------

(defn- parens [& parts]
  (str "(" (str/join " " parts) ")"))

(defn- joined [operator]
  (fn [texts] (parens (str/join (str " " operator " ") texts))))

(def dialect
  "How Elm spells the operators of `hive-domain.emit.web.expr`."
  {:int (fn [n] (if (neg? n) (parens n) (str n)))
   :bool {true "True" false "False"}
   :enum names/member-constructor
   :read (fn [root field] (str (name root) "." (:name field)))
   :arith (fn [op a b] (parens a (name op) b))
   :negate (fn [a] (parens "negate" a))
   :extremum (fn [which texts] (reduce (partial parens (name which)) texts))
   :compare (fn [op a b] (parens a (if (= := op) "==" (name op)) b))
   :all (joined "&&")
   :any (joined "||")
   :not (fn [a] (parens "not" a))
   :if (fn [c a b] (parens "if" c "then" a "else" b))})

(def ^:private keywords
  #{"as" "case" "else" "exposing" "if" "import" "in" "let" "module" "of" "port" "then"
    "type" "where"})

(def target
  "The Elm target of `hive-domain.emit.web.plan/machine-plan`. Reserved are, as
   `:values`, the keywords, the functions of Basics the text calls, `step`, `main`,
   which Elm takes for a program, and the parameters `state` and `input`, since Elm
   refuses a parameter that hides a top-level value; as `:types`, the types and constructors the text reads, which
   Elm would let a module declare again, and those of its answers; as `:fields`, the
   keywords alone."
  {:dialect dialect
   :value-name names/camel
   :reserved {:values (into keywords ["floor" "input" "main" "max" "min" "negate" "never" "not"
                                      "state" "step" "toFloat"])
              :types #{"Bool" "Int" "List" "Maybe" "Never" "Result" "String"
                       "Err" "False" "Just" "Nothing" "Ok" "True"
                       "Invalid" "OutOfType" "Problem" "Refused" "Stop" "Transition"}
              :fields keywords}})

;; --- what the module declares ------------------------------------------------

(defn declared-values
  "Every value the module of `plan` declares."
  [{:keys [records enums transitions invariants]}]
  (concat ["initial" "step" refusal-to-string]
          (mapcat (juxt :validate-name fields-name) records)
          (mapcat (comp (juxt to-string-name from-string-name) :enum-id) enums)
          (mapcat (juxt :name :refusal-name :enabled-name) transitions)
          (map :name invariants)))

(defn declared-types
  "Every type the module of `plan` declares, and every constructor whose name is
   not its type's."
  [{:keys [records enums refusals transitions]}]
  (concat ["Invalid" "OutOfType" "Problem" "Refusal" "Refused" "Step" "Stop" "Transition"]
          (mapcat (juxt :type-name fields-type) records)
          (map :enum-name enums)
          (map :constructor (mapcat :members enums))
          (map :constructor refusals)
          (map (comp transition-constructor :id) transitions)))

(defn- open-type [type-name]
  (str type-name "(..)"))

(defn exposed
  "The entries of the exposing list of `plan`, sorted. A record that can only hold
   values of the model shows its constructor; the others are opaque."
  [{:keys [records enums refusals] :as plan}]
  (sort (concat (declared-values plan)
                ["Problem(..)" "Step" "Stop(..)" "Transition(..)"]
                [(cond-> "Refusal" (seq refusals) open-type)]
                (map (comp open-type :enum-name) enums)
                (map fields-type records)
                (map #(cond-> (:type-name %) (not (checked? %)) open-type) records))))

;; --- blocks ------------------------------------------------------------------

;; --- the head ----------------------------------------------------------------

(defn- module-doc
  [{:keys [machine state-record transitions invariants]} {:keys [header plan-hash]}]
  (let [state-type (:type-name state-record)]
    (concat
     [(str "Machine " (names/keyword-text machine) " of " (names/keyword-text (:domain-id header)) " "
           (:domain-version header) " as pure functions over checked records.")
      ""
      "Generated by hive-domain.emit.web.elm. DO NOT EDIT."
      ""
      (str "`initial` is the initial state. `step` takes one step from a " state-type " and answers:")
      ""
      "  - `Ok next`, the state after the step"
      "  - `Err (Refused refusal)`, the first guard conjunct that is false"
      "  - `Err (Invalid problem)`, the update left the type of the state"
      ""
      "The transitions, each also a function with the same answer:"
      ""]
     (map (fn [{:keys [id name input-record]}]
            (str "  - `" name " : " (:type-name input-record) " -> " state-type " -> Step`, "
                 (names/keyword-text id)))
          transitions)
     [""
      "The state comes last, so steps chain with `Result.andThen`. For a transition t,"
      "`tRefusal` answers the refusal or `Nothing`, and `tEnabled` a `Bool`."
      ""
      (str "`" (:validate-name state-record) "` and its siblings make a record of the model from a plain one,")
      (str "and `" (fields-name state-record) "` and its siblings answer the plain one. An `Int` of Elm can")
      "hold a fraction, NaN or Infinity; none of them is taken."]
     (when (seq invariants)
       ["" "The invariants, each a predicate of a state:" ""
        (str "  - " (str/join ", " (map #(str "`" (:name %) "`") invariants)))])
     [""
      (str "The model exports " (:count header) " cases, every reachable state of the check scope with")
      "every input tried there. The emitter writes this file only after its compiled"
      "text answered each of them."
      ""
      (str "plan-hash " plan-hash)
      (str "case-table hash " (:spec-hash header))])))

(defn- head-section [module plan claims]
  [(names/lines
    [(str "module " module " exposing")
     (indented (bracketed "(" ")" "," (exposed plan)))
     ""
     (apply doc (module-doc plan claims))])])

;; --- types -------------------------------------------------------------------

(defn- to-string-text [fn-name type-name entries]
  (function (doc (str "The model's own name of a " type-name "."))
            [fn-name (str type-name " -> String") "value_"]
            (branches "value_" (for [[constructor id] entries] [constructor (id-text id)]))))

(defn- from-string-text [{:keys [enum-id enum-name members]}]
  (function (doc (str "The " enum-name " of the model's own name, spelled exactly."))
            [(from-string-name enum-id) (str "String -> Maybe " enum-name) "text_"]
            (branches "text_"
                      (concat (for [{:keys [member constructor]} members]
                                [(id-text member) (str "Just " constructor)])
                              [["_" "Nothing"]]))))

(defn- enum-texts [{:keys [enum-id enum-name members] :as enum}]
  [(names/lines [(doc (str "A " (names/keyword-text enum-id) "."))
                 (custom-type enum-name (map :constructor members))])
   (to-string-text (to-string-name enum-id) enum-name (map (juxt :constructor :member) members))
   (from-string-text enum)])

(defn- enums-section [{:keys [enums]}]
  (mapcat enum-texts enums))

(defn- refusals-section
  "A type of no value when no guard can refuse: Elm has no empty custom type."
  [{:keys [refusals]}]
  (if (seq refusals)
    [(names/lines [(doc "Why a step is refused.") (custom-type "Refusal" (map :constructor refusals))])
     (to-string-text refusal-to-string "Refusal" (map (juxt :constructor :refusal) refusals))]
    [(names/lines [(doc "No step of this machine is refused.") (custom-type "Refusal" ["Refusal Never"])])
     (function (doc "The model's own name of a Refusal.")
               [refusal-to-string "Refusal -> String" "(Refusal never_)"] "never never_")]))

(defn- answers-section [{:keys [state-record transitions]}]
  [(names/lines [(doc "The first field, by the model's own name, whose value is outside its type.")
                 (custom-type "Problem" ["OutOfType String"])])
   (names/lines [(doc "Why there is no next state.")
                 (custom-type "Stop" ["Refused Refusal" "Invalid Problem"])])
   (names/lines [(doc "The answer of a step.")
                 (str "type alias Step =\n" (indented (str "Result Stop " (:type-name state-record))))])
   (names/lines [(doc "A transition with its input.")
                 (custom-type "Transition"
                              (map (fn [{:keys [id input-record]}]
                                     (str (transition-constructor id) " " (:type-name input-record)))
                                   transitions))])])

;; --- records -----------------------------------------------------------------

(def ^:private within-text
  "An Int holds a fraction after `2 ^ -1` and NaN after `round (0 / 0)`. The range
   is asked first: Elm compiles `n == 0` to `!n`, which holds for NaN."
  (function "{- A whole number from low_ to high_: an Int can hold a fraction and NaN. -}"
            ["within_" "Int -> Int -> Int -> Bool" "low_" "high_" "n_"]
            "low_ <= n_ && n_ <= high_ && floor (toFloat n_) == n_"))

(defn- annotation [{:keys [kind enum-name]}]
  (case kind :int "Int" :bool "Bool" :enum enum-name))

(defn- limit-lines
  "What the type Int does not say: the limits of each integer of `fields`."
  [fields]
  (when-let [integers (seq (filter #(= :int (:kind %)) fields))]
    (cons "" (for [{:keys [name min max]} integers]
               (str "  - `" name "` is from " min " to " max)))))

(defn- fields-alias [{:keys [fields type-id] :as record}]
  (names/lines
   [(apply doc (str "The fields of a " (names/keyword-text type-id) ".") (limit-lines fields))
    (str "type alias " (fields-type record) " =")
    (indented (bracketed "{" "}" "," (map #(str (:name %) " : " (annotation %)) fields)))]))

(defn- record-type [{:keys [type-id type-name] :as record}]
  (names/lines
   [(if (checked? record)
      (doc (str "A " (names/keyword-text type-id) ", made by `" (:validate-name record) "` alone."))
      (doc (str "A " (names/keyword-text type-id) ". Its fields can hold no wrong value.")))
    (custom-type type-name [(str type-name " " (fields-type record))])]))

(defn- fields-text [{:keys [type-name] :as record}]
  (function (doc (str "The fields of a " type-name "."))
            [(fields-name record) (str type-name " -> " (fields-type record))
             (parens type-name "fields_")]
            "fields_"))

(defn- int-limit [n]
  ((:int dialect) n))

(defn- validate-text [{:keys [type-name validate-name fields] :as record}]
  (function (doc (str "The " type-name " of these fields, or the first problem."))
            [validate-name (str (fields-type record) " -> Result Problem " type-name) "fields_"]
            (conditions
             (for [{:keys [kind key name min max]} fields :when (= :int kind)]
               [(str "not " (parens "within_" (int-limit min) (int-limit max) (str "fields_." name)))
                (str "Err (OutOfType " (id-text key) ")")])
             (str "Ok " (parens type-name "fields_")))))

(defn- records-section [{:keys [records]}]
  (concat (mapcat (juxt record-type fields-alias fields-text validate-text) records)
          (when (some checked? records) [within-text])))

(defn- initial-section [{:keys [state-record initial]}]
  (let [{:keys [type-name fields]} state-record]
    [(function (doc "The initial state.") ["initial" type-name]
               (str type-name " "
                    (record-literal
                     (map (fn [{:keys [key name] :as field}]
                            [name (expr/value-text dialect field (get initial key))])
                          fields))))]))

;; --- transitions and invariants ----------------------------------------------

(defn- signature [{:keys [input-record]} state-record answer]
  (str/join " -> " [(:type-name input-record) (:type-name state-record) answer]))

(defn- reads?
  "True when one of the lowered expressions `texts` reads a field of `root`."
  [root texts]
  (boolean (some #(re-find (re-pattern (str "\\b" root "\\.")) %) texts)))

(defn- fields-pattern
  "The pattern of an argument of the type `record` whose fields `texts` read as
   `root`, or `_` when they read none."
  [record root texts]
  (if (reads? root texts) (parens (:type-name record) root) "_"))

(defn- refusal-text [state-record {:keys [id refusal-name input-record checks] :as transition}]
  (function (doc (str "The first refusal of " (names/keyword-text id) ", or Nothing when its guard holds."))
            [refusal-name (signature transition state-record "Maybe Refusal")
             (fields-pattern input-record "input" (map :text checks))
             (fields-pattern state-record "state" (map :text checks))]
            (conditions (for [{:keys [refusal text]} checks]
                          [(str "not " text) (str "Just " (names/refusal-constructor refusal))])
                        "Nothing")))

(defn- enabled-text [state-record {:keys [id refusal-name enabled-name] :as transition}]
  (function (doc (str "True when the guard of " (names/keyword-text id) " holds."))
            [enabled-name (signature transition state-record "Bool") "input_" "state_"]
            (str refusal-name " input_ state_ == Nothing")))

(defn- after-text
  "The answer of an enabled step. One that changes nothing is the state it was
   given, which is a checked one."
  [{:keys [validate-name]} updates]
  (if (seq updates)
    (str "Result.mapError Invalid (" validate-name " { state | "
         (str/join ", " (map (fn [{:keys [field text]}] (str (:name field) " = " text)) updates))
         " })")
    "Ok state_"))

(defn- as-pattern
  "The argument `whole` of the type `record`, its fields named `root` when `named?`."
  [record root whole named?]
  (if named? (parens (parens (:type-name record) root) "as" whole) whole))

(defn- transition-text
  [state-record {:keys [id name refusal-name input-record updates] :as transition}]
  (function (doc (str "Takes the step " (names/keyword-text id) "; answers as `step` does."))
            [name (signature transition state-record "Step")
             (as-pattern input-record "input" "input_" (reads? "input" (map :text updates)))
             (as-pattern state-record "state" "state_" (seq updates))]
            (branches (str refusal-name " input_ state_")
                      [["Just refusal_" "Err (Refused refusal_)"]
                       ["Nothing" (after-text state-record updates)]])))

(defn- transitions-section [{:keys [state-record transitions]}]
  (mapcat (juxt (partial refusal-text state-record)
                (partial enabled-text state-record)
                (partial transition-text state-record))
          transitions))

(defn- step-section [{:keys [state-record transitions]}]
  [(function (doc "Takes the step the transition names. The answers are stated in the module.")
             ["step" (str "Transition -> " (:type-name state-record) " -> Step")
              "transition_" "state_"]
             (branches "transition_"
                       (map (fn [{:keys [id name]}]
                              [(str (transition-constructor id) " input_") (str name " input_ state_")])
                            transitions)))])

(defn- invariants-section [{:keys [state-record invariants]}]
  (map (fn [{:keys [id name text]}]
         (function (doc (str "The invariant " (names/keyword-text id) "."))
                   [name (str (:type-name state-record) " -> Bool")
                    (fields-pattern state-record "state" [text])]
                   text))
       invariants))

(defn core-text
  "The whole module of `plan`, named `module`. `claims` is `{:header the header of
   the exported cases, :plan-hash text}`."
  [module plan claims]
  (names/sections
   "\n\n\n"
   (map str/trimr
        (concat (head-section module plan claims)
                (mapcat #(% plan) [enums-section refusals-section answers-section records-section
                                   initial-section step-section transitions-section
                                   invariants-section])))))
