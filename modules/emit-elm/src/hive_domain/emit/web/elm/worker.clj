(ns hive-domain.emit.web.elm.worker
  "The text of the Elm program that puts the rows of
   `hive-domain.emit.web.elm.replay` to a generated core: a `Platform.worker` that
   reads `[target, args]` pairs from its flags and sends the answers through one
   port.

   It has its own table of every enum member and refusal, so a wrong
   `statusToString` of the core cannot hide behind a wrong `statusFromString`. It
   makes a record of the model only through the core's checked constructor."
  (:require [clojure.string :as str]
            [hive-domain.emit.web.elm.source :as source]
            [hive-domain.emit.web.names :as names]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def module-name
  "Its last character keeps it apart from every module an emitter may name."
  "ReplayGate_")

(defn target
  "The name of a row's target, as the program and the rows spell it."
  [kind & [id]]
  (cond-> (name kind)
    id (str " " (if (keyword? id) (names/keyword-text id) id))))

(defn- core [declared]
  (str "Core." declared))

(defn- lines [& texts] (names/lines (flatten texts)))

(def ^:private head
  ["import Json.Decode as D"
   "import Json.Encode as E"
   ""
   ""
   "port answers_ : E.Value -> Cmd msg"
   ""
   ""
   "main : Program D.Value () Never"
   "main ="
   "    Platform.worker"
   "        { init = \\rows_ -> ( (), answers_ (answer_ (D.decodeValue (D.map (E.list identity) (D.list row_)) rows_)) )"
   "        , update = \\_ model_ -> ( model_, Cmd.none )"
   "        , subscriptions = \\_ -> Sub.none"
   "        }"
   ""
   ""
   "answer_ : Result D.Error E.Value -> E.Value"
   "answer_ result_ ="
   "    case result_ of"
   "        Ok value_ -> value_"
   "        Err error_ -> E.object [ ( \"error\", E.string (D.errorToString error_) ) ]"
   ""
   ""
   "row_ : D.Decoder E.Value"
   "row_ ="
   "    D.map answer_ (D.map (D.decodeValue (D.andThen (\\name_ -> D.index 1 (target_ name_)) (D.index 0 D.string))) D.value)"
   ""
   ""
   "with_ : String -> D.Decoder a -> D.Decoder (a -> b) -> D.Decoder b"
   "with_ name_ decoder_ ="
   "    D.map2 (|>) (D.field name_ decoder_)"
   ""
   ""
   "{- JSON carries neither a fraction Elm would take for an Int nor NaN. -}"
   "int_ : D.Decoder Int"
   "int_ ="
   "    D.oneOf"
   "        [ D.int"
   "        , D.map (\\whole_ -> whole_ + 2 ^ -1) (D.field \"half-past\" D.int)"
   "        , D.andThen special_ D.string"
   "        ]"
   ""
   ""
   "special_ : String -> D.Decoder Int"
   "special_ text_ ="
   "    case text_ of"
   "        \"nan\" -> D.succeed (round (0 / 0))"
   "        \"infinity\" -> D.succeed (round (1 / 0))"
   "        \"-infinity\" -> D.succeed (round (-1 / 0))"
   "        _ -> D.fail \"an Int\""
   ""
   ""
   "problem_ : Core.Problem -> E.Value"
   "problem_ (Core.OutOfType field_) ="
   "    E.object [ ( \"out-of-type\", E.string field_ ) ]"
   ""
   ""
   "checked_ : (a -> E.Value) -> Result Core.Problem a -> E.Value"
   "checked_ encode_ result_ ="
   "    case result_ of"
   "        Ok value_ -> E.object [ ( \"ok\", encode_ value_ ) ]"
   "        Err found_ -> problem_ found_"
   ""
   ""
   "made_ : Result Core.Problem a -> D.Decoder a"
   "made_ result_ ="
   "    case result_ of"
   "        Ok value_ -> D.succeed value_"
   "        Err (Core.OutOfType field_) -> D.fail (field_ ++ \" is out of its type\")"
   ""
   ""
   "maybe_ : (a -> String) -> Maybe a -> E.Value"
   "maybe_ toText_ value_ ="
   "    Maybe.withDefault E.null (Maybe.map (toText_ >> E.string) value_)"])

;; --- enums and refusals ------------------------------------------------------

(defn- table-text
  "A decoder `member_X` and a spelling `text_X` of the type `type-name` over
   `[constructor text]` pairs."
  [type-name pairs]
  (lines
   (str "member_" type-name " : D.Decoder " (core type-name))
   (str "member_" type-name " =")
   "    D.andThen"
   "        (\\text_ ->"
   "            case text_ of"
   (for [[constructor text] pairs]
     (str "                " text " -> D.succeed " (core constructor)))
   (str "                _ -> D.fail \"a " type-name "\"")
   "        )"
   "        D.string"
   ""
   ""
   (str "text_" type-name " : " (core type-name) " -> String")
   (str "text_" type-name " value_ =")
   "    case value_ of"
   (for [[constructor text] pairs]
     (str "        " (core constructor) " -> " text))))

(defn- enum-table [{:keys [enum-name members]}]
  (table-text enum-name (map (fn [{:keys [constructor member]}] [constructor (source/id-text member)])
                             members)))

(defn- refusal-table
  "With no refusal there is no constructor to name, and no value to spell."
  [{:keys [refusals]}]
  (if (seq refusals)
    (table-text "Refusal" (map (fn [{:keys [constructor refusal]}] [constructor (source/id-text refusal)])
                               refusals))
    (lines "text_Refusal : Core.Refusal -> String"
           "text_Refusal ="
           (str "    " (core source/refusal-to-string)))))

;; --- records -----------------------------------------------------------------

(defn- field-decoder [{:keys [kind enum-name]}]
  (case kind :int "int_" :bool "D.bool" :enum (str "member_" enum-name)))

(defn- field-encoded [{:keys [kind enum-name name]}]
  (let [value (str "fields_." name)]
    (case kind
      :int (str "E.int " value)
      :bool (str "E.bool " value)
      :enum (str "E.string (text_" enum-name " " value ")"))))

(defn- plain-record
  "A function of one argument a field, in order, that answers the plain record."
  [fields]
  (let [arguments (map #(str "f" % "_") (range (count fields)))]
    (if (seq fields)
      (str "(\\" (str/join " " arguments) " -> { "
           (str/join ", " (map #(str (:name %1) " = " %2) fields arguments)) " })")
      "{}")))

(defn- record-codec [{:keys [type-name validate-name fields] :as record}]
  (lines
   (str "fields_" type-name " : D.Decoder " (core (source/fields-type record)))
   (str "fields_" type-name " =")
   (str "    D.succeed " (plain-record fields))
   (for [{:keys [key] :as field} fields]
     (str "        |> with_ " (source/id-text key) " " (field-decoder field)))
   ""
   ""
   (str "record_" type-name " : D.Decoder " (core type-name))
   (str "record_" type-name " =")
   (str "    D.andThen (" (core validate-name) " >> made_) fields_" type-name)
   ""
   ""
   (str "encode_" type-name " : " (core type-name) " -> E.Value")
   (str "encode_" type-name " value_ =")
   "    let"
   (str "        fields_ = " (core (source/fields-name record)) " value_")
   "    in"
   (str "    E.object [ "
        (str/join ", " (map #(str "( " (source/id-text (:key %)) ", " (field-encoded %) " )") fields))
        " ]")))

;; --- targets -----------------------------------------------------------------

(defn- answers-text [state-type]
  (lines
   "step_ : Core.Step -> E.Value"
   "step_ result_ ="
   "    case result_ of"
   (str "        Ok state_ -> E.object [ ( \"ok\", encode_" state-type " state_ ) ]")
   "        Err (Core.Refused refusal_) -> E.object [ ( \"refused\", E.string (text_Refusal refusal_) ) ]"
   "        Err (Core.Invalid found_) -> E.object [ ( \"invalid\", problem_ found_ ) ]"
   ""
   ""
   (str "transition_ : (input -> Core." state-type " -> Core.Step)"
        " -> (input -> Core." state-type " -> Maybe Core.Refusal)"
        " -> (input -> Core." state-type " -> Bool)"
        " -> (input -> Core.Transition) -> input -> Core." state-type " -> E.Value")
   "transition_ take_ refusal_ enabled_ wrap_ input_ state_ ="
   "    E.object"
   "        [ ( \"take\", step_ (take_ input_ state_) )"
   "        , ( \"step\", step_ (Core.step (wrap_ input_) state_) )"
   "        , ( \"refusal\", maybe_ text_Refusal (refusal_ input_ state_) )"
   "        , ( \"enabled\", E.bool (enabled_ input_ state_) )"
   "        ]"))

(defn- target-line [target-name decoder]
  (str "        " (names/string-literal target-name) " -> " decoder))

(defn- record-target [{:keys [type-name validate-name]}]
  (target-line (target :validate type-name)
               (str "D.map (" (core validate-name) " >> checked_ encode_" type-name ") fields_" type-name)))

(defn- enum-targets [{:keys [enum-id enum-name]}]
  [(target-line (target :to-string enum-name)
                (str "D.map (" (core (source/to-string-name enum-id)) " >> E.string) member_" enum-name))
   (target-line (target :from-string enum-name)
                (str "D.map (" (core (source/from-string-name enum-id)) " >> maybe_ text_" enum-name
                     ") D.string"))])

(defn- transition-target [state-type {:keys [id name refusal-name enabled-name input-record]}]
  (target-line (target :transition id)
               (str "D.map2 (transition_ "
                    (str/join " " (map core [name refusal-name enabled-name
                                             (source/transition-constructor id)]))
                    ") (D.index 0 record_" (:type-name input-record) ")"
                    " (D.index 1 record_" state-type ")")))

(defn- targets-text
  [{:keys [state-record records enums refusals transitions invariants]}]
  (let [state-type (:type-name state-record)]
    (lines
     "target_ : String -> D.Decoder E.Value"
     "target_ name_ ="
     "    case name_ of"
     (target-line (target :initial) (str "D.succeed (encode_" state-type " Core.initial)"))
     (target-line (target :invariants)
                  (str "D.map (\\state_ -> E.list (\\law_ -> E.bool (law_ state_)) [ "
                       (str/join ", " (map (comp core :name) invariants)) " ]) record_" state-type))
     (map record-target records)
     (mapcat enum-targets enums)
     (when (seq refusals)
       (target-line (target :to-string "Refusal")
                    (str "D.map (" (core source/refusal-to-string) " >> E.string) member_Refusal")))
     (map (partial transition-target state-type) transitions)
     "        _ -> D.fail (\"no target \" ++ name_)")))

(defn worker-text
  "The program for the core of `plan`, a module named `module`."
  [module {:keys [state-record records enums] :as plan}]
  (names/sections
   "\n\n\n"
   (concat [(lines (str "port module " module-name " exposing (main)") ""
                   (str "import " module " as Core") head)]
           (map enum-table enums)
           [(refusal-table plan)]
           (map record-codec records)
           [(answers-text (:type-name state-record))
            (targets-text plan)])))
