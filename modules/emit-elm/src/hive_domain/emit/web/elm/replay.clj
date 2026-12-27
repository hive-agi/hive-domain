(ns hive-domain.emit.web.elm.replay
  "What a generated Elm core has to answer, as rows of JSON data `[target args
   expected]`, from the plan it was written from and the cases
   `hive-domain.case-export/export-cases` answers.
   `hive-domain.emit.web.elm.worker` is the program that runs the targets.

   The rows are the initial state, every exported case, what
   `hive-domain.emit.web.evidence` adds to them (cases outside the check scope,
   steps out of the state type, each invariant on its own), for every record the
   limits of each field and every kind of Int outside its type, and the text of
   every enum member and refusal. No row holds a wrong enum, a wrong Bool or a
   missing field: the Elm compiler refuses the program that could make one."
  (:require [clojure.string :as str]
            [hive-domain.emit.web.elm.worker :as worker]
            [hive-domain.emit.web.names :as names]
            [hive-domain.emit.web.plan :as plan]
            [hive-domain.emit.web.types :as types]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- json-value [x]
  (if (keyword? x) (names/keyword-text x) x))

(defn- json-record
  "The model value `value` of `record` as a JSON object by the model's own names."
  [{:keys [fields]} value]
  (into {} (map (fn [{:keys [key]}] [(names/keyword-text key) (json-value (get value key))]))
        fields))

;; --- cases -------------------------------------------------------------------

(defn- refusal-of
  "A case refused with no name is a guard with no refusal table."
  [{:keys [outcome refusal]}]
  (when-not (= :ok outcome)
    (names/keyword-text (or refusal plan/unnamed-refusal))))

(defn- answer-of [state-record {:keys [next] :as exported}]
  (if-let [refusal (refusal-of exported)]
    {"refused" refusal}
    {"ok" (json-record state-record next)}))

(defn- transition-row
  "The transition `id` and `step` both give `answer`; it is enabled unless
  `answer` is a refusal."
  [state-record by-id {:keys [transition state input]} answer]
  (let [refusal (get answer "refused")]
    [(worker/target :transition transition)
     [(json-record (:input-record (by-id transition)) input) (json-record state-record state)]
     {"take" answer "step" answer "refusal" refusal "enabled" (nil? refusal)}]))

(defn- case-row [state-record by-id exported]
  (transition-row state-record by-id exported (answer-of state-record exported)))

(defn- exit-row
  "An enabled step out of the state type is answered as an invalid next state."
  [state-record by-id {:keys [field] :as exit}]
  (transition-row state-record by-id exit
                  {"invalid" {"out-of-type" (names/keyword-text (:key field))}}))

(defn- invariants-row
  "Each invariant answers for itself what the model answers for it."
  [state-record {:keys [state holds]}]
  [(worker/target :invariants) (json-record state-record state) holds])

;; --- values of a type and outside it -----------------------------------------

(defn- limits
  "The values of `field` at its limits: both bounds, or every member."
  [{:keys [kind min max members]}]
  (case kind :int [min max] :bool [false true] :enum members))

(defn- base-value
  "A value of `record`: every field at its first limit."
  [{:keys [fields]}]
  (into {} (map (juxt :key (comp first limits))) fields))

(defn- halves
  "Fractions between the bounds, where a double can still hold one."
  [{:keys [min max]}]
  (for [whole [min (dec' max)]
        :when (and (< min max) (< (abs whole) (quot types/safe-max 4)))]
    {"half-past" whole}))

(defn- outside
  "Every kind of Int outside the type of `field`; the compiler refuses the rest."
  [{:keys [kind min max] :as field}]
  (when (= :int kind)
    (concat [(dec' min) (inc' max) 9007199254740992 -9007199254740992 "nan" "infinity" "-infinity"]
            (halves field))))

(defn- record-rows [{:keys [type-name fields] :as record}]
  (let [validate (worker/target :validate type-name)
        base (base-value record)]
    (concat
     (for [value (cons base (for [{:keys [key] :as field} fields, value (limits field)]
                              (assoc base key value)))]
       [validate (json-record record value) {"ok" (json-record record value)}])
     (for [{:keys [key] :as field} fields, value (outside field)]
       [validate (json-record record (assoc base key value))
        {"out-of-type" (names/keyword-text key)}]))))

;; --- texts -------------------------------------------------------------------

(defn- text-rows
  "The text of a member has one spelling."
  [{:keys [enum-name members]}]
  (let [texts (map (comp names/keyword-text :member) members)]
    (concat
     (for [text texts, kind [:to-string :from-string]]
       [(worker/target kind enum-name) text text])
     (for [text ["" (str ":" (first texts)) (str (first texts) " ") (str/join "-" (cons "not" texts))]]
       [(worker/target :from-string enum-name) text nil]))))

(defn- refusal-rows [{:keys [refusals]}]
  (for [text (map (comp names/keyword-text :refusal) refusals)]
    [(worker/target :to-string "Refusal") text text]))

(defn rows
  "Every row the module of `plan` has to answer for the cases of `export` and for
   `evidence`, what `hive-domain.emit.web.evidence/evidence` answers."
  [{:keys [state-record records enums transitions initial] :as plan} export evidence]
  (let [by-id (into {} (map (juxt :id identity)) transitions)]
    (concat [[(worker/target :initial) nil (json-record state-record initial)]]
            (map (partial case-row state-record by-id) (concat (:cases export) (:cases evidence)))
            (map (partial exit-row state-record by-id) (:exits evidence))
            (map (partial invariants-row state-record) (:invariants evidence))
            (mapcat record-rows records)
            (mapcat text-rows enums)
            (refusal-rows plan))))
