(ns hive-domain.emit.web.python.form
  "Values of a generated Python core as JSON data, the way the resource
   hive_domain/emit/web/python/replay.py reads them."
  (:require [hive-domain.emit.web.names :as names]
            [hive-domain.emit.web.plan :as plan]
            [hive-domain.emit.web.python.source :as source]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn named
  "The value the module holds under `path`."
  [path]
  {"$name" path})

(defn call
  "The object of the class `path` made from `fields`, `{name form}`."
  [path fields]
  {"$call" path "with" fields})

(defn dict
  "The dict of `entries`, `[[key form] ..]`."
  [entries]
  {"$dict" (mapv vec entries)})

(defn float-text
  "The float Python reads `text` as."
  [text]
  {"$float" text})

(defn derived
  "The value of `form`, of a class derived from its own."
  [form]
  {"$derived" form})

(defn wire-text
  "The text the keyword `k` is on the wire."
  [k]
  (names/keyword-text k))

(defn- attribute
  "The value `x` of `field` on a record. A keyword is a member of its enum; a
   value outside the type is any other form."
  [{:keys [enum-id]} x]
  (if (keyword? x) (named (source/member-path enum-id x)) x))

(defn record
  "The model value `value` of the record model `model` as a generated record."
  [{:keys [type-name fields]} value]
  (call type-name
        (into {} (map (fn [{:keys [key] :as field}]
                        [(source/field-name field) (attribute field (get value key))]))
              fields)))

(defn wire
  "The model value `value` of the record model `model` as the dict that crosses the
   wire."
  [{:keys [fields]} value]
  (dict (for [{:keys [key]} fields
              :let [x (get value key)]]
          [(wire-text key) (if (keyword? x) (wire-text x) x)])))

;; --- answers -----------------------------------------------------------------

(defn problem
  "The Problem `text`, `more` being its other fields."
  [text & {:as more}]
  (call "Problem" (merge {"problem" text} more)))

(defn of-field
  "The Problem `text` of the field `key`."
  [text key]
  (problem text "field" (wire-text key)))

(defn invalid
  "The answer that `part` has `problem`."
  [part problem]
  (call "Invalid" {"part" part "problem" problem}))

(defn refusal
  "The Refusal of a case, or nil when it takes the step. A case refused with no
   name is a guard with no refusal table."
  [{:keys [outcome refusal]}]
  (when-not (= :ok outcome)
    (named (source/refusal-path (or refusal plan/unnamed-refusal)))))

(defn answer
  "What a step answers for a case."
  [state-record {:keys [outcome next] :as exported}]
  (if (= :ok outcome)
    (call "Ok" {"next" (record state-record next)})
    (call "Refused" {"refusal" (refusal exported)})))
