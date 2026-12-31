(ns hive-domain.emit.wire.js.claims
  "What the types of a generated contracts module must be, as a TypeScript program
   that compiles only when they are. The compiler alone would take a module whose
   text calls a number a string.

   Every type is written here again, from the plan and its names and never from
   the module's text, and is held to be the module's own: neither wider nor
   narrower, and exported."
  (:require [clojure.string :as str]
            [hive-domain.emit.web.names :as names]
            [jsonista.core :as json]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private literal json/write-value-as-string)

(def ^:private words
  "Kind of a wire type -> the type of its value, when that is one word."
  {:int "number" :int-text "number" :float "number"
   :bool "boolean" :text "string" :timestamp "string"})

(defn- value-type [types {:keys [kind id element value]}]
  (cond
    id (str "core." (get types id))
    element (str "ReadonlyArray<" (value-type types element) ">")
    value (str "Readonly<Record<string, " (value-type types value) ">>")
    :else (get words kind)))

(defn- object-type [entries]
  (str "{ " (str/join "; " entries) " }"))

(defn- message-type [types fields]
  (if (seq fields)
    (object-type (for [{:keys [field wire absent]} fields
                       :let [type (value-type types wire)]]
                   (str "readonly " (literal field)
                        (if (= :left-out absent) (str "?: " type " | undefined") (str ": " type)))))
    "Readonly<Record<string, never>>"))

(defn- service-type [operations]
  (object-type (for [{:keys [method input output]} operations]
                 (str "readonly " (literal method) ": (request: core." input
                      ") => Promise<core.Called<core." output ">>"))))

(defn- claims
  "`[type-of-the-module expected-type]` of every name of the plan."
  [{:keys [types enums messages services]}]
  (concat
   (for [{:keys [type members]} enums]
     [(str "core." type) (str/join " | " (map (comp literal :value) members))])
   (mapcat (fn [{:keys [type fields]}]
             [[(str "core." type) (message-type types fields)]
              [(str "typeof core." type) (str "core.Type<core." type ">")]])
           messages)
   (mapcat (fn [{:keys [type client operations]}]
             [[(str "core." type) (service-type operations)]
              [(str "typeof core." client) (str "(send: core.Transport) => core." type)]])
           services)))

(defn program
  "The program that holds the types of the module at `path` to `named`."
  [path named]
  (names/lines
   (concat
    [(str "import type * as core from " (literal path) ";")
     "type Same<A, B> = (<T>() => T extends A ? 1 : 2) extends (<T>() => T extends B ? 1 : 2) ? true : false;"]
    (map-indexed (fn [index [actual expected]]
                   (str "export const claim" index ": Same<" actual ", " expected "> = true;"))
                 (claims named))
    [""])))
