(ns hive-domain.emit.wire.python.gate
  "The Python gate of a generated contracts module: python3 replays every case of
   `hive-domain.wire.vectors` for its plan, every enum and every operation, in the
   process `hive-domain.emit.web.python.gate` runs and with its refusals.

   What the module must call things goes along as `names.json`, made from the
   plan and not from the text. The annotations are not checked."
  (:require [clojure.java.io :as io]
            [hive-domain.emit.web.python.gate :as python]
            [hive-domain.emit.wire.python.source :as source]
            [hive-domain.wire.connect :as connect]
            [hive-domain.wire.vectors :as vectors]
            [jsonista.core :as json]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def runner-resource "hive_domain/emit/wire/python/replay.py")

(defn- kind-row
  "The wire `type` as the runner reads it; `plan` has the names of the ids."
  [plan {:keys [kind id element value]}]
  (case kind
    :enum {"enum" (get-in plan [:enums id :name])}
    :message {"message" (get-in plan [:messages id :name])}
    :list {"list" (kind-row plan element)}
    :map {"map" (kind-row plan value)}
    (name kind)))

(defn- field-row [plan {:keys [json attribute type absent zero]}]
  [json attribute (kind-row plan type) (if (some? zero) {"zero" zero} (name absent))])

(defn- operation-row [{:keys [class client server]} {:keys [method path input-name output-name]}]
  {"service" class "client" client "transport" server "method" method "path" path
   "input" input-name "output" output-name})

(defn- names-document
  "What `names.json` holds."
  [plan {:keys [enums messages services] :as named}]
  {"messages" (into {}
                    (map (fn [{:keys [name class fields]}]
                           [name {"class" class "fields" (mapv (partial field-row plan) fields)}]))
                    messages)
   "enums" (into {}
                 (map (fn [{:keys [name class members]}]
                        [name {"class" class
                               "members" (mapv (juxt :json :member :value) members)}]))
                 enums)
   "operations" (vec (for [service services, operation (:operations service)]
                       (operation-row service operation)))
   "exports" (source/exported-names named)
   "codes" (into (array-map) connect/codes)
   "inferred" (update-keys connect/inferred str)})

(defn check!
  "Hold the `text` of `module` to the wire plan `plan`, `named` being the names it
   was written from. Answers `{:host :python :version text :cases n :checks n}`, or
   throws a refusal."
  [text module plan named]
  (let [cases (count (vectors/cases plan))
        checks (+ 1 cases (count (:enums plan)) (count (:operations plan)))]
    {:host :python
     :version (python/replay! :python/contracts module checks
                              {"core.py" text
                               "cases.json" (vectors/document plan)
                               "names.json" (json/write-value-as-string (names-document plan named))
                               "replay.py" (slurp (io/resource runner-resource))})
     :cases cases
     :checks checks}))
