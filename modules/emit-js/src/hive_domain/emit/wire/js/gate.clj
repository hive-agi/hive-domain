(ns hive-domain.emit.wire.js.gate
  "The gate of a generated contracts module: write it beside the cases of
   `hive-domain.wire.vectors` for its plan in a directory of
   `hive-domain.emit.web.host`, and let it answer every case, every enum and every
   operation.

   node replays the JavaScript form. That is all for a module asked for as `:js`,
   and the answer then says that its types were not checked. For `:ts`, deno
   replays the TypeScript form too, and the TypeScript compiler in deno checks the
   types of both, strictly and against `hive-domain.emit.wire.js.claims`.

   It answers, never passes silently: a missing node or deno is
   :js/gate-unavailable, a run past its bound is :js/gate-timeout, and
   :js/gate-refused names the step: :load when a module does not load, :replay when
   a row does not hold, :answer when the host ends without a verdict on every row,
   :types when a type is wrong. The first three name the `:form`.

   What the module must call things goes along as `names.json`, made from the plan
   and not from the text."
  (:require [clojure.java.io :as io]
            [hive-domain.emit.web.host :as host]
            [hive-domain.emit.web.js.gate :as js]
            [hive-domain.emit.web.port :as port]
            [hive-domain.emit.wire.js.claims :as claims]
            [hive-domain.emit.wire.js.names :as js-names]
            [hive-domain.wire.connect :as connect]
            [hive-domain.wire.vectors :as vectors]
            [jsonista.core :as json])
  (:import [com.fasterxml.jackson.core JsonProcessingException]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def runner-resource "hive_domain/emit/wire/js/replay.mjs")

(defn- refused! [context]
  (port/refuse! :js/contracts :js/gate-refused context))

;; --- what the runner is told -------------------------------------------------

(defn- kind-row
  "The wire type as the runner reads it; `plan` has the names of the ids."
  [plan {:keys [kind id element value]}]
  (case kind
    :enum {"enum" (get-in plan [:enums id :name])}
    :message {"message" (get-in plan [:messages id :name])}
    :list {"list" (kind-row plan element)}
    :map {"map" (kind-row plan value)}
    (name kind)))

(defn- field-row [plan {:keys [json field wire absent zero]}]
  [json field (kind-row plan wire) (if (some? zero) {"zero" zero} (name absent))])

(defn- operation-rows [plan {:keys [client operations]}]
  (for [{:keys [method path input-id output-id]} operations]
    {"client" client "method" method "methods" (vec (sort (map :method operations)))
     "path" path
     "input" (get-in plan [:messages input-id :name])
     "output" (get-in plan [:messages output-id :name])}))

(defn- names-document
  "What `names.json` holds."
  [plan {:keys [enums messages services] :as named}]
  {"messages" (into {}
                    (map (fn [{:keys [name type fields]}]
                           [name {"type" type "fields" (mapv (partial field-row plan) fields)}]))
                    messages)
   "enums" (into {} (map (juxt :name #(mapv (juxt :json :value) (:members %)))) enums)
   "operations" (vec (mapcat (partial operation-rows plan) services))
   "exports" (js-names/exported-values named)
   "codes" (mapv first connect/codes)
   "inferred" (update-keys connect/inferred str)})

;; --- running a host ----------------------------------------------------------

(defn- verdict-of
  "The JSON object the runner printed, or nil."
  [out]
  (try (let [verdict (json/read-value out json/keyword-keys-object-mapper)]
         (when (map? verdict) verdict))
       (catch JsonProcessingException _no-verdict nil)))

(defn- replay!
  "The host and version that answered `total` rows for the `form`, or a refusal."
  [dir form total argv]
  (let [answer (js/run-in! :js/contracts dir {:form form :step :replay} argv)
        {:keys [replayed host step failures lines]} (verdict-of (:out answer))]
    (if (= total replayed)
      host
      (refused! {:form form
                 :step (if step (keyword step) :answer)
                 :failures failures
                 :lines (vec (or lines (host/output-lines answer)))}))))

(def ^:private compiler-options
  "What the types are checked with, beside deno's own strictness."
  {"strict" true
   "exactOptionalPropertyTypes" true
   "noUncheckedIndexedAccess" true
   "noPropertyAccessFromIndexSignature" true
   "noImplicitReturns" true})

(defn- check-types! [dir deno]
  (let [{:keys [exit] :as answer}
        (js/run-in! :js/contracts dir {:step :types}
                    [deno "check" "--no-remote" "--check-js"
                     "core.ts" "core.js" "claims-ts.ts" "claims-js.ts"])]
    (when-not (= 0 exit)
      (refused! {:step :types :lines (host/output-lines answer)}))))

(defn- files-of [{:keys [js ts]} plan named]
  {"package.json" "{\"type\": \"module\"}\n"
   "deno.json" (json/write-value-as-string {"compilerOptions" compiler-options})
   "cases.json" (vectors/document plan)
   "names.json" (json/write-value-as-string (names-document plan named))
   "replay.mjs" (slurp (io/resource runner-resource))
   "claims-ts.ts" (claims/program "./core.ts" named)
   "claims-js.ts" (claims/program "./core.js" named)
   "core.js" js
   "core.ts" ts})

(defn check!
  "Hold `texts`, `{:js text :ts text}`, to the wire plan `plan`, `named` being the
   names they were written from; `form` is the one asked for. Answers `{:hosts
   {:js \"node ..\"} :types :not-checked :cases n :checks n}`, for `:ts` with
   `:ts \"deno ..\"` among the hosts and `:types :checked`, or throws a refusal."
  [texts form plan named]
  (let [node (host/program! :js/contracts "node")
        deno (when (= :ts form) (host/program! :js/contracts "deno"))
        cases (count (vectors/cases plan))
        total (+ 1 cases (count (:enums plan)) (count (:operations plan)))]
    (host/with-directory (files-of texts plan named)
      (fn [dir]
        (let [js (replay! dir :js total [node "replay.mjs" "./core.js"])
              ts (when deno
                   (replay! dir :ts total [deno "run" "--no-remote" "--no-prompt"
                                           (str "--allow-read=" dir)
                                           "replay.mjs" "./core.ts"]))]
          (when deno (check-types! dir deno))
          {:hosts (cond-> {:js js} ts (assoc :ts ts))
           :types (if deno :checked :not-checked)
           :cases cases
           :checks total})))))
