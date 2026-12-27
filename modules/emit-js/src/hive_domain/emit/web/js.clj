(ns hive-domain.emit.web.js
  "Emitter :js/core: one compiled DomainSpec machine as an ES module that imports
   nothing, printed as plain JavaScript with JSDoc types (`:js`, runs in a
   browser with no build step) or as TypeScript (`:ts`).

   The generated module works over plain objects with camel case keys; an enum
   member, a transition and a refusal are strings, `\"playing\"` and
   `\"video-gate/play\"`. It exports:

     initial                    the initial state, frozen
     step(id, state, input)     one step of the transition `id`, as data:
                                  { outcome: \"ok\", next }
                                  { outcome: \"refused\", refusal }
                                  { outcome: \"invalid\", part, problem }
                                part is \"transition\", \"state\", \"input\" or \"next\".
                                A refused step is never an exception.
     T(state, input)            the same answer, for the transition T
     TRefusal(state, input)     the first false guard conjunct's refusal, or null
     TEnabled(state, input)     true when the guard holds
     validateR(value)           null for a value of the record type R, else its
                                first problem: null is the good answer
     invariantI(state)          one predicate per invariant
     json.r.from(value)         reads parsed JSON, whose keys are the model's own
                                names (`seen-before`), as a value of the type R
                                (`seenBefore`): { outcome: \"ok\", value } or
                                { outcome: \"invalid\", problem }
     json.r.to(value)           the object to send as JSON

   `TRefusal`, `TEnabled`, `invariantI` and `json.r.to` expect values of their
   types; `step` and `T` check them first. The answers and the problems are those
   of `hive-domain.emit.web.cljc`, a keyword as its text without the colon. A
   guard with no refusal table refuses as
   `hive-domain.emit.web.plan/unnamed-refusal`.

   The double -0 is accepted where 0 is, and a next state holds 0 in its place.

   Names are `hive-domain.emit.web.names/camel` of the name part of an id. A
   transition may not be named `step`, `initial`, `json`, `then` or a word
   JavaScript reserves."
  (:require [hive-domain.emit.web :as web]
            [hive-domain.emit.web.js.form :as form]
            [hive-domain.emit.web.js.gate :as gate]
            [hive-domain.emit.web.js.source :as source]
            [hive-domain.emit.web.port :as port]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- require-options! [{:keys [module form]}]
  (when-not (and (string? module)
                 (re-matches #"[A-Za-z0-9][A-Za-z0-9_-]*(/[A-Za-z0-9][A-Za-z0-9_-]*)*" module))
    (port/refuse! :js/core :js/invalid-module {:module module}))
  (when-not (contains? form/extensions form)
    (port/refuse! :js/core :js/unknown-form
                  {:form form :known (vec (sort (keys form/extensions)))})))

(def emitter
  "The `ICoreEmitter` of JavaScript. Its texts are both printed forms, whichever is
   asked for: the gate runs one with node and the other with deno."
  (reify port/ICoreEmitter
    (emitter-id [_] :js/core)
    (target [_] source/target)
    (described [_ options]
      (require-options! options)
      (select-keys options [:module :form]))
    (texts [_ plan claims _options]
      (into {} (map (fn [form] [form (source/core-text form plan claims)]))
            (keys form/extensions)))
    (files [_ texts {:keys [module form]}]
      {(str module "." (form/extensions form)) (get texts form)})
    (gate! [_ {:keys [texts compiled plan export]}]
      (gate/check! texts compiled plan export))))

(defn render
  "The core of machine `machine-id` of `compiled` as one ES module, as
   `hive-domain.emit.web/render` answers it. `opts`: `:module` (required, the path
   of the file without its extension), `:form` (required, `:js` or `:ts`) and what
   every language takes. Nothing is run: the gate is in `emit!`."
  [compiled machine-id opts]
  (web/render emitter compiled machine-id opts))

(defn emit!
  "Render both forms, replay every exported case, each invariant, steps out of the
   state type and every kind of value outside a type on each, node for `:js` and
   deno for `:ts`, check the types of both, and only then write the form asked for
   under `dir`. Answers as `hive-domain.emit.web/emit!`, with `:gate {:hosts {:js
   text :ts text} :types :checked :cases n :exits n :checks n}`."
  [compiled machine-id opts dir]
  (web/emit! emitter compiled machine-id (assoc opts :dir dir)))
