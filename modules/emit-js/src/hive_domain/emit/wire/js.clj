(ns hive-domain.emit.wire.js
  "Emitter :js/contracts: a `hive-domain.wire.plan` as one ES module that imports
   nothing, printed as plain JavaScript with JSDoc types (`:js`, runs in a browser
   with no build step) or as TypeScript (`:ts`).

   The generated module exports:

     M                            for each message, a constant that names it to the
                                  functions below, and the type of its values
     E                            for each enum, the type of its members
     decode(M, text)              JSON text to a value
     encode(M, value)             a value to JSON text
     fromJson(M, data), toJson(M, value)
                                  the same over what JSON.parse answers
     check(M, value)              the first Problem of a value, or null: null is
                                  the good answer
     S                            for each service, the type of an object with a
                                  method for each operation
     sClient(send)                an S that calls over the function `send`

   The first four answer `{ outcome: \"ok\", value }` or `{ outcome: \"invalid\",
   problem: { path, reason } }`, a method `{ outcome: \"ok\", value }` or
   `{ outcome: \"failed\", failure: { code, message, problem? } }`. `send` takes the
   path of an operation and the JSON text of a request and answers a promise of
   `{ status, body }`, as `hive-domain.wire.connect` has them. What it throws, the
   caller gets; nothing else is thrown for bad data.

   How a value looks:

     a message     a plain object; a key is the camel case of the spec's key
     an enum       a text, the name of the spec without its colon: `\"live-now\"`
     an integer    a number, also one of 64 bits, which is text in the JSON; every
                   bound lies within 2^53 - 1, so none is rounded. No bigint
     an optional   absent, it has no key; undefined is taken for absent when a
     field         value is written, null is refused
     a list, map   an array, a plain object. A reader always makes them, a writer
                   takes an absent one for an empty one. The keys `__proto__` and
                   `constructor` are entries like any other; read a key that may
                   be absent after `Object.hasOwn`, since every object inherits
                   some
     a timestamp   its text, RFC 3339 in UTC: a Date has no nanoseconds

   Keys and members are named as in the modules of `hive-domain.emit.web.js`, by
   `hive-domain.emit.web.names/camel` and `keyword-text`, so a state read here is
   a state there. The rules are those of `hive-domain.wire.json`. The path of a
   problem leads through the names of the JSON when a text is read, and through
   the keys of the value when one is written. Names are those of
   `hive-domain.emit.wire.js.names`."
  (:require [clojure.java.io :as io]
            [hive-domain.case-export :as case-export]
            [hive-domain.emit.web.js.module :as module]
            [hive-domain.emit.web.port :as port]
            [hive-domain.emit.wire.js.gate :as gate]
            [hive-domain.emit.wire.js.names :as js-names]
            [hive-domain.emit.wire.js.source :as source]
            [hive-domain.fs :as fs]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- build
  "`{:named :texts :answer}` of one plan, or a refusal thrown."
  [wire-plan {:keys [module form] :as opts}]
  (module/require-options! :js/contracts opts)
  (let [named (js-names/named wire-plan)
        plan-hash (case-export/sha256 (case-export/canonical-form wire-plan))]
    {:named named
     :texts (source/contracts-texts wire-plan named plan-hash)
     :answer {:emitter :js/contracts :module module :form form :plan-hash plan-hash}}))

(defn render
  "The contracts of `wire-plan`, a plan of `hive-domain.wire.plan/plan` or a part
   of one by `only`, as one ES module. `opts`: `:module` (required, the path of the
   file without its extension) and `:form` (required, `:js` or `:ts`). Answers
   `{:status :rendered :emitter :js/contracts :files {path text} ...}`, or
   `{:status :unsupported :reason ...}` with no text. Nothing is run: the gate is
   in `emit!`."
  [wire-plan {:keys [form] :as opts}]
  (port/answered
   #(let [{:keys [texts answer]} (build wire-plan opts)]
      (assoc answer
             :status :rendered
             :files {(module/file-name opts) (get texts form)}))))

(defn emit!
  "Render, hold the text to every case of the plan, and only then write the file
   under `dir`. `:js` needs node; its types are not checked. `:ts` needs deno too,
   which checks the types. Answers the render result with `:gate {:hosts {:js
   text} :types :checked or :not-checked :cases n :checks n}` and `:written [path]`
   in place of the text, or the refusal with nothing written."
  [wire-plan {:keys [form] :as opts} dir]
  (port/answered
   #(let [{:keys [named texts answer]} (build wire-plan opts)
          verdict (gate/check! texts form wire-plan named)]
      (assoc answer
             :status :emitted
             :gate verdict
             :written [(fs/write-text! (io/file dir (module/file-name opts))
                                       (get texts form))]))))
