(ns hive-domain.emit.wire.python
  "Emitter :python/contracts: a `hive-domain.wire.plan` as one Python module that
   imports the standard library only, for a worker that answers operations or an
   agent that calls them. Python 3.10 or later.

   The generated module declares:

     M, a frozen slotted dataclass    for each message, made by keyword
     E, an enum                       for each enum; the value of a member is the
                                      model's own name, as in the modules of
                                      `hive-domain.emit.web.python`
     decode(M, text), encode(value)   JSON text to a message and back
     from_json(M, data), to_json(value)
                                      the same over what the json module holds
     check(value)                     None for a message of its type
     Problem(path, reason)            what those answer instead of a message, a
                                      text or None; nothing is raised
     S, a Protocol                    for each service, with a method for each
                                      operation: request -> answer or Failure
     SClient(send)                    an S that calls over the function `send`
     SServer(service)                 such a function that `service` answers

   `send` takes the path of an operation and the JSON text of a request and
   answers an HTTP status and a body, as `hive-domain.wire.connect` has them, so
   `SClient(SServer(service))` is `service` again.

   The rules are those of `hive-domain.wire.json`. The path of a Problem leads
   through the names of the JSON when a text is read, and through the attributes
   when a value is written. Names are those of `hive-domain.emit.wire.python.names`."
  (:require [clojure.java.io :as io]
            [hive-domain.case-export :as case-export]
            [hive-domain.emit.web.port :as port]
            [hive-domain.emit.web.python.module :as module]
            [hive-domain.emit.wire.python.gate :as gate]
            [hive-domain.emit.wire.python.names :as python-names]
            [hive-domain.emit.wire.python.source :as source]
            [hive-domain.fs :as fs]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- build
  "`{:named :text :answer}` of one plan, or a refusal thrown."
  [wire-plan opts]
  (module/require-module! :python/contracts (:module opts))
  (let [named (python-names/named wire-plan)
        plan-hash (case-export/sha256 (case-export/canonical-form wire-plan))]
    {:named named
     :text (source/contracts-text named plan-hash)
     :answer {:emitter :python/contracts :module (:module opts) :plan-hash plan-hash}}))

(defn render
  "The Python contracts of `wire-plan`, a plan of `hive-domain.wire.plan/plan` or a
   part of one by `only`. `opts`: `:module`, required, a symbol of two or more
   lower snake case names. Answers `{:status :rendered :emitter :python/contracts
   :files {path text} ...}`, or `{:status :unsupported :reason ...}` with no text.
   Nothing is run: the gate is in `emit!`."
  [wire-plan opts]
  (port/answered
   #(let [{:keys [text answer]} (build wire-plan opts)]
      (assoc answer
             :status :rendered
             :files {(module/file-name (:module opts)) text}))))

(defn emit!
  "Render, have python3 answer every case of the plan, and only then write the
   file under the source root `dir`. Answers the render result with `:gate {:host
   :python :version text :cases n :checks n}` and `:written [path]` in place of the
   text, or the refusal with nothing written."
  [wire-plan opts dir]
  (port/answered
   #(let [{:keys [named text answer]} (build wire-plan opts)
          verdict (gate/check! text (:module opts) wire-plan named)]
      (assoc answer
             :status :emitted
             :gate verdict
             :written [(fs/write-text! (io/file dir (module/file-name (:module opts))) text)]))))
