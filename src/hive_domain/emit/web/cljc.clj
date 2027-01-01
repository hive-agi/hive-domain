(ns hive-domain.emit.web.cljc
  "Emitter :cljc/core: one compiled DomainSpec machine as a CLJC namespace that
   requires nothing, for a server and a browser that run the same rules without
   hive-domain.

   The generated namespace works over the model's own keywords and declares:

     initial                  the initial state: a map with exactly the fields of
                              the state type
     (step id state input)    one step of the transition `id`, as data:
                                {:outcome :ok :next state}
                                {:outcome :refused :refusal refusal-id}
                                {:outcome :invalid :part p :problem problem}
                              `p` is :transition, :state, :input or :next. A
                              refused step is never an exception.
     (T state input)          the same answer, for the transition T
     (T-refusal state input)  the first false guard conjunct's refusal, or nil
     (T-enabled state input)  true when the guard holds, false for a value outside
                              its type, a missing one too
     (validate-R value)       nil for a value of the record type R, else its first
                              problem: nil is the good answer
     (invariant-I state)      one predicate per invariant

   `T-refusal` and `invariant-I` expect values of their types; `step`, `T` and
   `T-enabled` check them first. A guard with no refusal table refuses as
   `hive-domain.emit.web.plan/unnamed-refusal`.

   A problem is, in the order they are looked for:

     {:problem :not-a-map}
     {:problem :missing-field :field k}     the map lacks the field k
     {:problem :unknown-fields :extra m}    m holds the entries the type lacks
     {:problem :out-of-type :field k}       the value of k is outside its type

   So `validate-state` of a state stored by an older version answers
   :missing-field when a field was added since, and :unknown-fields when one was
   removed. Nothing is filled in or dropped.

   Names are `hive-domain.emit.web.names/kebab` of the name part of an id. A
   transition may be named like a clojure.core function (`load`): the namespace
   excludes it. It may not be named `step`, `initial` or a core name the text
   reads."
  (:require [hive-domain.emit.web :as web]
            [hive-domain.emit.web.cljc.gate :as gate]
            [hive-domain.emit.web.cljc.source :as source]
            [hive-domain.emit.web.port :as port]
            [hive-domain.fs :as fs]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- require-namespace! [ns-name]
  (when-not (and (symbol? ns-name)
                 (re-matches #"[a-z][A-Za-z0-9-]*(\.[a-z][A-Za-z0-9-]*)+" (str ns-name)))
    (port/refuse! :cljc/core :cljc/invalid-namespace {:namespace ns-name})))

(def emitter
  "The `ICoreEmitter` of CLJC. Its one text is `:cljc`."
  (reify port/ICoreEmitter
    (emitter-id [_] :cljc/core)
    (target [_] source/target)
    (described [_ options]
      (require-namespace! (:namespace options))
      (select-keys options [:namespace]))
    (texts [_ plan claims options]
      {:cljc (source/core-text (:namespace options) plan claims)})
    (files [_ texts options]
      {(str (fs/namespace-path (:namespace options)) ".cljc") (:cljc texts)})
    (gate! [_ {:keys [texts compiled plan export]}]
      (gate/check! (:cljc texts) compiled plan export))))

(defn render
  "The CLJC core of machine `machine-id` of `compiled`, as
   `hive-domain.emit.web/render` answers it. `opts`: `:namespace` (required, a
   symbol of two or more segments) and what every language takes. Nothing is
   loaded: the gate is in `emit!`."
  [compiled machine-id opts]
  (web/render emitter compiled machine-id opts))

(defn emit!
  "Render, load the text and replay on this JVM every exported case, each invariant
   on its own, steps out of the state type and every kind of value outside a type,
   and only then write the file under the source root `dir`. Answers as
   `hive-domain.emit.web/emit!`, with `:gate {:host :jvm :cases n :exits n :checks
   n}`."
  [compiled machine-id opts dir]
  (web/emit! emitter compiled machine-id (assoc opts :dir dir)))
