(ns hive-domain.emit.web.port
  "The port between the core emitters and one target language.

   `hive-domain.emit.web` plans a machine, exports its cases and writes the files.
   Everything a language decides is asked of one value of `ICoreEmitter`. The module
   of a language names the var that holds its value in the resource
   `hive_domain/emitters.edn`, and nothing else has to know the language.

   BUILT, what `gate!` is given:

     {:compiled what `hive-domain.core/compile-domain` answered
      :plan     the plan of `hive-domain.emit.web.plan/machine-plan` for `target`
      :export   what `hive-domain.case-export/export-cases` answered
      :options  the options of the caller
      :texts    what `texts` answered}

   A method refuses with `refuse!`, and the caller reads the refusal as data. A
   reason is a keyword in the namespace of the language: `:js/gate-refused`.")

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defprotocol ICoreEmitter
  "One target language of the core of a machine."
  (emitter-id [this]
    "The keyword every answer carries, `:js/core`. Its namespace is the language.")
  (target [this]
    "The TARGET of `hive-domain.emit.web.plan/machine-plan`.")
  (described [this options]
    "The part of `options` an answer repeats, a map. Refuses options the language
     cannot use.")
  (texts [this plan claims options]
    "`{key text}`, every text the gate has to see. `claims` is `{:header the header
     of the exported cases, :plan-hash text}`. Pure.")
  (files [this texts options]
    "`{path text}`, what is written of `texts`, the path under the directory the
     caller names.")
  (gate! [this built]
    "Run the texts of `built` against the model. Answers a map that says what ran
     and holds `:cases` and `:checks`, or refuses. An effect."))

(defn emitter?
  "True when `x` implements `ICoreEmitter`."
  [x]
  (satisfies? ICoreEmitter x))

(defn reason
  "The reason `text` in the language of `emitter-id`: `:js/gate-timeout`."
  [emitter-id text]
  (keyword (namespace emitter-id) text))

(defn refuse!
  "Throw the refusal `why` of the emitter `emitter-id`, with `context`."
  [emitter-id why context]
  (throw (ex-info (str "The emitter " emitter-id " refuses: " why)
                  (assoc context :status :unsupported :reason why :emitter emitter-id))))

(defn answered
  "What `f` answers, a refusal thrown inside it as data. Any other exception is a
   fault and is rethrown."
  [f]
  (try (f)
       (catch clojure.lang.ExceptionInfo e
         (if (= :unsupported (:status (ex-data e))) (ex-data e) (throw e)))))
