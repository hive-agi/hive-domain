(ns hive-domain.emit.web
  "The core emitters: one compiled DomainSpec machine as a file of another
   language, with the same guards, updates, refusals and invariants, and nothing to
   install beside it.

     (render :cljc compiled machine-id options)   the text, nothing is run
     (emit!  :cljc compiled machine-id options)   the text is run against every
                                                  exported case, then written

   A language is a keyword, looked up in the resources `hive_domain/emitters.edn`
   of the classpath. This library brings `:cljc`. Every other language is a jar of
   its own, `io.github.hive-agi/hive-domain-emit-<language>`: with the jar on the
   classpath its keyword is known. A value of
   `hive-domain.emit.web.port/ICoreEmitter` is taken in place of the keyword.

   Options of every language: `:refusals`, `{transition-id [refusal-id ..]}`, and
   `:limit`, both as `hive-domain.case-export/export-cases` takes them, and `:dir`
   for `emit!`. The language says in its own namespace what else it needs."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [hive-domain.case-export :as case-export]
            [hive-domain.emit.web.plan :as plan]
            [hive-domain.emit.web.port :as port]
            [hive-domain.fs :as fs])
  (:import [java.net URL]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def index-resource
  "The resource in which a jar names its emitters: `{language var-symbol}`."
  "hive_domain/emitters.edn")

;; --- which language ----------------------------------------------------------

(defn- refuse! [why context]
  (throw (ex-info (str "No core emitter: " why)
                  (assoc context :status :unsupported :reason why))))

(defn- indexes
  "What each `index-resource` of the classpath says."
  []
  (let [loader (.getContextClassLoader (Thread/currentThread))]
    (mapv (fn [^URL url] (edn/read-string (slurp url)))
          (enumeration-seq (.getResources loader index-resource)))))

(defn- joined
  "`known` with `language` held by `holder`. Two holders of one language are
   refused: which jar comes first on a classpath is no answer."
  [known [language holder]]
  (let [earlier (get known language holder)]
    (when-not (= earlier holder)
      (refuse! :web/language-held-twice {:language language :holders [earlier holder]}))
    (assoc known language holder)))

(defn installed
  "`{language var-symbol}` of the emitters on the classpath."
  []
  (reduce joined (sorted-map) (mapcat seq (indexes))))

(defn emitter
  "The `ICoreEmitter` of `language`: a keyword of `installed`, or such a value
   itself."
  [language]
  (if (port/emitter? language)
    language
    (let [known (installed)
          holder (or (get known language)
                     (refuse! :web/unknown-language {:language language :known (vec (keys known))}))
          found (some-> (requiring-resolve holder) var-get)]
      (if (port/emitter? found)
        found
        (refuse! :web/not-an-emitter {:language language :holder holder})))))

;; --- one machine -------------------------------------------------------------

(defn- require-exhaustive! [emitter-id {:keys [machine count exhaustive?]}]
  (when-not (true? exhaustive?)
    (port/refuse! emitter-id (port/reason emitter-id "export-not-exhaustive")
                  {:machine machine :cases count})))

(defn build
  "What `language` makes of one machine: `{:emitter value :answer map :built BUILT}`,
   where `:answer` is what `render` and `emit!` both say and BUILT is described in
   `hive-domain.emit.web.port`. Throws a refusal."
  [language compiled machine-id {:keys [refusals] :as options}]
  (let [chosen (emitter language)
        emitter-id (port/emitter-id chosen)
        description (port/described chosen options)
        core-plan (plan/machine-plan compiled machine-id (port/target chosen) refusals)
        {:keys [header] :as export} (case-export/export-cases compiled machine-id
                                                              (select-keys options [:refusals :limit]))
        claims {:header header
                :plan-hash (case-export/sha256 (case-export/canonical-form core-plan))}]
    (require-exhaustive! emitter-id header)
    {:emitter chosen
     :answer (merge description {:emitter emitter-id :machine machine-id :export-header header})
     :built {:compiled compiled :plan core-plan :export export :options options
             :texts (port/texts chosen core-plan claims options)}}))

(defn- answered
  "What `f` answers, a refusal thrown inside it as data. Any other exception is a
   fault and is rethrown."
  [f]
  (try (f)
       (catch clojure.lang.ExceptionInfo e
         (if (= :unsupported (:status (ex-data e))) (ex-data e) (throw e)))))

(defn- files-of [{:keys [emitter built]}]
  (port/files emitter (:texts built) (:options built)))

(defn render
  "The core of machine `machine-id` of `compiled` in `language`. Answers `{:status
   :rendered :emitter id :machine id :files {path text} :export-header map}` with
   the options the language repeats, or `{:status :unsupported :reason ..}` with no
   text. Nothing is run: the gate is in `emit!`."
  [language compiled machine-id options]
  (answered
   #(let [{:keys [answer] :as core} (build language compiled machine-id options)]
      (assoc answer :status :rendered :files (files-of core)))))

(defn emit!
  "Render, run the text against the model in the gate of the language, and only
   then write its files under `:dir` of `options`, a directory. Answers the result
   of `render` with `:gate`, what ran, and `:written [path ..]` in place of the
   text, or the refusal with nothing written."
  [language compiled machine-id {:keys [dir] :as options}]
  (answered
   #(let [_ (when-not dir (refuse! :web/no-directory {:machine machine-id}))
          {:keys [emitter answer built] :as core} (build language compiled machine-id options)
          verdict (port/gate! emitter built)]
      (assoc answer
             :status :emitted
             :gate verdict
             :written (mapv (fn [[path text]] (fs/write-text! (io/file dir path) text))
                            (sort (files-of core)))))))
