(ns hive-domain.emit.web.cljc.gate
  "The JVM gate of a generated CLJC core: load the text under a name of its own,
   replay it, and remove that namespace, whatever happened.

   A separate stratum because loading is an effect. It answers, never passes
   silently: a text that does not load, or loads with a warning, is
   :cljc/gate-refused at step :load; a wrong answer is :cljc/gate-refused at
   step :replay with the first lines and the count of all."
  (:require [clojure.string :as str]
            [hive-domain.emit.web.cljc.replay :as replay]
            [hive-domain.emit.web.evidence :as evidence]
            [hive-domain.emit.web.port :as port])
  (:import [clojure.lang LineNumberingPushbackReader]
           [java.io StringReader StringWriter]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private shown-failures 20)

(def ^:private refuse! (partial port/refuse! :cljc/core))

(defn- forms-of
  "Every form of `text`, read as the JVM reads a CLJC file."
  [text]
  (let [reader (LineNumberingPushbackReader. (StringReader. text))
        eof (Object.)]
    (binding [*read-eval* false]
      (into [] (take-while #(not (identical? eof %)))
            (repeatedly #(read {:read-cond :allow :eof eof} reader))))))

(defn- renamed
  "`forms` with the namespace they declare called `ns-name`."
  [[[head _ & clauses] & body] ns-name]
  (cons (list* head ns-name clauses) body))

(defn- load-as! [ns-name text]
  (let [warnings (StringWriter.)]
    (binding [*ns* (the-ns 'clojure.core)
              *err* warnings]
      (run! eval (renamed (forms-of text) ns-name)))
    (when-not (str/blank? (str warnings))
      (throw (ex-info (str/trim (str warnings)) {})))))

(defn- forget! [ns-name]
  (remove-ns ns-name)
  (dosync (commute @#'clojure.core/*loaded-libs* disj ns-name)))

(defn- load-refusal! [e]
  (refuse! :cljc/gate-refused
           {:step :load
            :lines (into [] (keep ex-message) (take-while some? (iterate ex-cause e)))}))

(defn with-core
  "Call `f` with the core `text` loaded, a function from the name of a generated
   value to that value, and answer what `f` answers. The namespace has a fresh
   name, so one already loaded from the same text is not touched, and it is gone
   when this returns or throws."
  [text f]
  (let [ns-name (gensym "hive-domain.emit.web.cljc.gate.loaded-")]
    (try
      (try (load-as! ns-name text)
           (catch Exception e (load-refusal! e)))
      (f #(var-get (ns-resolve ns-name (symbol %))))
      (finally (forget! ns-name)))))

(defn check!
  "Replay the core `text` against the `plan` it was written from, the `export` of
   its machine and what the model `compiled` answers beside it. Answers `{:host
   :jvm :cases n :drawn n :exits n :checks n :capped? bool}`, or refuses
   :cljc/gate-refused with `:step`, `:lines` and, for a replay, `:failures`.
   `:drawn` counts the steps asked from outside the check scope, `:exits` those out
   of the state type: at 0 the check of the next state was never seen to refuse.
   `:capped?` is true when the near cases reached
   `hive-domain.emit.web.probe/near-cases-limit` and the search stopped there."
  [text compiled plan export]
  (let [evidence (evidence/evidence compiled plan export)]
    (with-core text
      (fn [core]
        (let [rows (vec (replay/rows core plan export evidence))
              failures (into [] (keep replay/failure) rows)]
          (when (seq failures)
            (refuse! :cljc/gate-refused
                     {:step :replay :machine (:machine plan) :failures (count failures)
                      :lines (vec (take shown-failures failures))}))
          {:host :jvm :cases (count (:cases export)) :drawn (count (:cases evidence))
           :exits (count (:exits evidence)) :checks (count rows)
           :capped? (:capped? evidence)})))))
