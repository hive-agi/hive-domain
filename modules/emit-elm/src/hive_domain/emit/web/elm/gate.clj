(ns hive-domain.emit.web.elm.gate
  "The Elm gate of a generated core: write it beside the replay program and its
   rows in a directory of `hive-domain.emit.web.host`, compile both with `elm make
   --optimize` and run the result once in node.

   A separate stratum because it is an effect. It answers, never passes silently: a
   missing elm or node is :elm/gate-unavailable, a run past its bound is
   :elm/gate-timeout, and both name the `:program`. :elm/gate-refused names the step:
   :compile when elm does not take the module, :exposed when the module exposes
   something else than its plan says, :replay when a row does not hold, :answer when
   node ends without a verdict on every row.

   elm refuses an application that names another version, so the project names the
   one `elm --version` answers. elm takes elm/core and elm/json from its own cache
   and fetches them once when they are not there."
  (:require [clojure.java.io :as io]
            [clojure.set :as set]
            [clojure.string :as str]
            [hive-domain.emit.web.elm.replay :as replay]
            [hive-domain.emit.web.elm.source :as source]
            [hive-domain.emit.web.elm.worker :as worker]
            [hive-domain.emit.web.evidence :as evidence]
            [hive-domain.emit.web.host :as host]
            [hive-domain.emit.web.port :as port]
            [hive-domain.fs :as fs]
            [jsonista.core :as json])
  (:import [com.fasterxml.jackson.core JsonProcessingException]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def runner-resource "hive_domain/emit/web/elm/replay.cjs")

(defn hosts!
  "`{:elm path :node path}`, or a refusal that names the missing program."
  []
  {:elm (host/program! :elm/core "elm") :node (host/program! :elm/core "node")})

(defn- run-in! [dir program argv]
  (host/run-program! :elm/core argv dir {:program program}))

(defn- refused! [context]
  (port/refuse! :elm/core :elm/gate-refused context))

(defn- project
  "The elm.json of the gate for the compiler `version`."
  [version]
  {"type" "application"
   "source-directories" ["."]
   "elm-version" version
   "dependencies" {"direct" {"elm/core" "1.0.5" "elm/json" "1.1.3"} "indirect" {}}
   "test-dependencies" {"direct" {} "indirect" {}}})

(defn- elm-version! [elm dir]
  (let [{:keys [exit out] :as answer} (run-in! dir "elm" [elm "--version"])]
    (if (and (= 0 exit) (not (str/blank? out)))
      (str/trim out)
      (port/refuse! :elm/core :elm/gate-unavailable
                    {:program "elm" :lines (host/output-lines answer)}))))

(defn- compile! [elm dir]
  (let [{:keys [exit] :as answer}
        (run-in! dir "elm" [elm "make" (str worker/module-name ".elm")
                            "--optimize" "--output=worker.js"])]
    (when-not (= 0 exit)
      (refused! {:step :compile :lines (host/output-lines answer)}))))

(defn- verdict-of
  "The JSON object the runner printed, or nil."
  [out]
  (try (let [verdict (json/read-value out json/keyword-keys-object-mapper)]
         (when (map? verdict) verdict))
       (catch JsonProcessingException _no-verdict nil)))

(defn- replay!
  "The node version a run in which all `total` rows hold states, or its refusal."
  [node total dir]
  (let [answer (run-in! dir "node" [node "replay.cjs"])
        {:keys [replayed version failures lines]} (verdict-of (:out answer))]
    (if (= total replayed)
      version
      (refused! {:step (if failures :replay :answer)
                 :failures failures
                 :lines (vec (or lines (host/output-lines answer)))}))))

(defn- files-of [{:keys [plan texts options]} rows]
  (let [module (:module options)]
    {(str (fs/namespace-path module) ".elm") (:elm texts)
     (str worker/module-name ".elm") (worker/worker-text (name module) plan)
     "package.json" "{\"type\": \"commonjs\"}\n"
     "rows.json" (json/write-value-as-string rows)
     "replay.cjs" (slurp (io/resource runner-resource))}))

(defn- exposed-in
  "The entries of the exposing list the module `text` opens with, or nil."
  [text]
  (some->> (re-find #"^module [\w.]+ exposing\s*\(([^{}]*?)\)\s*\n\n" text)
           second
           (re-seq #"[^\s,]+")
           set))

(defn- check-exposed!
  "The module exposes what `plan` says and no more. No row can show it: with the
   constructor of a checked record in the list a caller makes values the model
   lacks, and every row still holds."
  [text plan]
  (let [expected (set (source/exposed plan))
        actual (exposed-in text)]
    (when-not (= expected actual)
      (refused! {:step :exposed
                 :lines (vec (sort (into (set/difference expected actual)
                                         (set/difference actual expected))))}))))

(defn check!
  "Compile the text of `built`, what `hive-domain.emit.web.port` describes, and
   replay it against the plan it was written from, the cases exported beside it and
   what the model answers beside them. Answers `{:host :elm :version text :node text
   :cases n :drawn n :exits n :checks n}`, or throws a refusal. `:drawn` counts the
   cases outside the check scope, and `:exits` the steps out of the state type that
   were asked: at 0 the check of the next state was never seen to refuse."
  [{:keys [compiled plan export texts] :as built}]
  (let [{:keys [elm node]} (hosts!)
        evidence (evidence/evidence compiled plan export)
        rows (vec (replay/rows plan export evidence))]
    (host/with-directory (files-of built rows)
      (fn [dir]
        (let [version (elm-version! elm dir)]
          (fs/write-text! (io/file dir "elm.json") (json/write-value-as-string (project version)))
          (compile! elm dir)
          (check-exposed! (:elm texts) plan)
          {:host :elm
           :version version
           :node (replay! node (count rows) dir)
           :cases (count (:cases export))
           :drawn (count (:cases evidence))
           :exits (count (:exits evidence))
           :checks (count rows)
           :capped? (:capped? evidence)})))))
