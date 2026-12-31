(ns hive-domain.emit.web.js.gate
  "The gate of a generated JavaScript core: write both printed forms beside the
   replay rows in a directory of `hive-domain.emit.web.host`, replay the JavaScript
   form with node and the TypeScript form with deno, and let the TypeScript compiler
   in deno check the types of both. Where there is a bun it replays both forms too:
   node and deno run them on V8, bun on JavaScriptCore, the engine of Safari.

   A separate stratum because it is an effect. It answers, never passes
   silently: a missing node or deno is :js/gate-unavailable, a missing bun is said
   in the answer, a run past its bound is :js/gate-timeout, and :js/gate-refused
   names the step: :load when a module does not load, :replay when a row does not
   hold, :answer when the host ends without saying how many rows it ran, :types
   when a type is wrong. The first three name the `:form` and the `:host`.

   The TypeScript form is not run with node: a node built without its type
   stripper, as some distributions ship it, cannot load a .ts file."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [hive-domain.emit.web.evidence :as evidence]
            [hive-domain.emit.web.host :as host]
            [hive-domain.emit.web.js.replay :as replay]
            [hive-domain.emit.web.port :as port]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def runner-resource "hive_domain/emit/web/js/replay.mjs")

(defn- refused! [context]
  (port/refuse! :js/core :js/gate-refused context))

(defn hosts!
  "`{:node path :deno path :bun path}`, or a refusal that names the missing program.
   `:bun` is nil where there is none."
  []
  {:node (host/program! :js/core "node")
   :deno (host/program! :js/core "deno")
   :bun (host/program-path "bun")})

(defn run-in!
  "Run `argv` in `dir` for the emitter `emitter-id`, deno's cache kept inside it
   and bun's switched off."
  [emitter-id dir context argv]
  (host/run-program! emitter-id
                     (into ["env" (str "DENO_DIR=" (io/file dir "deno")) "DENO_NO_UPDATE_CHECK=1"
                            "BUN_RUNTIME_TRANSPILER_CACHE_PATH=0" "DO_NOT_TRACK=1" "NO_COLOR=1"]
                           argv)
                     dir context))

(defn- failure-count [out]
  (some->> (re-find #"(?m)^failures (\d+)$" out) second parse-long))

(defn- replay!
  "The host and version that answered `total` rows for the `form`, or a refusal."
  [dir total [host form argv]]
  (let [{:keys [exit out] :as answer} (run-in! :js/core dir {:form form :host host :step :replay} argv)
        [_ replayed version] (re-matches #"replayed (\d+) (\S+ \S+)" (str/trim out))]
    (if (and (zero? exit) (= (str total) replayed))
      version
      (refused! {:form form :host host :step (case (long exit) 2 :load 3 :replay :answer)
                 :failures (failure-count out) :lines (host/output-lines answer)}))))

(defn- runs
  "Who replays which form in `dir`, as `[host form argv]`."
  [{:keys [node deno bun]} dir]
  (cond-> [[:node :js [node "replay.mjs" "./core.js"]]
           [:deno :ts [deno "run" "--no-remote" "--no-prompt" (str "--allow-read=" dir)
                       "replay.mjs" "./core.ts"]]]
    bun (conj [:bun :js [bun "--no-install" "replay.mjs" "./core.js"]]
              [:bun :ts [bun "--no-install" "replay.mjs" "./core.ts"]])))

(defn- replay-all!
  "`{host version}` of the `programs` that replayed `total` rows in `dir`."
  [dir total programs]
  (reduce (fn [versions [host :as run]] (assoc versions host (replay! dir total run)))
          {} (runs programs dir)))

(defn- check-types! [dir deno]
  (let [{:keys [exit] :as answer}
        (run-in! :js/core dir {:step :types}
                 [deno "check" "--no-remote" "--check-js" "core.ts" "core.js"])]
    (when-not (zero? exit)
      (refused! {:step :types :lines (host/output-lines answer)}))))

(defn- files-of [{:keys [js ts]} row-texts]
  {"package.json" "{\"type\": \"module\"}\n"
   "rows.mjs" (replay/rows-module row-texts)
   "replay.mjs" (slurp (io/resource runner-resource))
   "core.js" js
   "core.ts" ts})

(defn check!
  "Replay `texts`, `{:js text :ts text}`, against the `plan` they were written
   from, the `export` of its machine and what the model `compiled` answers beside
   it, and check their types. Answers `{:hosts {:js \"node ..\" :ts \"deno ..\" :bun
   \"bun ..\"} :types :checked :cases n :drawn n :exits n :checks n :capped? bool}`,
   `:checks` for each form, or throws a refusal. `:bun` ran both forms, and is
   `:absent` where there is none. `:drawn` counts the steps asked from outside the
   check scope, `:exits` those out of the state type: at 0 the check of the next
   state was never seen to refuse. `:capped?` is true when the near cases reached
   `hive-domain.emit.web.probe/near-cases-limit` and the search stopped there."
  [texts compiled plan export]
  (let [programs (hosts!)
        evidence (evidence/evidence compiled plan export)
        row-texts (vec (replay/rows plan export evidence))
        total (count row-texts)]
    (host/with-directory (files-of texts row-texts)
      (fn [dir]
        (let [versions (replay-all! dir total programs)]
          (check-types! dir (:deno programs))
          {:hosts {:js (:node versions) :ts (:deno versions) :bun (:bun versions :absent)}
           :types :checked :cases (count (:cases export))
           :drawn (count (:cases evidence)) :exits (count (:exits evidence))
           :checks total :capped? (:capped? evidence)})))))
