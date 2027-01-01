(ns hive-domain.emit.web.python.gate
  "The gate of a generated Python core: write it beside the replay rows in a
   directory of `hive-domain.emit.web.host` and run `python3 -I` there once.

   A separate stratum because it is an effect. It answers, never passes silently:
   no python3 is :python/gate-unavailable, a run past its bound is
   :python/gate-timeout, and :python/gate-refused names the step: :load when the
   module does not load or loads with a warning, :replay when a row does not hold,
   :answer when Python ends without a verdict on every row. A Python older than
   `source/oldest-python` is :python/gate-unavailable with :needs; a module whose
   first package is a module of Python's standard library is
   :python/invalid-module, since from_wire or `-m core` would import it.

   `-I` keeps the environment variables, the user's packages and the current
   directory out of the run. The annotations are not checked."
  (:require [clojure.java.io :as io]
            [hive-domain.emit.web.host :as host]
            [hive-domain.emit.web.port :as port]
            [hive-domain.emit.web.python.replay :as replay]
            [jsonista.core :as json]
            [hive-domain.emit.web.evidence :as evidence]
            [hive-domain.emit.web.python.module :as module]
            [hive-domain.emit.web.python.source :as source])
  (:import [com.fasterxml.jackson.core JsonProcessingException]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def runner-resource "hive_domain/emit/web/python/replay.py")

(defn python!
  "The path of `python3`, or the refusal that names it."
  []
  (host/program! :python/core "python3"))

(defn- verdict-of
  "The JSON object the runner printed, or nil."
  [out]
  (try (let [verdict (json/read-value out json/keyword-keys-object-mapper)]
         (when (map? verdict) verdict))
       (catch JsonProcessingException _no-verdict nil)))

(defn- version!
  "The Python version a passed run of `total` rows states, or the refusal of the
   emitter `emitter-id`."
  [emitter-id total module {:keys [out] :as answer}]
  (let [{:keys [replayed version step failures lines]} (verdict-of out)]
    (cond
      (= total replayed) version
      (= "version" step) (port/refuse! emitter-id :python/gate-unavailable
                                       {:program "python3" :version version
                                        :needs source/oldest-python})
      (= "module" step) (port/refuse! emitter-id :python/invalid-module
                                      {:module module :lines lines})
      :else (port/refuse! emitter-id :python/gate-refused
                          {:step (if step (keyword step) :answer)
                           :failures failures
                           :lines (vec (or lines (host/output-lines answer)))}))))

(defn replay!
  "Run `replay.py`, one of `files` `{name text}`, beside the others, and answer the
   Python version it states once it has replayed `total` rows. Throws the refusal
   of the emitter `emitter-id`, which writes `module`."
  [emitter-id module total files]
  (let [python (host/program! emitter-id "python3")
        argv [python "-I" "-B" "-X" "utf8" "-W" "error" "replay.py"
              source/oldest-python (module/top-package module)]]
    (host/with-directory files
      #(version! emitter-id total module (host/run-program! emitter-id argv % {})))))

(defn check!
  "Replay the text of `built`, what `hive-domain.emit.web.port/ICoreEmitter` hands
   its gate, against the export and what the model answers beside it. Answers
   `{:host :python :version text :cases n :drawn n :exits n :checks n}`, or throws
   a refusal. `:drawn` counts the steps asked from outside the check scope, `:exits`
   those out of the state type: at 0 the check of the next state was never seen to
   refuse."
  [{:keys [compiled texts plan export options]}]
  (python!)
  (let [evidence (evidence/evidence compiled plan export)
        rows (vec (replay/rows plan export evidence))]
    {:host :python
     :version (replay! :python/core (:module options) (count rows)
                       {"core.py" (:python texts)
                        "rows.json" (json/write-value-as-string rows)
                        "replay.py" (slurp (io/resource runner-resource))})
     :cases (count (:cases export))
     :drawn (count (:cases evidence))
     :exits (count (:exits evidence))
     :checks (count rows)
     :capped? (:capped? evidence)}))
