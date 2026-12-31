(ns hive-domain.recife-port
  "The model-check port of a prove run: recife through hive-recife.

   hive-domain LOWERS a machine to recife components (`hive-domain.emit.recife`)
   and hive-recife runs them and answers a normalised ModelCheckResult
   `{:status :ok|:fail|:skip :details ..}` with the counterexample trace. No TLA+
   is written and no TLC output is parsed here.

   Neither recife nor hive-recife is a dependency. `port` answers a function
   when both resolve and `hive-domain.tools/unavailable` when not, so a bundle
   says the checker was absent instead of passing silently.

   Recife AOT-compiles a loaded namespace by name, so the lowered namespace is
   written under `class-dir`, a directory on the classpath (`classes/`, created
   before the JVM starts, as the :recife-test alias requires)."
  (:require [clojure.java.io :as io]
            [hive-domain.emit.recife :as emit]
            [hive-domain.fs :as fs]
            [hive-domain.model :as model]
            [hive-domain.tools :as tools]
            [malli.core :as m]
            [hive-domain.tlc-turn :as tlc-turn]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def unavailable-reason
  "Why `port` answers unavailable; stable text, safe to record in a bundle."
  "recife and hive-recife are not on the classpath; add the :recife-test alias")

(def ^:private run-options
  "Recife options of a check: one worker, local, and no deadlock check, because
   a machine with a final state is not defective."
  {:run-local true :workers 1 :no-deadlock true})

(defn- lowered-namespace
  "A namespace symbol for machine `id`, unique per call so a re-run never
   reuses a stale load."
  [id]
  (symbol (str "hive-domain.recife-prove." (name id) "-" (System/nanoTime))))

(defn- lowered-source
  "Source text of machine `id`'s recife namespace `ns-sym`, without the
   components of the `excluded` laws."
  [artifact id ns-sym excluded]
  (let [machine (assoc (get-in artifact [:machines id]) :name id)
        keep-law (fn [laws] (vec (remove (comp (set excluded) :id) laws)))]
    (emit/render ns-sym 'hive-domain.prove machine
                 (-> (model/plan machine)
                     (update :invariants keep-law)
                     (update :liveness keep-law)))))

(defn- load-model-spec!
  "Write the lowered namespace under `class-dir`, load it, and answer its
   `model-spec` (a hive-recife ModelSpec)."
  [^java.io.File class-dir ns-sym source]
  (let [file (io/file class-dir (str (fs/namespace-path ns-sym) ".cljc"))]
    (fs/write-text! file source)
    (require ns-sym :reload)
    ((ns-resolve ns-sym 'model-spec))))

(defn- options-of
  "The options a check of `spec` runs with: the port's defaults under the
   options the lowered spec carries (`:opts`), which win."
  [spec]
  (merge run-options (:opts spec)))

(defn- without-replay
  "`component`, a temporal property typed so that recife does not evaluate it
   again over an endless run. That evaluation throws under the Malli hive-domain
   uses, and the counterexample is lost with it. TLC checks both types alike."
  [component]
  (cond-> component
    (= :recife.core/Property (type component))
    (vary-meta assoc :type :recife.core/ActionProperty)))

(defn- run-fn
  "The recife run function of hive-recife's `check!`, run with `options`."
  [run-model options]
  (fn [{:keys [init-state components]}]
    (run-model init-state (into #{} (map without-replay) components) options)))

(defn- quietly
  "The answer of `run`, a function of no arguments, without what it prints:
   tla-edn prints its whole operator map before a model check. When `run`
   throws, what it printed is shown first."
  [run]
  (let [printed (java.io.StringWriter.)]
    (try
      (binding [*out* printed] (run))
      (catch Throwable error
        (print (str printed))
        (flush)
        (throw error)))))

(defn check!
  "Model-check machine `id` of `artifact`: a hive-recife ModelCheckResult,
   with the recife `:options` the run used. `class-dir` is where the lowered
   namespace is written; `check` and `run-model` are hive-recife's `check!`
   and recife's `run-model`. With `excluded` law ids, those laws' components
   are left out of the run (the re-check after a refutation). What the run
   prints is shown only when it throws. One check runs at a time in a process;
   one that cannot start answers `hive-domain.tlc-turn/busy`."
  ([ports artifact id] (check! ports artifact id []))
  ([{:keys [class-dir check run-model]} artifact id excluded]
   (tlc-turn/alone
    (fn []
      (let [ns-sym (lowered-namespace id)
            spec (load-model-spec! class-dir ns-sym
                                   (lowered-source artifact id ns-sym excluded))
            options (options-of spec)]
        (assoc (quietly #(check spec (run-fn run-model options))) :options options))))))

(defn port
  "A `(fn [artifact machine-id])` -> ModelCheckResult when recife and
   hive-recife are on the classpath, else `(tools/unavailable reason)`."
  ([] (port (io/file "classes")))
  ([class-dir]
   (let [fns (tools/resolve-ports {:check 'hive-recife.core/check!
                                   :run-model 'recife.core/run-model})]
     (if fns
       (partial check! (assoc fns :class-dir (io/file class-dir)))
       (tools/unavailable unavailable-reason)))))

(m/=> quietly [:=> [:cat fn?] :any])

(m/=> check! [:function
              [:=> [:cat :map :map :qualified-keyword] :map]
              [:=> [:cat :map :map :qualified-keyword [:sequential :keyword]] :map]])
