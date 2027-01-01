(ns hive-domain.autonomous.operation
  "A compiled domain operation as an agent tool: its signatures are the input,
   its handler runs, and its declared output type and law judge the result."
  (:require [autonomous.domain.answer :as answer]
            [autonomous.thenable :as thenable]
            [hive-domain.autonomous.input :as input]
            [hive-domain.tools :as tools]
            [malli.error :as me]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn runnable?
  "True when every method of compiled `operation` names a handler. One without
   would swallow calls a later method accepts, so the operation is no tool."
  [operation]
  (every? :handler (:methods operation)))

(defn- handler-var
  "The var handler symbol `sym` names, or nil. One without a namespace names
   none."
  [sym]
  (when (qualified-symbol? sym) (tools/resolve-port sym)))

(defn- handler-vars
  "Ok of handler symbol -> var for every method of `operation`, or a refusal
   naming the handlers that do not resolve."
  [{:keys [id methods]}]
  (let [vars (into {} (map (juxt :handler (comp handler-var :handler))) methods)
        missing (vec (sort (keep (fn [[handler v]] (when-not v handler)) vars)))]
    (if (seq missing)
      (answer/refusal :hive-domain/unresolved-handler
                      (str "operation " id " names handlers that do not resolve: " (pr-str missing))
                      {:operation id :handlers missing})
      (answer/ok vars))))

(defn- output-problem
  "A refusal when `output` is not of the type the method declares."
  [types {operation-id :id} {type-id :output} output]
  (let [{:keys [validate explain]} (get-in types [type-id :runtime])]
    (when-not (validate output)
      (answer/refusal :hive-domain/output-mismatch
                      (str operation-id " ran, but its result is not a " type-id)
                      {:operation operation-id :output type-id
                       :problems (me/humanize (explain output))}))))

(defn- law-problem
  "A refusal when the method's law does not hold of the call."
  [{operation-id :id} {:keys [law runtime signature]} arguments output]
  (when-let [relation (:relation runtime)]
    (when-not (relation (if (= 1 (count signature)) (first arguments) arguments) output)
      (answer/refusal :hive-domain/law-violated
                      (str operation-id " ran, but its result breaks law " law)
                      {:operation operation-id :law law}))))

(defn- run
  "The handler's result, or the refusal of what the domain says is wrong with
   the call or with the result. A result still being computed, as a future, is
   checked once it is there."
  [types {:keys [id] :as operation} vars arguments]
  (if-let [method (some-> arguments ((get-in operation [:runtime :dispatch])))]
    (let [checked (fn [output]
                    (if-let [problem (or (output-problem types operation method output)
                                         (law-problem operation method arguments output))]
                      (answer/complete problem)
                      output))
          output (apply (get vars (:handler method)) arguments)]
      (if (thenable/thenable? output) (thenable/chain output checked) (checked output)))
    (answer/complete
     (answer/refusal :hive-domain/no-method
                     (str "no method of " id " takes these arguments together")
                     {:operation id :signatures (:dispatch operation)}))))

(defn- described-output
  "The `:output` entry of the tool: only an object can be advertised, since
   that is what an agent's structured result is."
  [types {:keys [methods]}]
  (let [schemas (mapv #(input/schema-of types %) (distinct (map :output methods)))]
    (when (and (= 1 (count schemas)) (input/object-schema? (first schemas)))
      {:output (first schemas)})))

(defn tool
  "Ok of `[id ToolSpec]` for compiled `operation`, with `override` merged in,
   or a refusal when a handler does not resolve."
  [types {:keys [id doc methods dispatch] :as operation} override]
  (answer/let-answer [vars (handler-vars operation)]
    (let [{:keys [schema arguments]} (input/of-signatures types dispatch)]
      (answer/ok
       [id (merge {:description (or doc (some :doc methods) (str "Domain operation " id "."))
                   :input schema
                   :handler (fn [args _grant] (run types operation vars (arguments args)))}
                  (described-output types operation)
                  override)]))))
