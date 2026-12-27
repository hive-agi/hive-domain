(ns hive-domain.adapter.malli.check
  "Malli as a `hive-domain.core.port/TypeChecker`.

   This is the only namespace of the Malli adapter that requires Malli: a
   validator is a compiled Malli schema, and `hive-domain.adapter.malli` (the
   lowering) stays library-free so a classpath with no Malli can still load the
   core.

   The validator is built exactly as `hive-domain.machine/type-validator` builds
   it today — the domain's `:types` as a registry of their `:schema` forms over
   `malli.core/default-schemas`, with scientific instrumentation off — and
   wrapped so a `type-id` the registry cannot resolve answers false for every
   value rather than throwing. An unresolvable type validates nothing; a
   validator that throws would force every call site to catch."
  (:require [hive-domain.core.port :as port]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def adapter
  "The tag of the `:opaque` types and entries this adapter keeps. The checker
   answers to the same id as the lowering: one target, two ports."
  :malli)

;; --- resolving, and refusing without an exception ----------------------------

(def ^:private options
  "The options `hive-domain.machine/type-validator` compiles with: the default
   schemas, and scientific instrumentation off."
  {:registry (m/default-schemas) ::m/disable-sci true})

(defn- registry
  "The `:types` of a DomainSpec as the Malli registry their `:schema` forms
   build."
  [types]
  (update-vals types :schema))

(defn- schema-of
  "The compiled schema of `type-id` under `types`, or nil when the registry
   cannot resolve it."
  [types type-id]
  (try
    (m/schema [:schema {:registry (registry types)} type-id] options)
    (catch #?(:clj Exception :cljs :default :cljr Exception :lpy python/Exception
              :default :default)
            _ nil)))

(defn- validator-of
  "The validator function of `type-id` under `types`, or nil."
  [types type-id]
  (when-let [schema (schema-of types type-id)]
    (m/validator schema options)))

(defn- explain-of
  "Malli's explanation of `value` against `type-id`, or nil when it validates."
  [types type-id value]
  (when-let [schema (schema-of types type-id)]
    (m/explain schema value options)))

(def checker
  "Malli as a `hive-domain.core.port/TypeChecker`."
  (reify port/TypeChecker
    (checker-id [_] adapter)
    (validator [_ types type-id]
      (if-let [validate (validator-of types type-id)]
        (fn [value]
          (try (boolean (validate value))
               (catch #?(:clj Exception :cljs :default :cljr Exception
                         :lpy python/Exception :default :default)
                       _ false)))
        (constantly false)))
    (explain [_ types type-id value]
      (try
        (explain-of types type-id value)
        (catch #?(:clj Exception :cljs :default :cljr Exception
                  :lpy python/Exception :default :default)
                e
          [{:error (or (ex-message e) (str (type e)))}])))))

(defmethod port/resolve-checker :malli
  [_]
  checker)
