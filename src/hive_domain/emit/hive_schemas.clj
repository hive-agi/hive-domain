(ns hive-domain.emit.hive-schemas
  "Render a DomainSpec's :hive-schemas facet as a generated test namespace.

   The facet already carries one verification plan per operation. This emitter
   turns them into hive-schemas Plan values and lets hive-schemas.emit render
   them, so the synthesis macro, its option keys and the facet set have ONE
   definition rather than a copy here.

   hive-schemas is an optional dependency: this namespace resolves its RENDERER
   (hive-schemas.emit, hive-schemas.plan) at call time, so it loads, and ships
   AOT, without it. The emitted namespace requires the TARGET
   (hive-schemas.test), which hive-domain never loads -- the same split
   emit.recife and emit.typed keep."
  (:require [clojure.java.io :as io]
            [hive-domain.core :as domain]
            [hive-domain.fs :as fs]
            [hive-domain.module :as module]))

(defn- plan* [& args] (apply (requiring-resolve 'hive-schemas.plan/plan) args))
(defn- plan->form* [& args] (apply (requiring-resolve 'hive-schemas.emit/plan->form) args))
(defn- render-ns* [& args] (apply (requiring-resolve 'hive-schemas.emit/render-ns) args))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn target-namespace
  "Test namespace for a module: `<:namespace>.generated-test` unless its
   domain-gen.edn names one under `:hive-schemas :namespace`."
  [{:keys [config]}]
  (or (get-in config [:hive-schemas :namespace])
      (symbol (str (:namespace config) ".generated-test"))))

(defn spec-symbol
  "The generated spec var for a module: `<:namespace>/spec`."
  [{:keys [config]}]
  (symbol (str (:namespace config)) "spec"))

(defn relation-symbol
  "Name of the def binding `law-id`'s relation predicate."
  [law-id]
  (symbol (str (name law-id) "-relation")))

(defn facets
  "Every READY :hive-schemas facet in `artifact`, ordered by operation id.

   A facet that is not `:ready` is skipped: the compiler reports why, and half a
   plan renders a namespace that will not load."
  [artifact]
  (->> (:operations artifact)
       (sort-by key)
       (keep (fn [[_ operation]]
               (let [facet (:hive-schemas operation)]
                 (when (= :ready (:status facet)) facet))))
       vec))

(defn laws
  "Law ids the ready facets name as their relation, in emission order."
  [artifact]
  (into [] (comp (keep (comp :relation :options)) (distinct)) (facets artifact)))

(defn plans
  "One hive-schemas Plan per ready facet.

   The facet's `:relation` names a LAW; the emitted namespace binds that law's
   predicate to a def, so the plan's `:rel` is that def's symbol. Provenance is
   `:compiled` -- these plans were lowered from a DomainSpec, not written."
  [artifact]
  (mapv (fn [{:keys [name subject options]}]
          (let [relation (:relation options)]
            (plan* name subject
                       (cond-> (assoc (dissoc options :relation) :provenance :compiled)
                         relation (assoc :rel (relation-symbol relation))))))
        (facets artifact)))

(defn- macro-agreement-violation
  "nil when hive-schemas renders `facet`'s plan with the macro the facet names;
   else a message naming both.

   The facet declares :macro and hive-schemas.emit decides what it actually
   emits. If those drift, the generated namespace calls a macro nobody defines,
   which is precisely the divergence rendering through one lever is meant to
   prevent."
  [facet p]
  (let [rendered (first (plan->form* p))]
    (when-not (= rendered (:macro facet))
      (str "facet " (:name facet) " declares " (:macro facet)
           " but hive-schemas.emit renders " rendered))))

(defn violations
  "Messages for every ready facet whose declared macro disagrees with what
   hive-schemas.emit renders; empty when they agree."
  [artifact]
  (into [] (keep identity) (map macro-agreement-violation (facets artifact) (plans artifact))))

(defn preamble
  "Forms the generated namespace needs before any plan expands: the spec install,
   then one relation predicate def per law the plans name."
  [artifact spec-sym]
  (into [(list 'hive-domain.core/install! spec-sym)]
        (map (fn [law-id]
               (list 'def (relation-symbol law-id)
                     (list 'hive-domain.core/relation-predicate spec-sym law-id))))
        (laws artifact)))

(defn render
  "Source text for `module`'s generated test namespace.

   Throws :emit/macro-drift when a facet's declared macro disagrees with what
   hive-schemas renders."
  [module artifact]
  (when-let [bad (seq (violations artifact))]
    (throw (ex-info "hive-schemas facet disagrees with hive-schemas.emit"
                    {:error :emit/macro-drift :violations (vec bad)})))
  (let [spec-sym (spec-symbol module)]
    (render-ns*
     {:ns       (target-namespace module)
      :doc      (str "Generated verification suite for "
                     (:namespace (:config module)) ".")
      :requires [['hive-domain.core :as 'domain] [(symbol (namespace spec-sym))]]
      :preamble (preamble artifact spec-sym)
      :plans    (plans artifact)})))

(defn emit!
  "Write `module`'s generated hive-schemas test namespace. Returns a summary.

   Compiles through the `:hive-schemas` facet alone -- the plans are all this
   emitter reads, whatever else the module selects."
  [module]
  (let [spec     (module/read-spec module)
        artifact (domain/compile-domain spec {:facets [:hive-schemas]})
        target   (target-namespace module)
        file     (io/file (module/output-dir module)
                          (str (fs/namespace-path target) ".clj"))]
    {:module      (:name module)
     :namespace   target
     :plans       (count (plans artifact))
     :output-file (fs/write-text! file (render module artifact))}))
