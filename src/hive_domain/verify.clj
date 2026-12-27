(ns hive-domain.verify
  "Gate: every emitted DomainSpec is well-formed by hive-domain's own rules, and
   what its Malli schema GENERATES its compiled validator ACCEPTS.

   A published spec module is dependency-free data — it never requires
   hive-domain. This is where hive-domain rules on that data, so a consumer that
   does own hive-domain can call `compile-domain` and trust the result."
  (:require [hive-domain.core :as core]
            [hive-domain.module :as module]
            [malli.core :as m]
            [malli.registry :as mr]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private generate
  "malli.generator resolved lazily: it needs org.clojure/test.check, which a
   library consumer should not be forced to carry. Absent, the sample facet
   skips rather than failing the whole gate."
  (delay (try (requiring-resolve 'malli.generator/generate)
              (catch Throwable _ nil))))

(defn- registry-for
  "Types are inlined per module, so a module resolves its own refs standalone."
  [normalized]
  (mr/composite-registry (m/default-schemas)
                         (update-vals (:types normalized) :schema)))

(defn- sample-errors
  [normalized compiled]
  (if-let [generate! @generate]
    (let [options {:registry (registry-for normalized)}]
      (into []
            (keep (fn [[id definition]]
                    (try
                      (let [validate (get-in definition [:runtime :validate])
                            raw (get-in normalized [:types id :schema])
                            sample (generate! (m/schema raw options)
                                              {:size 3 :seed 42})]
                        (cond
                          (nil? validate) [id "no compiled validator"]
                          (validate sample) nil
                          :else [id (str "compiled validator rejects its own "
                                         "generated sample: " (pr-str sample))]))
                      (catch Throwable e [id (ex-message e)]))))
            (:types compiled)))
    []))

(defn check-spec
  "Verify one DomainSpec value. `:bad` empty means the module passed.

   `options` are `compile-domain` options. Sampling rules on the compiled Malli
   validators, so it runs only when the module selected the `:malli` facet."
  ([spec] (check-spec spec nil))
  ([spec options]
   (let [{:keys [valid? domain errors]} (core/check spec)]
     (if-not valid?
       {:types 0 :methods 0 :bad [[:domain-spec (vec errors)]]}
       (let [compiled (core/compile-domain domain options)
             facets (get-in compiled [:report :facets])
             malli? (contains? (set facets) :malli)]
         {:types (count (:types compiled))
          :methods (get-in compiled [:report :coverage :operations :methods])
          :facets facets
          :sampled (and malli? (some? @generate))
          :bad (if malli? (sample-errors domain compiled) [])})))))

(defn verify
  "Verify every module at or under `root`. One report map per module."
  [root]
  (mapv (fn [module]
          (merge {:module (:name module)
                  :namespace (:namespace module)
                  :version (module/version module)}
                 (try
                   (check-spec (module/read-spec module)
                               (module/compile-options module))
                   (catch Throwable e
                     {:types 0 :methods 0 :bad [[:read (ex-message e)]]}))))
        (module/discover root)))

(defn report-line
  [{:keys [namespace version types methods bad]}]
  (format "%-46s v%-10s %3d types %3d methods  %s"
          namespace (or version "?") (or types 0) (or methods 0)
          (if (seq bad) (str "✘ " (pr-str (take 3 bad))) "✔")))

(defn failed
  [reports]
  (filterv (comp seq :bad) reports))
