(ns hive-domain.contract
  "The runtime half of the emitted port contracts.

   `hive-domain.emit.contracts` emits a namespace that holds an implementation
   to its port but validates nothing by itself: it takes a validator. This
   namespace builds that validator from a DomainSpec, and runs the generative
   check that an implementation meets every triple of its port.

     validator   spec -> (fn [type value]) answering nil or a problem
     generator   spec -> (fn [type index]) answering a value of the type
     exercise    call every RPC with generated requests, report violations

   Nothing here names a port, a service or a transport: `exercise` is handed
   the emitted `rpc-contracts` table and the emitted `invoke` multimethod, so
   it depends on the data a contracts namespace exports and on nothing else."
  (:require [malli.core :as m]
            [malli.error :as me]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn type-schemas
  "Type id -> Malli schema form, for every type of `spec`."
  [spec]
  (into {} (map (fn [[id type-def]] [id (:schema type-def)])) (:types spec)))

(defn malli-options
  "Malli options whose registry resolves every type of `spec` by its id, on
   top of Malli's default schemas."
  [spec]
  {:registry (merge (m/default-schemas) (type-schemas spec))})

(defn validator
  "A `(fn [type value])` for `spec`: nil when `value` conforms to the type
   `type` names, a problem otherwise.

   The problem of a known type is Malli's humanized explanation; the problem of
   a type the spec does not declare is `{:unknown-type type}`, so a contract
   that names a missing type fails instead of passing vacuously. Explainers are
   compiled once per type and kept.

   `:read` is a `(fn [type value])` applied to the value before the schema
   rules on it, for an implementation whose values are spelled in another
   vocabulary than the spec's (`hive-domain.protojure/reader` for Protojure's).
   The contract is still the spec's: `:read` translates, it never excuses."
  ([spec] (validator spec {}))
  ([spec {:keys [read]}]
   (let [schemas (type-schemas spec)
         options (malli-options spec)
         compiled (atom {})
         explainer (fn [type]
                     (or (get @compiled type)
                         (let [explain (m/explainer type options)]
                           (swap! compiled assoc type explain)
                           explain)))]
     (fn [type value]
       (if (contains? schemas type)
         (when-let [explanation ((explainer type) (cond->> value read (read type)))]
           (or (me/humanize explanation) {:invalid type}))
         {:unknown-type type})))))

#?(:clj
   (defn generator
     "A `(fn [type index])` for `spec`: a generated value of the type `type`
      names, deterministic in `:seed` (default 0) and `index`.

      Resolved at call time: generation needs malli.generator and test.check,
      which a repository that only validates does not carry. Refuses, with
      `:hive-domain.contract/no-generator`, when they are absent."
     ([spec] (generator spec {}))
     ([spec {:keys [seed size] :or {seed 0 size 8}}]
      (let [generate (try (requiring-resolve 'malli.generator/generate)
                          (catch Exception _generator-not-on-classpath nil))
            options (malli-options spec)]
        (when-not generate
          (throw (ex-info "malli.generator and test.check are not on the classpath"
                          {:error :hive-domain.contract/no-generator})))
        (fn [type index]
          (generate type (assoc options :seed (+ seed index) :size size)))))))

(defn- call
  "One exercised call: nil when it met its triple, else a violation row."
  [{:keys [invoke impl validator response-of]} method {:keys [ensures]} request]
  (let [outcome (try {:result (invoke impl method request)}
                     (catch #?(:clj Exception :cljs :default) e {:threw e}))]
    (if-let [e (:threw outcome)]
      {:method method :phase :threw :request request
       :problem (or (ex-data e) (ex-message e))}
      (let [response (response-of (:result outcome))]
        (when (some? response)
          (when-let [problem (validator ensures response)]
            {:method method :phase :ensures :request request
             :type ensures :problem problem}))))))

(defn exercise
  "Call every RPC of `contracts` on `impl` with generated requests.

   `opts`:
     :contracts    the emitted `rpc-contracts` table (REQUIRED)
     :invoke       the emitted `invoke` multimethod (REQUIRED)
     :impl         the implementation under test (REQUIRED)
     :validator    `(fn [type value])`, see `validator` (REQUIRED)
     :generate     `(fn [type index])`, see `generator` (REQUIRED)
     :samples      calls per RPC (default 10)
     :only         a set of method ids to restrict the run to
     :response-of  reads the response message out of what the impl returned
                   (default identity); nil means there is no response to hold

   A generated request always meets the precondition, so every violation found
   is the implementation's: a response that is not the type the RPC ensures
   (`:phase :ensures`) or a call that threw (`:phase :threw`). Returns
   `{:calls n :methods n :violations [...]}`."
  [{:keys [contracts generate samples only response-of]
    :or {samples 10 response-of identity}
    :as opts}]
  (let [opts (assoc opts :response-of response-of)
        selected (cond->> (sort-by key contracts)
                   only (filter (comp only key)))
        violations (vec (for [[method triple] selected
                              index (range samples)
                              :let [violation (call opts method triple
                                                    (generate (:requires triple) index))]
                              :when violation]
                          violation))]
    {:calls (* samples (count selected))
     :methods (count selected)
     :violations violations}))

(defn conforms?
  "True when an `exercise` report made at least one call and found no
   violation. A run that called nothing proves nothing."
  [report]
  (and (pos? (:calls report)) (empty? (:violations report))))

(m/=> type-schemas [:=> [:cat :map] :map])
(m/=> malli-options [:=> [:cat :map] :map])
(m/=> conforms? [:=> [:cat :map] :boolean])
