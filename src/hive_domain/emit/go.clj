(ns hive-domain.emit.go
  "Emitter :go/core: a dependency-free Go package from one compiled DomainSpec
   machine over integers, booleans and enums.

   `render` answers `{:status :rendered :emitter :go/core :files {name text}
   ...}` with two files: the core (records with checked constructors, one
   Refusal / Enabled / update / step function per transition, one predicate
   per invariant) and a table-driven test replaying every case
   `hive-domain.case-export/export-cases` exports. A machine outside the slice
   answers `{:status :unsupported :reason ...}` and no text.

   What the header claims, and nothing more: the cases are exhaustive over
   the CHECK SCOPE (the declared `:state-domain` and `:input-domain`); the Go
   functions are the same expressions for every value of the TYPE (the run-time
   contract, checked by `Validate` and the `New` constructors); no int64
   operation overflows over the type bounds (interval proof); and, per
   transition, `exhaustive up to order` only when `order/order-clause` holds."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [hive-domain.case-export :as case-export]
            [hive-domain.emit.go.claims :as claims]
            [hive-domain.emit.go.gate :as gate]
            [hive-domain.emit.go.plan :as plan]
            [hive-domain.emit.go.replay :as replay]
            [hive-domain.emit.go.source :as source]
            [hive-domain.fs :as fs]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- dense?
  "True when the sorted distinct integers `xs` are every integer between
   their first and last."
  [xs]
  (= (count xs) (inc (- (last xs) (first xs)))))

(defn- span
  "The check scope of one field over `values`, exactly: `a..b` only for a
   dense integer range, else the distinct values (`{0, 3}`); non-integers as
   `a|b`."
  [values]
  (let [distinct-values (sort (distinct values))]
    (cond
      (not (every? integer? distinct-values)) (str/join "|" (sort (map pr-str distinct-values)))
      (and (< 1 (count distinct-values)) (dense? distinct-values))
      (str (first distinct-values) ".." (last distinct-values))
      :else (str "{" (str/join ", " distinct-values) "}"))))

(defn- scope-line [label record values]
  (str label " " (str/join ", " (map (fn [{:keys [key]}]
                                      (str (name key) " " (span (map key values))))
                                    (:fields record)))))

(defn- order-line [{:keys [id]} {:keys [holds? reason realised required]}]
  (str (subs (str id) 1) ": "
       (if holds?
         (str "exhaustive up to order (" realised " of " required " order patterns)")
         (str "exhaustive over the check scope only (" (name reason)
              (when required (str ", " realised " of " required " order patterns")) ")"))))

(defn- transition-scope-lines
  "The check scope of one transition: its state and input fields over the
   cases exported for it."
  [t cases]
  [(str (subs (str (:id t)) 1) " check scope (" (count cases)
        " cases; the states reachable from :initial x the input domain):")
   (str "  " (scope-line "state" (:state-record t) (map :state cases)))
   (str "  " (scope-line "input" (:input-record t) (map :input cases)))])

(def ^:private established-text
  "The printed form of each claim of `claims/established`."
  {:replays-every-case-of-the-check-scope
   ["- every case of the check scope is replayed by the generated test;"]
   :same-expression-for-every-value-of-the-type
   ["- each function is the model's expression for every value of the type;"
    "  Validate and the New constructors enforce the type limits at run time;"]
   :no-int64-overflow-over-the-type
   ["- no int64 operation overflows for any value of the type (interval proof);"]
   :type-is-the-contract
   ["- a next state inside the type but outside the check scope is NOT refused:"
    "  the type is the contract, the check scope is where cases come from."]})

(defn header-lines
  "The header of the core file: the printing of `claims` (see
   `hive-domain.emit.go.claims/decide`), and nothing it does not hold."
  [go-plan {:keys [header model-hash established transitions]}]
  (concat
   [(str "Machine " (subs (str (:machine header)) 1) " of " (subs (str (:domain-id header)) 1)
         " " (:domain-version header) ".")
    (str "model-hash " model-hash " (types, initial, transitions, refusals read)")
    (str "case-table hash " (:spec-hash header) " (case-export spec-hash)")
    (str "Cases: " (:count header) ", exhaustive over the check scope: " (:exhaustive? header) ".")
    ""]
   (mapcat #(transition-scope-lines %1 (:cases %2)) (:transitions go-plan) transitions)
   ["" "Established:"]
   (mapcat established-text established)
   ["" "Per transition:"]
   (map #(str "- " (order-line %1 (:order %2))) (:transitions go-plan) transitions)))

(defn- file-stem [machine-id opts]
  (or (:file-stem opts) (str/replace (name machine-id) #"[^A-Za-z0-9]+" "_")))

(defn- refusal-data
  "The `{:status :unsupported ...}` answer of the refusal `e`: the emitter's
   own refusals as they are; a refusal of `hive-domain.case-export` (its
   `:error` is a keyword of that namespace) wrapped as
   :go/case-export-refused. Anything else is a fault and is rethrown."
  [e]
  (let [data (ex-data e)
        error (:error data)]
    (cond
      (= :unsupported (:status data)) data
      (and (qualified-keyword? error) (= "hive-domain.case-export" (namespace error)))
      (merge (dissoc data :error)
             {:status :unsupported :reason :go/case-export-refused :emitter :go/core
              :case-export-error error :message (ex-message e)})
      :else (throw e))))

(defn render
  "Render machine `machine-id` of `compiled` (the output of
   `hive-domain.core/compile-domain`, nothing else) as a Go package. `opts`:
   `:package` (required), `:refusals` `{transition-id [refusal-id ...]}` as
   `export-cases` takes it, `:file-stem` (default the machine name), `:limit`
   (the export's exploration limit). Answers `{:status :rendered :emitter
   :go/core :package :files {\"<stem>.go\" core \"<stem>_test.go\" test}
   :order-clauses [...] :export-header {...}}`, or `{:status :unsupported
   :reason ...}` with no text."
  [compiled machine-id opts]
  (try
    (let [go-plan (plan/machine-plan compiled machine-id opts)
          export (case-export/export-cases compiled machine-id (select-keys opts [:refusals :limit]))
          decided (claims/decide compiled machine-id {:go-plan go-plan :export export
                                                      :refusals (:refusals opts)})
          stem (file-stem machine-id opts)]
      {:status :rendered :emitter :go/core :machine machine-id :package (:package opts)
       :files {(str stem ".go") (source/core-file
                                 (assoc go-plan :header-lines (header-lines go-plan decided)))
               (str stem "_test.go") (replay/test-file
                                      (assoc go-plan :model-hash (:model-hash decided)) export)}
       :order-clauses (mapv #(assoc (:order %) :transition (:id %)) (:transitions decided))
       :export-header (:header export)})
    (catch clojure.lang.ExceptionInfo e
      (refusal-data e))))

(defn- gated
  "`result` with the Go gate's verdict on its files (`:gate` OK line), or the
   gate's refusal; a refusal passes through unchanged."
  [result]
  (if (= :rendered (:status result))
    (try (assoc result :gate (gate/check! (:package result) (:files result)))
         (catch clojure.lang.ExceptionInfo e (refusal-data e)))
    result))

(defn emit!
  "Render, run the Go gate (parse, gofmt, type-check with the core's own
   test) over the files, and only then write them under `dir`; answers the
   render result with `:written [path ...]` in place of the texts, or the
   refusal with nothing written."
  [compiled machine-id opts dir]
  (let [result (gated (render compiled machine-id opts))]
    (if (= :rendered (:status result))
      (-> result
          (dissoc :files)
          (assoc :status :emitted
                 :written (mapv (fn [[file-name text]] (str (fs/write-text! (io/file dir file-name) text)))
                                (sort (:files result)))))
      result)))
