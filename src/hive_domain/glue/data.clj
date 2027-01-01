(ns hive-domain.glue.data
  "Plain EDN values: what a glue plan, state or journal row may hold.")

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- edn-scalar? [x]
  (some #(% x) [nil? boolean? keyword? string? char? uuid? integer? decimal? float? ratio?]))

(def driver-id
  "The driver contract a journal row names as its :driver."
  :hive-domain.glue/driver-v2)

(def ^:private nesting-limit
  "Most collections one inside the other in a plain value."
  256)

(defn- copied
  "`x` without metadata, its parts copied by `copy`."
  [copy x]
  (cond
    (and (map? x) (not (record? x))) (into {} (map (fn [[k v]] [(copy k) (copy v)])) x)
    (vector? x) (mapv copy x)
    (set? x) (into #{} (map copy) x)
    (list? x) (apply list (map copy x))
    (symbol? x) (with-meta x nil)
    (edn-scalar? x) x
    :else (throw (ex-info "Input must be finite plain EDN" {:error ::not-edn}))))

(defn- within
  "Copy `x`, which may hold `room` collections one inside the other."
  [room x]
  (when (and (coll? x) (zero? room))
    (throw (ex-info "Input is nested too deep" {:error ::too-deep :limit nesting-limit})))
  (copied (partial within (dec room)) x))

(defn plain
  "Copy finite EDN values without metadata, at most 256 collections deep. Do
   not put opaque objects, records, lazy sequences or mutable dates in the
   journal."
  [x]
  (within nesting-limit x))
