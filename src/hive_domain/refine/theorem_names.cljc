(ns hive-domain.refine.theorem-names
  "The kernel theorem names of the side conditions of one refinement tree."
  (:require [clojure.string :as str]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- canonical
  "`x` with every map and set sorted by printed form, so equal data prints
   equal."
  [x]
  (let [by-print #(compare (pr-str %1) (pr-str %2))]
    (cond (map? x) (into (sorted-map-by by-print) (map (fn [[k v]] [k (canonical v)])) x)
          (set? x) (into (sorted-set-by by-print) (map canonical) x)
          (sequential? x) (mapv canonical x)
          :else x)))

(defn- digest
  "The first 12 hex digits of the SHA-256 of `text`; nil on ClojureScript,
   which proves nothing."
  [text]
  #?(:clj (let [bytes (.digest (java.security.MessageDigest/getInstance "SHA-256")
                               (.getBytes ^String text "UTF-8"))]
            (subs (apply str (map #(format "%02x" (bit-and % 0xff)) bytes)) 0 12))
     :cljs (do text nil)))

(def ^:dynamic *namespace-maps*
  "Whether a decision is printed with `#:ns{...}` maps before it is hashed. 0.5.3
   printed as the caller did: true for all that `clojure.main` runs, which is the
   form kept here, and false elsewhere."
  true)

(defn- printed
  "The canonical printed form of `x`, whatever the caller prints like."
  [x]
  #?(:clj (binding [*print-namespace-maps* *namespace-maps* *print-length* nil
                    *print-level* nil *print-meta* false]
            (pr-str (canonical x)))
     :cljs (pr-str (canonical x))))

(defn- decision-prefix
  "`refine_<12 hex>`: the head of the SHA-256 of the canonical printed form of
   `triple` together with the `domain` it is stated over (types, vars,
   contracts, rules). Two decisions that differ in any of them name their
   side conditions differently, so one kernel theorem name never stands for
   two statements. nil on ClojureScript."
  [domain triple]
  (some->> (digest (printed {:triple triple
                             :domain (select-keys domain [:types :vars :contracts :rules])}))
           (str "refine_")))

(defn- flat-name
  "`refine_<hash>_s_1_assign` for `:refine/s.1.assign`."
  [prefix id]
  (str prefix "_" (str/replace (name id) #"[^A-Za-z0-9]" "_")))

(defn by-id
  "Side condition id -> its theorem name, a symbol, for the `ids` of `triple`
   over `domain`; empty on ClojureScript. A kernel name is flat, so the effect
   conditions of `:a-b/c` and `:a/b-c` would have one name: ids that share one
   each get a digest of the id after it."
  [domain triple ids]
  (if-let [prefix (decision-prefix domain triple)]
    (let [flat (into {} (map (juxt identity #(flat-name prefix %))) ids)
          uses (frequencies (vals flat))]
      (into {}
            (map (fn [[id named]]
                   [id (symbol (if (< 1 (uses named)) (str named "_" (digest (str id))) named))]))
            flat))
    {}))
