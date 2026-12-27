(ns hive-domain.fs
  "Deterministic file primitives shared by every emitter.

   Emitted output must be byte-identical across runs: a drift gate that
   regenerates and diffs is only meaningful when regeneration is stable."
  (:require [clojure.edn :as edn]
            [clojure.pprint :as pprint]
            [clojure.string :as str])
  (:import [java.io File]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn pprint-str
  "Pretty-printed EDN text for `value`."
  [value]
  (with-out-str (pprint/pprint value)))

(defn code-str
  "Pretty-printed text for `form` using the code dispatch, so emitted source
   reads as Clojure rather than as data."
  [form]
  (with-out-str (pprint/write form :dispatch pprint/code-dispatch)))

(defn namespace-path
  "Relative source path for a namespace name, without an extension."
  [namespace]
  (-> (str namespace)
      (str/replace "-" "_")
      (str/replace "." "/")))

(defn ensure-parent!
  ^File [^File file]
  (when-let [parent (.getParentFile file)]
    (.mkdirs parent))
  file)

(defn write-text!
  "Write `content` to `file`, creating parents. Returns the canonical path."
  [^File file content]
  (ensure-parent! file)
  (spit file content)
  (.getCanonicalPath file))

(defn write-edn!
  [^File file value]
  (write-text! file (pprint-str value)))

(defn read-edn-file
  "Parsed EDN from `file`, or `{}` when it does not exist or holds no form
   (empty, or only comments). Malformed or trailing forms report the path and
   reader line."
  [^File file]
  (if (.isFile file)
    (with-open [reader (clojure.lang.LineNumberingPushbackReader. (java.io.FileReader. file java.nio.charset.StandardCharsets/UTF_8))]
      (let [eof (Object.)
            opts {:eof eof}]
        (try
          (let [value (edn/read opts reader)]
            (cond
              (identical? value eof) {}
              (identical? eof (edn/read opts reader)) value
              :else (throw (ex-info "Expected one EDN form" {}))))
          (catch Exception e
            (let [path (.getPath file)
                  line (max 1 (.getLineNumber reader))]
              (throw (ex-info (str path ":" line ": " (ex-message e))
                              {:error ::invalid-edn :file path :line line} e)))))))
    {}))

(defn deep-merge
  [left right]
  (cond
    (and (map? left) (map? right))
    (merge-with deep-merge left right)

    (and (set? left) (set? right))
    (into left right)

    :else right))

(defn indent-form
  "Indent every line of `source` by two spaces."
  [source]
  (->> (str/split-lines (str/trimr source))
       (map #(str "  " %))
       (str/join "\n")))
