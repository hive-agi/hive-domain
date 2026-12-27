(ns hive-domain.emit.web.js.form
  "The two printed forms of one ES module: `:ts`, TypeScript whose types a host
   can strip, and `:js`, the same statements with the types in JSDoc comments.
   Pure text, with no knowledge of a plan.

   A type is TypeScript text in both forms, since JSDoc braces hold the same
   syntax. FORM is `:js` or `:ts` and is always the first argument."
  (:require [clojure.string :as str]
            [hive-domain.emit.web.names :as names]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def extensions
  "`{form file-extension}`."
  {:js "js" :ts "ts"})

(defn- without-end
  "`text` as it can stand in a block comment."
  [text]
  (str/replace text "*/" "*\\/"))

(defn- without-tags
  "`text` with no JSDoc tag in it: an `@` after a backslash starts none."
  [text]
  (str/replace text "@" "\\@"))

(defn doc
  "A block comment of `text-lines`, plain text, and then the JSDoc `tags`."
  ([text-lines] (doc text-lines nil))
  ([text-lines tags]
   (names/lines
    (concat ["/**"]
            (map #(str/trimr (str " * " (without-end %)))
                 (concat (map without-tags text-lines) tags))
            [" */"]))))

(defn- indented
  "`text` with every line moved in. Only a newline ends a line: a string literal
   may hold U+2028."
  [text]
  (str/replace text #"(?md)^(?=.)" "  "))

(defn- signature-lines
  "The JSDoc tags of a function."
  [params returns]
  (conj (mapv (fn [[param type]] (str "@param {" type "} " param)) params)
        (str "@returns {" returns "}")))

(defn- parameters [form params]
  (str/join ", " (map (fn [[param type]] (if (= :ts form) (str param ": " type) param))
                      params)))

(defn function
  "A function declaration. `:params` is `[[name type] ..]`, `:body` a seq of
   statements, `:local?` true when the module does not export it."
  [form {:keys [name text-lines params returns body local?]}]
  (names/lines
   [(doc text-lines (when (= :js form) (signature-lines params returns)))
    (str (when-not local? "export ") "function " name "(" (parameters form params) ")"
         (when (= :ts form) (str ": " returns)) " {")
    (indented (names/lines body))
    "}"]))

(defn constant
  "The exported constant `name`; a nil `type` is left to inference."
  [form {:keys [name text-lines type value]}]
  (names/lines
   [(doc text-lines (when (and type (= :js form)) [(str "@type {" type "}")]))
    (str "export const " name (when (and type (= :ts form)) (str ": " type)) " = " value ";")]))

(defn type-declaration
  "The exported type `name`."
  [form name text type]
  (if (= :ts form)
    (names/lines [(doc [text]) (str "export type " name " = " type ";")])
    (doc [text] [(str "@typedef {" type "} " name)])))

(defn cast-text
  "`text` read as a value of `type`."
  [form text type]
  (if (= :ts form)
    (str "(" text " as " type ")")
    (str "/** @type {" type "} */ (" text ")")))

(defn union
  "The union of the string literals `texts`, `never` when there is none."
  [texts]
  (if (seq texts)
    (str/join " | " (map names/string-literal texts))
    "never"))
