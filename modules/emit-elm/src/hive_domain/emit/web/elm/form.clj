(ns hive-domain.emit.web.elm.form
  "How Elm text is laid out: comments, custom types, functions, case and if
   expressions. The bottom stratum of the Elm emitter; it knows no machine."
  (:require [clojure.string :as str]
            [hive-domain.emit.web.names :as names]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn indented
  "`text` with every line that is not blank moved in."
  [text]
  (names/lines (map #(if (str/blank? %) % (str "    " %)) (str/split-lines text))))

(defn- comment-text
  "`text` with nothing in it that ends or opens an Elm comment."
  [text]
  (-> text (str/replace "-}" "- }") (str/replace "{-" "{ -")))

(defn doc
  "A documentation comment of `text-lines`."
  [& text-lines]
  (str "{-| " (comment-text (names/lines text-lines)) "\n-}"))

(defn bracketed
  "`entries` one on a line between `open` and `close`, `open` alone when there is
   none."
  [open close separator entries]
  (if (seq entries)
    (names/lines (concat [(str open " " (first entries))]
                         (map #(str separator " " %) (rest entries))
                         (when close [close])))
    (str open close)))

(defn custom-type
  "The custom type `type-name` of `variants`, one or more."
  [type-name variants]
  (names/lines [(str "type " type-name) (indented (bracketed "=" nil "|" variants))]))

(defn function
  "A top-level value of the type `signature`, with a pattern for each argument."
  [documentation [fn-name signature & patterns] body]
  (names/lines [documentation
                (str fn-name " : " signature)
                (str (str/join " " (cons fn-name patterns)) " =")
                (indented body)]))

(defn branches
  "A case expression over `[pattern body]` pairs."
  [subject pairs]
  (names/lines
   [(str "case " subject " of")
    (str/join "\n\n" (map (fn [[pattern body]]
                            (indented (names/lines [(str pattern " ->") (indented body)])))
                          pairs))]))

(defn conditions
  "The body of the first `[condition body]` pair that holds, else `otherwise`."
  [pairs otherwise]
  (if (seq pairs)
    (str (str/join "\n\nelse " (map (fn [[condition body]]
                                      (str "if " condition " then\n" (indented body)))
                                    pairs))
         "\n\nelse\n" (indented otherwise))
    otherwise))

(defn record-literal
  "A record of `[field-name text]` pairs."
  [entries]
  (if (seq entries)
    (str "{ " (str/join ", " (map (fn [[field-name text]] (str field-name " = " text)) entries)) " }")
    "{}"))
