(ns hive-domain.emit.wire.js.form
  "The two forms of one module. Its text is written once, as JavaScript whose types
   stand in JSDoc comments; `typescript` moves the types into the code. The
   statements of both forms are the same.

   Pure text, with no knowledge of a plan. What is read is the JavaScript this
   emitter writes, not any JavaScript: a comment that holds a tag starts and ends
   on lines of its own, stands right above its declaration, has its text before
   its tags, and the head of a function is one line."
  (:require [clojure.string :as str]
            [hive-domain.emit.web.names :as names]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn doc
  "A block comment of `text-lines`."
  [text-lines]
  (names/lines
   (concat ["/**"]
           (map #(str/trimr (str " * " (str/replace % "*/" "*\\/"))) text-lines)
           [" */"])))

;; --- reading a comment -------------------------------------------------------

(defn- comment-lines
  "The lines a block comment holds, without its stars."
  [block]
  (->> (str/split-lines block)
       rest
       butlast
       (map #(str/replace % #"^ \* ?" ""))))

(defn- tag? [line]
  (str/starts-with? line "@"))

(defn- tags
  "The `[tag content]` of `lines`; a content may go on for several of them."
  [lines]
  (->> lines
       (reduce (fn [found line]
                 (if (tag? line)
                   (conj found [line])
                   (update found (dec (count found)) conj line)))
               [])
       (map (fn [tag-lines]
              (let [[_ tag content] (re-matches #"(?s)@(\w+)\s*(.*)" (names/lines tag-lines))]
                [tag content])))))

(defn- typed
  "`[type name]` of the content `{type} name` of a tag."
  [content]
  (let [[_ type name] (re-matches #"(?s)\{(.*)\}(?: (\w+))?" content)]
    [type name]))

(defn- parsed
  "What a comment says: its `:text` lines, `:private?`, `:template`, `:params`
   `{name type}`, `:returns`, `:type` and `:typedef` `[type name]`."
  [block]
  (let [[text tagged] (split-with (complement tag?) (comment-lines block))]
    (reduce (fn [said [tag content]]
              (case tag
                "private" (assoc said :private? true)
                "template" (assoc said :template content)
                "param" (let [[type name] (typed content)] (assoc-in said [:params name] type))
                "returns" (assoc said :returns (first (typed content)))
                "type" (assoc said :type (first (typed content)))
                "typedef" (assoc said :typedef (typed content))))
            {:text (->> text reverse (drop-while str/blank?) reverse)}
            (tags tagged))))

;; --- writing TypeScript ------------------------------------------------------

(defn- type-parameters [template]
  (when template (str "<" template ">")))

(defn- declared-type
  "The declaration of the type a comment defines, exported unless it is private."
  [{:keys [private? template] [type name] :typedef}]
  (str (when-not private? "export ")
       "type " name (type-parameters template) " = " type ";"))

(defn- typed-head
  "The first line of a declaration, with the types its comment gives."
  [{:keys [template params returns type]} line]
  (if-let [[_ head parameters] (re-matches #"(.*function \w+)\((.*)\) \{" line)]
    (str head (type-parameters template)
         "(" (str/join ", " (map #(str % ": " (get params %)) (re-seq #"\w+" parameters))) "): "
         returns " {")
    (str/replace-first line " =" (str ": " type " ="))))

(defn- typed-declaration
  "The TypeScript of a comment and of the line below it."
  [block line]
  (let [{:keys [text typedef returns type] :as said} (parsed block)]
    (names/lines
     (cond-> []
       (seq text) (conj (doc text))
       typedef (conj (declared-type said) line)
       (not typedef) (conj (if (or returns type) (typed-head said line) line))))))

(defn typescript
  "The TypeScript form of the JavaScript `text`."
  [text]
  (-> text
      (str/replace #"(?m)^(/\*\*\n(?: \*(?!/).*+\n)*+ \*/)\n(.*)$"
                   (fn [[_ block line]] (typed-declaration block line)))
      (str/replace #"/\*\* @type \{(.*)\} \*/ \((\w+)\)"
                   (fn [[_ type value]] (str "(" value " as " type ")")))))
