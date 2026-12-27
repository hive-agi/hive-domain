(ns hive-domain.emit.web.names
  "Identifiers and literals of the web core emitters (TypeScript, Elm, CLJC).

   The bottom stratum of `hive-domain.emit.web`: pure text functions with no
   knowledge of machines. A name is made from the NAME part of a keyword only:
   one generated file holds one machine, and two names that then coincide are
   refused by `hive-domain.emit.web.plan`."
  (:require [clojure.string :as str]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- letter? [c]
  (let [i (int c)]
    (or (<= (int \a) i (int \z)) (<= (int \A) i (int \Z)))))

(defn- alphanumeric? [c]
  (or (letter? c) (<= (int \0) (int c) (int \9))))

(defn- words
  "The ASCII alphanumeric runs of the name part of `x`."
  [x]
  (->> (partition-by alphanumeric? (name x))
       (filter (comp alphanumeric? first))
       (map #(apply str %))))

(defn- capitalized [word]
  (str (str/upper-case (subs word 0 1)) (subs word 1)))

(defn- letter-first? [text]
  (boolean (and (seq text) (letter? (first text)))))

(defn pascal
  "The upper camel case identifier of `parts` joined: `:lesson/last-read` is
   `LastRead`. A name with no leading letter starts with `X`."
  [& parts]
  (let [text (apply str (map capitalized (mapcat words parts)))]
    (if (letter-first? text) text (str "X" text))))

(defn camel
  "The lower camel case identifier of `parts` joined: `:lesson/last-read` and
   `\"refusal\"` are `lastReadRefusal`."
  [& parts]
  (let [text (apply pascal parts)]
    (str (str/lower-case (subs text 0 1)) (subs text 1))))

(defn kebab
  "The hyphenated identifier of `parts` joined, letter case kept:
   `:lesson/last-read` and `\"refusal\"` are `last-read-refusal`."
  [& parts]
  (let [text (str/join "-" (mapcat words parts))]
    (if (letter-first? text) text (str "x" text))))

(defn member-constructor
  "The constructor of `member` of the enum `enum-id`: `VerdictNone`. Two enums
   may share a member, so the enum is part of the name."
  [enum-id member]
  (pascal enum-id member))

(defn refusal-constructor
  "The constructor of the refusal `refusal-id`: `RefusalAtLimit`."
  [refusal-id]
  (pascal "refusal" refusal-id))

(defn string-literal
  "A double-quoted literal holding `text`, legal in TypeScript, Elm and
   Clojure alike."
  [text]
  (str "\"" (str/escape (str text) {\\ "\\\\" \" "\\\"" \newline "\\n" \return "\\r" \tab "\\t"})
       "\""))

(defn keyword-text
  "The keyword `k` as EDN prints it, without the colon."
  [k]
  (subs (str k) 1))

(defn lines
  "`xs` joined by newlines."
  [xs]
  (str/join "\n" xs))

(defn sections
  "The non-blank `texts` joined by `separator`, newline-terminated."
  [separator texts]
  (str (str/join separator (remove str/blank? texts)) "\n"))

(defn collisions
  "The identifiers that occur more than once in `names`, sorted."
  [names]
  (vec (sort (keep (fn [[n c]] (when (< 1 c) n)) (frequencies names)))))

(def typescript-reserved
  "The `:reserved` of a TypeScript or ES module target. `:values`: the words a
   module cannot declare as a function (measured on node 22), `undefined`, and
   the helper `eq`. `:types`: the library names generated text may read. A field
   may have any name."
  {:values #{"arguments" "await" "break" "case" "catch" "class" "const" "continue"
             "debugger" "default" "delete" "do" "else" "enum" "eval" "export" "extends"
             "false" "finally" "for" "function" "if" "implements" "import" "in"
             "instanceof" "interface" "let" "new" "null" "package" "private" "protected"
             "public" "return" "static" "super" "switch" "this" "throw" "true" "try"
             "typeof" "var" "void" "while" "with" "yield"
             "undefined" "eq"}
   :types #{"Array" "Boolean" "Error" "Math" "Number" "Object" "Readonly" "Record"
            "String"}
   :fields #{}})

(def cljc-reserved
  "The `:reserved` of a CLJC target. `:values`: the special forms and the
   clojure.core names generated text reads. Any other clojure.core name (`next`,
   `load`) may be declared, and the emitter then has to leave it out with
   `:refer-clojure :exclude`."
  {:values #{"catch" "def" "do" "false" "finally" "fn" "if" "let" "letfn" "loop"
             "monitor-enter" "monitor-exit" "new" "nil" "ns" "quote" "recur" "throw"
             "true" "try" "var"
             "and" "assoc" "boolean" "case" "cond" "defn" "get" "int" "keyword" "map"
             "max" "min" "name" "not" "or" "when"}
   :types #{}
   :fields #{}})
