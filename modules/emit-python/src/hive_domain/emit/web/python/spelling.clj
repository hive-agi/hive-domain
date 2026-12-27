(ns hive-domain.emit.web.python.spelling
  "How Python spells a name, and the names it does not give away. Pure text, over
   `hive-domain.emit.web.names`."
  (:require [clojure.string :as str]
            [hive-domain.emit.web.names :as names]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn snake
  "The lower snake case identifier of `parts` joined: `:lesson/last-read` and
   `\"refusal\"` are `last_read_refusal`. Letter case is kept after the first
   letter, so two names equal here are equal in `names/camel` too."
  [& parts]
  (let [text (str/replace (apply names/kebab parts) "-" "_")]
    (str (str/lower-case (subs text 0 1)) (subs text 1))))

(defn constant
  "The upper snake case identifier of `parts` joined: `:last-read` is
   `LAST_READ`. Letter case is lost, so names distinct in `names/camel` can be
   equal here: `:lastread` and `:lastRead`."
  [& parts]
  (str/upper-case (apply snake parts)))

(def ^:private unseen
  "The kinds of character a reader does not see, and a source file may not hold or
   may not keep."
  (into #{} (map int)
        [Character/CONTROL Character/FORMAT Character/SURROGATE
         Character/LINE_SEPARATOR Character/PARAGRAPH_SEPARATOR]))

(def ^:private short-escapes
  (update-keys {\\ "\\\\" \" "\\\"" \newline "\\n" \return "\\r" \tab "\\t"} int))

(defn- escaped-point [point]
  (cond
    (contains? short-escapes point) (short-escapes point)
    (not (contains? unseen (Character/getType (int point)))) (String. (Character/toChars point))
    (< point 0x10000) (format "\\u%04x" point)
    :else (format "\\U%08x" point)))

(defn escaped
  "`text` as it stands between the quotes of a Python string, on one line. A
   character past U+FFFF is one character in Python, so it is escaped as one."
  [text]
  (str/join (map escaped-point (iterator-seq (.iterator (.codePoints (str text)))))))

(defn string-literal
  "The Python string that holds `text`."
  [text]
  (str "\"" (escaped text) "\""))

(def keywords
  "The words Python reserves in lower case. The soft keywords (`match`, `case`)
   are legal names everywhere, so they are not here."
  #{"and" "as" "assert" "async" "await" "break" "class" "continue" "def" "del"
    "elif" "else" "except" "finally" "for" "from" "global" "if" "import" "in" "is"
    "lambda" "nonlocal" "not" "or" "pass" "raise" "return" "try" "while" "with"
    "yield"})

(def reserved
  "The `:reserved` of the Python target. `:values`: the keywords, the builtins the
   text reads, since a module's own name hides a builtin, and what it imports or
   declares beside the plan. `:types`: the keywords in upper case and the same.
   Both hold what the methods `dataclass` writes read from the module: `hash`,
   `super` and `NotImplemented`. `:fields`: the keywords, the two methods of a
   record, and the builtins its class reads. Python runs a field of such a name, but
   a type checker then reads the field."
  {:values (into keywords
                 ["bool" "dict" "int" "isinstance" "max" "min" "object"
                  "staticmethod" "str" "tuple" "type"
                  "dataclass" "step"
                  "hash" "super"])
   :types #{"False" "None" "True"
            "Any" "Callable" "Enum" "INITIAL" "Invalid" "Literal" "Ok" "Problem"
            "Refused"
            "NotImplemented"}
   :fields (into keywords
                 ["fromWire" "toWire" "bool" "dict" "int" "object" "staticmethod"
                  "str"])})
