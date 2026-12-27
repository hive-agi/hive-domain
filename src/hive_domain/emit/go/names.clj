(ns hive-domain.emit.go.names
  "Go identifiers and literals for the Go core emitter.

   The bottom stratum of `hive-domain.emit.go`: pure text functions with no
   knowledge of machines. Every name the emitter writes is made here, so two
   names that collide are found in one place."
  (:require [clojure.string :as str]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- words
  "The alphanumeric runs of `text`."
  [text]
  (remove str/blank? (str/split (str text) #"[^A-Za-z0-9]+")))

(defn- capitalized [word]
  (str (str/upper-case (subs word 0 1)) (subs word 1)))

(defn- keyword-text
  "`ns-name` for a qualified keyword, `name` for a simple one, the text of
   anything else."
  [x]
  (if (keyword? x)
    (str (namespace x) (when (namespace x) "-") (name x))
    (str x)))

(defn exported
  "The exported Go identifier of `x`: `:follower/last-read` is
   `FollowerLastRead`, `:last-read` is `LastRead`. A name that would start
   with a digit, or has no letter at all, starts with `X`."
  [x]
  (let [text (apply str (map capitalized (words (keyword-text x))))]
    (if (re-matches #"[A-Z][A-Za-z0-9]*" text) text (str "X" text))))

(defn joined
  "The exported identifier of the parts concatenated: `(joined :a/b :c)` is
   `ABC`."
  [& parts]
  (apply str (map exported parts)))

(defn string-literal
  "A Go interpreted string literal holding `text`."
  [text]
  (str "\"" (-> (str text) (str/replace "\\" "\\\\") (str/replace "\"" "\\\"")
                (str/replace "\n" "\\n"))
       "\""))

(defn keyword-literal
  "A Go string literal of the keyword `k` as EDN prints it, without the colon:
   `:sync/pass-incomplete` is `\"sync/pass-incomplete\"`."
  [k]
  (string-literal (subs (str k) 1)))

(defn collisions
  "The identifiers that occur more than once in `names`, sorted."
  [names]
  (vec (sort (keep (fn [[n c]] (when (< 1 c) n)) (frequencies names)))))

(def go-keywords
  "The 25 keywords of the Go specification."
  #{"break" "case" "chan" "const" "continue" "default" "defer" "else" "fallthrough"
    "for" "func" "go" "goto" "if" "import" "interface" "map" "package" "range"
    "return" "select" "struct" "switch" "type" "var"})

(def go-predeclared
  "The predeclared identifiers of the Go universe block (Go 1.21)."
  #{"any" "bool" "byte" "comparable" "complex64" "complex128" "error" "float32"
    "float64" "int" "int8" "int16" "int32" "int64" "rune" "string" "uint" "uint8"
    "uint16" "uint32" "uint64" "uintptr" "true" "false" "iota" "nil" "append" "cap"
    "clear" "close" "complex" "copy" "delete" "imag" "len" "make" "max" "min" "new"
    "panic" "print" "println" "real" "recover"})

(def record-methods
  "The methods the core file declares on every record or enum type: a field
   of that name would collide with them."
  #{"Validate" "Valid"})

(defn package-name?
  "True when `text` is a plain lower-case Go package name that is neither a
   keyword nor a predeclared identifier."
  [text]
  (boolean (and (string? text) (re-matches #"[a-z][a-z0-9]*" text)
                (not (go-keywords text)) (not (go-predeclared text)))))

(defn command-package?
  "True for `main`: a legal package name, but a Go command, not the library
   the emitter writes (it has no func main, and its test cannot import it)."
  [text]
  (= "main" text))

(def ^:private body-identifiers
  "Names a generated constructor body uses itself."
  #{"v" "err" "fmt" "choose"})

(defn parameter-name
  "The Go parameter name of the field whose exported name is `go-name`:
   lower camel case, with the suffix `Arg` when that would be a keyword, a
   predeclared identifier or a name the body uses."
  [go-name]
  (let [candidate (str (str/lower-case (subs go-name 0 1)) (subs go-name 1))]
    (if (or (go-keywords candidate) (go-predeclared candidate) (body-identifiers candidate))
      (str candidate "Arg")
      candidate)))
