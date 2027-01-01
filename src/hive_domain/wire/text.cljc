(ns hive-domain.wire.text
  "The JSON wire form as text; see `hive-domain.wire.json`.

     decoder   JSON text -> a value of the spec
     encoder   a value of the spec -> JSON text

   Both answer a Result. A text that is not exactly one JSON value is refused as
   `:not-json` with an empty path: what follows the value counts, and so does a
   `NaN`, which some parsers take.

   In ClojureScript the data is not made with `js->clj` and `clj->js`: the first
   takes an object with a key `constructor` for no object, and the second loses
   a key `__proto__`."
  (:require [hive-domain.wire.json :as json]
            [hive-dsl.result :as r]
            #?(:clj [jsonista.core :as jsonista]))
  #?(:clj (:import [com.fasterxml.jackson.core JsonFactory JsonParser
                    JsonProcessingException JsonToken StreamReadConstraints]
                   [com.fasterxml.jackson.core.exc StreamConstraintsException]
                   [com.fasterxml.jackson.databind DeserializationFeature
                    JsonDeserializer ObjectMapper]
                   [com.fasterxml.jackson.databind.module SimpleModule])))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

#?(:clj
   (def ^:private longest-integer
     "More characters than any integer has that a double holds, sign included."
     400))

#?(:clj
   (def ^:private numbers
     "Reads a number as Jackson does, but as a double at once an integer too
      long for one, since the exact integer costs the square of its digits, and
      a `-0`, since no integer has its sign."
     (proxy [JsonDeserializer] []
       (deserialize [^JsonParser parser _context]
         (cond
           (not= JsonToken/VALUE_NUMBER_INT (.currentToken parser)) (.getNumberValue parser)
           (< longest-integer (.getTextLength parser)) (.getDoubleValue parser)
           (= "-0" (.getText parser)) -0.0
           :else (.getNumberValue parser))))))

#?(:clj
   (def ^:private ^ObjectMapper mapper
     (let [limits (-> (StreamReadConstraints/builder)
                      (.maxNestingDepth json/max-depth)
                      (.maxNumberLength Integer/MAX_VALUE)
                      (.maxStringLength Integer/MAX_VALUE)
                      (.maxNameLength Integer/MAX_VALUE)
                      .build)
           factory (-> (JsonFactory/builder) (.streamReadConstraints limits) .build)
           module (doto (SimpleModule. "hive-domain.wire")
                    (.addDeserializer Number numbers))]
       (.enable ^ObjectMapper (jsonista/object-mapper {:factory factory :modules [module]})
                DeserializationFeature/FAIL_ON_TRAILING_TOKENS)))

   :cljs
   (defn- from-js
     "What `JSON.parse` answers, as Clojure data."
     [x]
     (cond
       (js/Array.isArray x) (mapv from-js x)
       (and (some? x) (= "object" (goog/typeOf x)))
       (into {} (map (fn [key] [key (from-js (unchecked-get x key))])) (js/Object.keys x))
       :else x)))

#?(:cljs
   (defn- to-js
     "JSON data as `JSON.stringify` takes it. The objects have no prototype, so
      every key is a key."
     [x]
     (cond
       (map? x) (reduce-kv (fn [object key value]
                             (unchecked-set object key (to-js value))
                             object)
                           (js/Object.create nil)
                           x)
       (sequential? x) (into-array (map to-js x))
       :else x)))

#?(:cljs
   (defn- parts-of
     [x]
     (cond
       (js/Array.isArray x) x
       (and (some? x) (= "object" (goog/typeOf x))) (js/Object.values x))))

(def ^:private not-json
  (r/err :wire/refused {:path [] :reason :not-json}))

(def ^:private too-deep
  (r/err :wire/refused {:path [] :reason :too-deep}))

#?(:clj
   (def ^:private hex-digits
     "The digits of a hexadecimal number."
     (set "0123456789abcdefABCDEF")))

#?(:clj
   (defn- surrogate-escape
     "The surrogate code unit of the `\\uXXXX` escape that starts at `at` of
      `text`, or nil when there is no such escape or it is no surrogate."
     [^String text at]
     (when (and (<= (+ at 6) (.length text))
                (= \\ (.charAt text at))
                (= \u (.charAt text (inc at))))
       (let [digits (subs text (+ at 2) (+ at 6))]
         (when (every? hex-digits digits)
           (let [unit (Integer/parseInt digits 16)]
             (when (<= 0xd800 unit 0xdfff) unit)))))))

#?(:clj
   (defn- lone-surrogates-as-chars
     "`text` with each escape of a surrogate that has no escape of its other half
      beside it written as the character itself, in names and in values, or nil
      when there is no such escape. Two escapes that make a pair stay. An
      escaped half beside the other half as a character becomes the pair, as
      `JSON.parse` reads it.

      Jackson 2.23 refuses such an escape in a name while it reads. Written as
      a character it is read, and the rules answer for it: `:not-unicode` at
      the path of the map for a key, `:unknown-field` for a field."
     [^String text]
     (let [length (.length text)]
       (loop [at 0, changed? false, out (StringBuilder. length)]
         (if (= at length)
           (when changed? (.toString out))
           (let [unit (surrogate-escape text at)
                 paired? (and unit (<= 0xd800 unit 0xdbff)
                              (let [other (surrogate-escape text (+ at 6))]
                                (and other (<= 0xdc00 other 0xdfff))))]
             (cond
               paired? (do (.append out text at (+ at 12))
                           (recur (+ at 12) changed? out))
               unit (do (.append out (char unit))
                        (recur (+ at 6) true out))
               (and (= \\ (.charAt text at)) (< (inc at) length))
               (do (.append out text at (+ at 2))
                   (recur (+ at 2) changed? out))
               :else (do (.append out (.charAt text at))
                         (recur (inc at) changed? out)))))))))

(defn parse
  "A Result of the JSON data `text` holds."
  [text]
  #?(:clj (letfn [(read-it [source]
                    (try (r/ok (jsonista/read-value ^String source mapper))
                         (catch StreamConstraintsException _too-deep too-deep)
                         (catch JsonProcessingException _not-one-json-value not-json)))]
            (let [read (read-it text)]
              (or (when (= :not-json (:reason read))
                    (some-> (lone-surrogates-as-chars text) read-it))
                  read)))
     :cljs (try (let [parsed (js/JSON.parse text)]
                  (if (json/deeper? parts-of json/max-depth parsed)
                    too-deep
                    (r/ok (from-js parsed))))
                (catch js/RangeError _too-deep too-deep)
                (catch js/SyntaxError _not-one-json-value not-json))))

(defn print-json
  "The JSON text of the JSON data `json`."
  [json]
  #?(:clj (jsonista/write-value-as-string json mapper)
     :cljs (js/JSON.stringify (to-js json))))

(defn decoder
  "A `(fn [message-id text])` for the wire plan `plan`: a Result of the value of
   the spec the JSON `text` holds."
  [plan]
  (let [read (json/reader plan)]
    (fn [id text] (r/bind (parse text) #(read id %)))))

(defn encoder
  "A `(fn [message-id value])` for the wire plan `plan`: a Result of the JSON
   text that holds `value`."
  [plan]
  (let [write (json/writer plan)]
    (fn [id value] (r/map-ok (write id value) print-json))))
