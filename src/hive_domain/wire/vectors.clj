(ns hive-domain.wire.vectors
  "The cases every codec of one wire plan must answer alike, in any language.

     cases     wire plan -> the cases, as JSON data
     document  wire plan -> the cases as one JSON text, a case on each line
     wrong     the cases a codec answers otherwise

   A case is a JSON text to read as a message, and what a codec does with it:

     {\"type\" \"kiosk.market.v1.ListOwnListingsRequest\" \"note\" \"..\" \"text\" \"{..}\"
      \"json\" \"{..}\"}                                 it is read, and written
                                                     back as this JSON
     {\"type\" .. \"note\" .. \"text\" ..
      \"problem\" {\"path\" [\"lines\" 1] \"reason\" \"..\"}}  it is refused so
     {\"type\" .. \"note\" .. \"text\" ..
      \"unwritten\" {\"path\" [] \"reason\" \"too-deep\"}}  it is read, and what was
                                                     read is not written

   The answers do not come from the reference codec. Each case is built around
   one thing that is right or wrong, so its answer is known from the plan alone,
   and the reference codec is held to the cases like every other. The texts aim
   at where languages differ: how text is counted, which digits are digits, the
   order of the entries of a map, the names an object inherits, null, NaN.

   Two JSON texts are the same when they hold the same data; numbers are
   compared as doubles, so 5 and 5.0 are one, and 0 and -0.0 are not.

   The cases hold for a plan whose messages all have a text. A message that
   requires a chain of more than `json/max-depth` messages has none, and the
   cases of its plan are not to be used.

   A case holds texts alone, so these mistakes answer every case right, and the
   gate of an emitter must look for them itself:

     - a writer that checks nothing: no case hands it a value out of the spec
     - two members of an enum, or two fields of one type, with their keys
       swapped in the reader and in the writer alike"
  (:require [clojure.string :as str]
            [hive-domain.wire.json :as json]
            [hive-domain.wire.text :as text]
            [hive-dsl.result :as r])
  (:import [com.fasterxml.jackson.databind.util RawValue]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; A sample is `{:note :json :canonical}`: JSON data that is right, and what it
;; is written back as. A fault is `{:note :json :path :reason}`.

(defn- raw
  "JSON data printed as `token`, for a number no Clojure value prints as."
  [token]
  (RawValue. ^String token))

(defn- samples-as-is
  "One sample for each distinct of `values`, written back as it is."
  [note values]
  (map (fn [value] {:note note :json value :canonical value}) (distinct values)))

(defn- faults-for
  "One fault for each of `values`, refused for `reason`."
  [note reason values]
  (map (fn [value] {:note note :json value :path [] :reason reason}) values))

(def ^:private one-of-each
  "JSON kind -> a value of it."
  {:null nil :boolean true :number 1 :string "1" :array [] :object {}})

(defn- wrong-kinds
  "A fault for each JSON kind but `kind`."
  [kind reason]
  (mapcat (fn [[other value]]
            (faults-for (str (name other) " for " (name kind)) reason [value]))
          (dissoc one-of-each kind)))

(def ^:private half-a-pair
  "A surrogate without its other half: no Unicode."
  "\ud800")

(defn- no-text
  "The faults of every text: other kinds, and text that is no Unicode."
  []
  (concat (wrong-kinds :string :not-a-string)
          (faults-for "half a surrogate pair" :not-unicode
                      [half-a-pair "\udc00" "a\ud83d" "\udcb0\ud83d"])))

(defn- one-per-reason
  [faults]
  (map first (vals (group-by :reason faults))))

;; --- scalars -----------------------------------------------------------------

(def ^:private beyond-a-double
  "Numbers no double holds; some languages read the last two as integers, and
   some refuse the last for its length."
  [(raw "1e400") (raw "-1e400")
   (raw (apply str "1" (repeat 400 "0"))) (raw (apply str "1" (repeat 5000 "0")))])

(defn- integers
  "Integers within the bounds of `type`, both bounds among them."
  [{:keys [min max]}]
  (filter #(<= min % max) [min max 0 1 -1]))

(defn- int-samples
  [_plan {:keys [min max] :as type}]
  (concat (samples-as-is "integer" (integers type))
          (for [[note token n] [["zero with a sign" "-0" 0]
                                ["integer with an exponent" "1e2" 100]
                                ["integer with an exponent" "1E+2" 100]
                                ["integer with an exponent" "100e-2" 1]]
                :when (<= min n max)]
            {:note note :json (raw token) :canonical n})
          [{:note "integer with a point" :json (raw (str min ".0")) :canonical min}]))

(defn- int-faults
  [_plan {:keys [min max]}]
  (concat (faults-for "one below the least" :too-small [(dec min)])
          (faults-for "one above the greatest" :too-large [(inc max)])
          (faults-for "a fraction" :not-an-integer [(raw (str min ".5"))])
          (faults-for "beyond a double" :not-an-integer beyond-a-double)
          (wrong-kinds :number :not-a-number)))

(defn- int-text-samples
  [_plan type]
  (samples-as-is "integer text" (map str (integers type))))

(defn- int-text-faults
  [_plan {:keys [min max]}]
  (let [zeros (apply str (repeat 40 "0"))]
    (concat (faults-for "below the least" :too-small [(str (dec min)) (str "-1" zeros)])
            (faults-for "above the greatest" :too-large [(str (inc max)) (str "1" zeros)])
            (faults-for "not the decimal text" :not-an-integer
                        ["" "-" "-0" "01" "-01" "+1" "1.0" "1e3" " 1" "1 " "0x1" "1_0"
                         "\u0663" "\uff11" "1\u0663" "1\n" "NaN" "one"])
            (no-text))))

(defn- float-samples
  [_plan _type]
  (concat (samples-as-is "float" [0 5 1.5 -2.25 0.1 1.0e21 1.0e-7 Double/MAX_VALUE
                                  Double/MIN_VALUE])
          [{:note "zero with a sign" :json (raw "-0.0") :canonical 0}
           {:note "more digits than a double has"
            :json (raw (apply str "0." (repeat 5000 "1")))
            :canonical 0.1111111111111111}]))

(defn- float-faults
  [_plan _type]
  (concat (faults-for "beyond a double" :not-finite beyond-a-double)
          (faults-for "a name for a number" :not-a-number ["NaN" "Infinity" "1.5"])
          (wrong-kinds :number :not-a-number)))

(defn- bool-samples
  [_plan _type]
  (samples-as-is "boolean" [true false]))

(defn- bool-faults
  [_plan _type]
  (concat (wrong-kinds :boolean :not-a-boolean)
          (faults-for "the name of a boolean" :not-a-boolean ["true" 0])))

(defn- text-of
  "A text of `n` UTF-16 code units; from 2 on it has a character of two."
  [n]
  (if (< n 2)
    (apply str (repeat n "a"))
    (apply str "\ud83d\udcb0" (repeat (- n 2) "a"))))

(defn- fits?
  [{:keys [min max]} n]
  (and (<= (or min 0) n) (or (nil? max) (<= n max))))

(defn- text-samples
  [_plan {:keys [min max] :as type}]
  (let [low (or min 0)
        odd "\"\\/\n\t\u0000\u001f\u2028\u00e9\ud83d\udcb0 "]
    (concat (samples-as-is "text" (map text-of [low (or max (+ 3 low))]))
            (when (fits? type (count odd)) (samples-as-is "odd characters" [odd])))))

(defn- size-faults
  "The faults of a size one outside the bounds of `type`, `of-size` making the
   value of a size."
  [{:keys [min max]} of-size]
  (concat (when (and min (pos? min)) (faults-for "too short" :too-short [(of-size (dec min))]))
          (when max (faults-for "too long" :too-long [(of-size (inc max))]))))

(defn- text-faults
  [_plan type]
  (concat (size-faults type text-of)
          (no-text)))

(defn- timestamp-samples
  [_plan _type]
  (samples-as-is "timestamp"
                 ["2026-12-22T23:20:00Z" "2026-12-22T23:20:00.123Z"
                  "2026-12-22T23:20:00.123456Z" "2026-12-22T23:20:00.123456789Z"
                  "2026-12-22T23:20:00.120000Z" "2026-12-22T23:20:00.000000000Z"
                  "0001-01-01T00:00:00Z" "9999-12-31T23:59:59.999999999Z"
                  "2024-02-29T00:00:00Z" "2000-02-29T12:00:00Z"]))

(defn- timestamp-faults
  [_plan _type]
  (concat (faults-for "not a timestamp in UTC" :not-a-timestamp
                      ["" "2026-12-22" "2026-12-22T23:20Z" "2026-12-22T23:20:00"
                       "2026-12-22 23:20:00Z" "2026-12-22t23:20:00z"
                       "2026-12-22T23:20:00+00:00" "2026-12-22T20:20:00-03:00"
                       "2026-12-22T23:20:00.1Z" "2026-12-22T23:20:00.Z"
                       "2026-12-22T23:20:00,123Z" "2026-12-22T23:20:00.1234567890Z"
                       " 2026-12-22T23:20:00Z" "2026-12-22T23:20:00Z\n"
                       "+026-12-22T23:20:00Z"
                       "\u0662026-12-22T23:20:00Z" "12026-12-22T23:20:0Z"])
          (faults-for "no such day or time" :not-a-timestamp
                      ["0000-01-01T00:00:00Z" "2026-00-22T23:20:00Z"
                       "2026-13-22T23:20:00Z" "2026-12-00T23:20:00Z"
                       "2026-04-31T23:20:00Z" "2026-02-29T00:00:00Z"
                       "1900-02-29T00:00:00Z" "2026-12-22T24:00:00Z"
                       "2026-12-22T23:60:00Z" "2026-12-31T23:59:60Z"])
          (no-text)))

(defn- enum-samples
  [plan type]
  (samples-as-is "enum member" (map :json (get-in plan [:enums (:id type) :members]))))

(defn- enum-faults
  [plan type]
  (let [{:keys [members unspecified]} (get-in plan [:enums (:id type)])
        {:keys [key json]} (first members)
        tries (cond->> ["" (name key) (str/lower-case json) (str json " ")
                        "toString" "constructor" "__proto__"]
                unspecified (cons unspecified))]
    (concat (faults-for "no name of a member" :unknown-name
                        (remove (into #{} (map :json) members) (distinct tries)))
            (no-text))))

;; --- lists, maps and messages ------------------------------------------------

(declare samples faults)

(defn- whole
  "The sample made of the samples `parts`, `gather` making a list or a map."
  [note gather parts]
  {:note note :json (gather (map :json parts)) :canonical (gather (map :canonical parts))})

(def ^:private odd-keys
  "Keys that an object has, inherits or orders in some languages."
  ["" "a" "__proto__" "constructor" "10" "9" "\u00e9 \ud83d\udcb0"])

(defn- entries
  "A map of `values`, each under a key of its own."
  [values]
  (into {} (map-indexed (fn [index value] [(get odd-keys index (str "key" index)) value]))
        values))

(defn- container-samples
  "Samples of a list or a map: the smallest, the largest or one of two parts,
   and one that holds every sample of a part."
  [type gather parts]
  (let [low (or (:min type) 0)
        of-size (fn [n] (whole (str "of " n) gather (take n (cycle parts))))]
    (concat (map of-size (distinct [low (or (:max type) (max 2 low))]))
            (when (fits? type (count parts)) [(whole "of every sample" gather parts)]))))

(defn- parts-before
  "How many good parts stand before a bad one, so that the size is right; nil
   when `type` holds no part at all."
  [type]
  (let [size (cond-> (max 2 (or (:min type) 0))
               (:max type) (min (:max type)))]
    (when (pos? size) (dec size))))

(defn- size-first-faults
  "The faults of a wrong size where the parts are bad as well, `of-bad` making
   the value of a size."
  [{:keys [min max]} of-bad]
  (concat (when (and min (< 1 min))
            (faults-for "too short, and its parts are bad" :too-short [(of-bad (dec min))]))
          (when max
            (faults-for "too long, and its parts are bad" :too-long [(of-bad (inc max))]))))

(defn- null-fault
  "The fault of null for `type`."
  [plan type]
  (first (filter (comp nil? :json) (faults plan type))))

(defn- free-names
  "Names that no field of `message` has, the least first."
  [{:keys [fields]}]
  (remove (into #{} (map :json) fields) (iterate #(str % "z") "yy")))

(defn- list-samples
  [plan type]
  (container-samples type vec (samples plan (:element type))))

(defn- list-faults
  [plan {:keys [element] :as type}]
  (let [good (:json (first (samples plan element)))
        before (some-> (parts-before type) (repeat good) vec)]
    (concat (size-faults type #(vec (repeat % good)))
            (size-first-faults type #(vec (repeat % nil)))
            (when before
              (for [fault (one-per-reason (faults plan element))]
                (-> fault
                    (update :json #(conj before %))
                    (update :path #(into [(count before)] %)))))
            (when (seq before)
              [(assoc (null-fault plan element)
                      :note "the first of the bad items is reported"
                      :json (vec (repeat (inc (count before)) nil))
                      :path [0])])
            (wrong-kinds :array :not-an-array))))

(defn- twice
  "The JSON object `object` with one more value for the key `key`, null, before
   all others."
  [object key]
  (raw (str "{" (text/print-json key) ":null," (subs (text/print-json object) 1))))

(defn- map-samples
  [plan type]
  (let [parts (samples plan (:value type))]
    (concat (container-samples type entries parts)
            (when (fits? type 1)
              [(-> (whole "the last of two equal keys counts" entries (take 1 parts))
                   (update :json twice (first odd-keys)))]))))

(defn- map-faults
  [plan {:keys [value] :as type}]
  (let [good (:json (first (samples plan value)))
        before (some-> (parts-before type) (repeat good) entries)
        bad (one-per-reason (faults plan value))]
    (concat (size-faults type #(entries (repeat % good)))
            (size-first-faults type #(assoc (entries (repeat (dec %) nil)) half-a-pair nil))
            (when before
              (concat
               (for [fault bad]
                 (-> fault
                     (update :json #(assoc before "z" %))
                     (update :path #(into ["z"] %))))
               [{:note "half a surrogate pair in a key, before a bad value"
                 :json (assoc before half-a-pair nil)
                 :path []
                 :reason :not-unicode}]))
            (when (fits? type 2)
              (for [fault (take 1 bad)
                    [least other] [["10" "9"] ["\ud83d\udcb0" "\uff5e"]]]
                (-> fault
                    (assoc :note "the least key of two is reported")
                    (update :json #(array-map other % least %))
                    (update :path #(into [least] %)))))
            (wrong-kinds :object :not-an-object))))

(defn- zero-reason
  "Why the zero of `type` is refused, or nil."
  [{:keys [kind min max]}]
  (case kind
    (:int :int-text) (cond (pos? min) :too-small (neg? max) :too-large)
    (:text :list :map) (when (pos? (or min 0)) :too-short)
    nil))

(defn- needed?
  "True when a message without `field` is refused."
  [{:keys [absent type] :as field}]
  (or (= :refused absent)
      (and (contains? field :zero) (some? (zero-reason type)))))

(defn- object
  "The sample of `message` that holds `chosen`, `{json-name sample}`."
  [note {:keys [fields]} chosen]
  {:note note
   :json (update-vals chosen :json)
   :canonical (into {}
                    (keep (fn [{:keys [json zero] :as field}]
                            (cond
                              (contains? chosen json) [json (:canonical (get chosen json))]
                              (contains? field :zero) [json zero])))
                    fields)})

(defn- choose
  "`{json-name sample}` for `fields`, `pick` taking one of the samples."
  [plan pick fields]
  (into {} (map (fn [{:keys [json type]}] [json (pick (samples plan type))])) fields))

(defn- least
  "The `{json-name sample}` without which `message` is refused."
  [plan message]
  (choose plan first (filter needed? (:fields message))))

(defn- field-faults
  "The faults of `field` in a message that otherwise holds `chosen`."
  [plan chosen {:keys [json type]}]
  (for [fault (faults plan type)]
    (-> fault
        (update :note #(str json ": " %))
        (update :json #(assoc (update-vals chosen :json) json %))
        (update :path #(into [json] %)))))

(defn- message-samples
  [plan type]
  (let [message (get-in plan [:messages (:id type)])]
    [(object "message" message (least plan message))]))

(defn- holds-message?
  [{:keys [type]}]
  (= :message (:kind (or (:element type) (:value type) type))))

(defn- message-faults
  "The fault below a message is one of a field that holds no other: a message may
   hold itself."
  [plan type]
  (let [message (get-in plan [:messages (:id type)])
        chosen (least plan message)
        unknown (first (free-names message))]
    (concat (when-let [field (first (remove holds-message? (:fields message)))]
              (take 1 (field-faults plan chosen field)))
            [{:note "an unknown field" :json (assoc (update-vals chosen :json) unknown 1)
              :path [unknown] :reason :unknown-field}]
            (wrong-kinds :object :not-an-object))))

(def ^:private kinds
  "Kind of a wire type -> its samples and its faults, `(fn [plan type])`. The
   first sample is the smallest."
  {:int {:samples int-samples :faults int-faults}
   :int-text {:samples int-text-samples :faults int-text-faults}
   :float {:samples float-samples :faults float-faults}
   :bool {:samples bool-samples :faults bool-faults}
   :text {:samples text-samples :faults text-faults}
   :timestamp {:samples timestamp-samples :faults timestamp-faults}
   :enum {:samples enum-samples :faults enum-faults}
   :list {:samples list-samples :faults list-faults}
   :map {:samples map-samples :faults map-faults}
   :message {:samples message-samples :faults message-faults}})

(defn- samples
  [plan type]
  ((get-in kinds [(:kind type) :samples]) plan type))

(defn- faults
  [plan type]
  ((get-in kinds [(:kind type) :faults]) plan type))

;; --- the cases of a message --------------------------------------------------

(defn- without
  "What the full message without `field` is: a sample, or a fault."
  [message full {:keys [json absent type] :as field}]
  (let [note (str json ": absent")
        sample (object note message (dissoc full json))]
    (if (needed? field)
      {:note note
       :json (:json sample)
       :path [json]
       :reason (if (= :refused absent) :missing (zero-reason type))}
      sample)))

(defn- unknown-fields
  "Faults of names no field has: two at once, before what is missing and before
   what is bad, the names an object inherits, and the name a field has in the
   proto file, which proto's own readers take."
  [{:keys [fields] :as message} chosen]
  (let [[least other] (free-names message)
        free? (complement (into #{} (map :json) fields))
        unknown (fn [note json name]
                  {:note note :json json :path [name] :reason :unknown-field})
        beside (fn [name value] (assoc (update-vals chosen :json) name value))]
    (concat [(unknown "the least unknown field is reported, before a missing one"
                      (array-map other 1 least 1) least)]
            (for [{:keys [json]} (take 1 fields)]
              (unknown "an unknown field is reported before a bad one"
                       (array-map json nil least 1) least))
            (for [name (filter free? ["constructor" "toString" "__proto__"])]
              (unknown "an unknown field that an object inherits" (beside name 1) name))
            (when (free? half-a-pair)
              [(unknown "an unknown field whose name is half a surrogate pair"
                        (beside half-a-pair 1) half-a-pair)])
            (when (every? free? ["\ud83d\udcb0" "\uff5e"])
              [(unknown "the least unknown field, by UTF-16 code units"
                        (array-map "\uff5e" 1 "\ud83d\udcb0" 1) "\ud83d\udcb0")])
            (for [{:keys [json name]} (take 1 (filter (comp free? :name) fields))]
              (unknown (str json ": under its name in the proto file") (beside name nil) name)))))

(defn- all-null
  "The fault of a message whose every field is null: the first one's."
  [plan {:keys [fields]}]
  (when-let [{:keys [json type]} (first fields)]
    (let [fault (null-fault plan type)]
      [{:note "the first of the bad fields is reported"
        :json (into {} (map (fn [field] [(:json field) nil])) fields)
        :path (into [json] (:path fault))
        :reason (:reason fault)}])))

(defn- levels
  "How deep the JSON data `json` nests."
  [json]
  (cond
    (map? json) (inc (reduce max 0 (map levels (vals json))))
    (sequential? json) (inc (reduce max 0 (map levels json)))
    :else 0))

(defn- nestings
  "What `message` is when `field` may hold the message itself: the deepest that
   is read and written, the deepest that is read, and one more. The last two are
   one where the writer fills nothing in."
  [message chosen {:keys [json absent type]}]
  (when (and (= :left-out absent) (= [:message (:id message)] [(:kind type) (:id type)]))
    (let [least-one (object (str json ": as deep as it may be") message chosen)
          around (fn [inner] (object (:note inner) message (assoc chosen json inner)))
          [fit [deeper]] (split-with #(<= (levels (:json %)) json/max-depth)
                                     (iterate around least-one))
          too-deep {:path [] :reason :too-deep}]
      (concat (take-last 1 (filter #(<= (levels (:canonical %)) json/max-depth) fit))
              (when (< json/max-depth (levels (:canonical (last fit))))
                [(assoc (last fit)
                        :note (str json ": read, and too deep with what the writer fills in")
                        :unwritten too-deep)])
              [(merge deeper too-deep {:note (str json ": one level too deep")})]))))

(defn- message-cases
  [plan {:keys [fields] :as message}]
  (let [chosen (least plan message)
        full (choose plan last fields)]
    (concat [(object "only what is needed" message chosen)
             (object "every field" message full)]
            (when-let [key (:json (first fields))]
              [(-> (object "the last of two equal keys counts" message full)
                   (update :json twice key))])
            (map #(without message full %) fields)
            (for [{:keys [json type]} fields
                  sample (samples plan type)]
              (object (str json ": " (:note sample)) message (assoc chosen json sample)))
            (mapcat #(field-faults plan chosen %) fields)
            (mapcat #(nestings message chosen %) fields)
            (all-null plan message)
            (unknown-fields message chosen)
            (wrong-kinds :object :not-an-object))))

(def ^:private not-json
  "Texts that are not one JSON value."
  ["" " " "{" "{} {}" "{}x" "{'a':1}" "{\"a\":1,}" "{\"a\":NaN}" "{\"a\":Infinity}"
   "{\"a\":01}" "{\"a\":.5}" "{\"a\":\"\n\"}" "nul" "[1 2]"])

(defn- escaped
  "The JSON `text` with an escape for each surrogate without its other half,
   which no file can hold as it is."
  [text]
  (->> (.codePoints ^String text)
       .iterator
       iterator-seq
       (map (fn [point]
              (if (<= 0xd800 point 0xdfff)
                (format "\\u%04x" point)
                (Character/toString (int point)))))
       str/join))

(defn- case-of
  "The case of a sample or a fault of `message`, as JSON data."
  [message {:keys [note json canonical unwritten reason] :as sample}]
  (let [problem (fn [{:keys [path reason]}] (array-map "path" path "reason" (name reason)))]
    (assoc (array-map "type" (:name message) "note" note
                      "text" (escaped (text/print-json json)))
           (cond reason "problem" unwritten "unwritten" :else "json")
           (cond reason (problem sample)
                 unwritten (problem unwritten)
                 :else (text/print-json canonical)))))

(defn- text-cases
  "The cases of `message` that are about the whole text: what is no JSON, and
   what nests as deep as it may and deeper."
  [message]
  (let [unknown (first (free-names message))
        refused-text (fn [note text path reason]
                       (array-map "type" (:name message) "note" note "text" text
                                  "problem" (array-map "path" path "reason" reason)))
        times (fn [n text] (str/join (repeat n text)))
        opening (str "{\"" unknown "\":")
        lists (fn [n] (str opening (times n "[") (times n "]") "}"))
        objects (fn [n innermost] (str (times n opening) innermost (times n "}")))]
    (concat (map #(refused-text "not one JSON value" % [] "not-json") not-json)
            [(refused-text "lists as deep as they may be, under an unknown field"
                           (lists (dec json/max-depth)) [unknown] "unknown-field")
             (refused-text "objects as deep as they may be, under an unknown field"
                           (objects json/max-depth 1) [unknown] "unknown-field")]
            (for [levels [json/max-depth 1000 10000]]
              (refused-text "lists too deep, under an unknown field"
                            (lists levels) [] "too-deep"))
            [(refused-text "objects too deep" (objects (inc json/max-depth) 1) [] "too-deep")
             (refused-text "objects too deep, the innermost empty"
                           (objects json/max-depth "{}") [] "too-deep")])))

(defn cases
  "Every case of the wire plan `plan`, as JSON data."
  [plan]
  (let [messages (vals (:messages plan))]
    (into (vec (text-cases (first messages)))
          (mapcat (fn [message] (map #(case-of message %) (message-cases plan message))))
          messages)))

(defn document
  "The cases of the wire plan `plan` as one JSON text, `{\"cases\": [..]}`, with
   a case on each line."
  [plan]
  (str "{\"cases\":[\n"
       (str/join ",\n" (map (comp escaped text/print-json) (cases plan)))
       "\n]}\n"))

;; --- judging a codec ---------------------------------------------------------

(defn- comparable
  "JSON data with every number a double, and a zero with a sign told apart."
  [json]
  (cond
    (map? json) (update-vals json comparable)
    (sequential? json) (mapv comparable json)
    (number? json) (let [number (double json)]
                     (if (and (zero? number) (neg? (Math/copySign 1.0 number)))
                       ::zero-with-a-sign
                       number))
    :else json))

(defn same-json?
  "True when two JSON texts hold the same data."
  [a b]
  (let [[a b] (map text/parse [a b])]
    (and (r/ok? a) (r/ok? b) (= (comparable (:ok a)) (comparable (:ok b))))))

(defn- answered?
  [expected answer]
  (if-let [json (get expected "json")]
    (and (string? (get answer "json")) (same-json? json (get answer "json")))
    (= (select-keys expected ["problem" "unwritten"])
       (select-keys answer ["problem" "unwritten"]))))

(defn wrong
  "The cases `answer` gets wrong, each with what it answered under \"answer\".
   `answer` is a `(fn [message-name text])` answering `{\"json\" text}`,
   `{\"problem\" {\"path\" .. \"reason\" ..}}` when the text is not read, or
   `{\"unwritten\" {\"path\" .. \"reason\" ..}}` when what was read is not written."
  [cases answer]
  (into []
        (keep (fn [{:strs [type text] :as expected}]
                (let [given (answer type text)]
                  (when-not (answered? expected given)
                    (assoc expected "answer" given)))))
        cases))

(defn reference
  "How the reference codec of the wire plan `plan` answers: it reads the text
   and writes the value back."
  [plan]
  (let [ids (into {} (map (juxt :name :id)) (vals (:messages plan)))
        decode (text/decoder plan)
        encode (text/encoder plan)]
    (fn [message-name text]
      (let [id (get ids message-name)
            value (decode id text)
            written (r/bind value #(encode id %))
            problem {"path" (:path written) "reason" (some-> (:reason written) name)}]
        (cond
          (r/ok? written) {"json" (:ok written)}
          (r/ok? value) {"unwritten" problem}
          :else {"problem" problem})))))
