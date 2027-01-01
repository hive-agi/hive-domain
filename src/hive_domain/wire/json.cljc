(ns hive-domain.wire.json
  "The reference codec of the JSON wire form, over a `hive-domain.wire.plan`.

   Works on JSON as data: maps with text keys, vectors, text, numbers, true,
   false and nil. `hive-domain.wire.text` adds the JSON text.

     reader   JSON data -> a value of the spec
     writer   a value of the spec -> JSON data

   Both answer a Result of `hive-dsl.result`: `{:ok value}`, or an error
   `:wire/refused` with the first problem as `:path` (the keys and indexes that
   lead to it) and `:reason`. The rules, the same for every language:

     1. A field stands under its json name. Any other key is `:unknown-field`,
        and is reported before the fields, the least name first.
     2. An integer of 32 bits is a JSON number without a fraction, one of 64
        bits is decimal text: an optional minus, no leading zero, no `-0`. The
        number may be written `1.0` or `1e2`, and the number `-0` is 0.
     3. A float is a finite JSON number. A zero has no sign.
     4. An enum is the proto name of a member; the name of number 0 is refused
        unless it is a member.
     5. A timestamp is `YYYY-MM-DDTHH:MM:SSZ`, with 3, 6 or 9 digits of a
        fraction or none, and names a real day and time. The year 0000 and the
        second 60 are refused, which RFC 3339 allows. It stays text.
     6. The writer writes every field that has a value, zeros and empty lists
        included, and leaves an absent optional field out. null is no value of
        any type.
     7. The reader takes an absent scalar as its zero and an absent list or map
        as empty, and then checks it: proto writers leave these out. An absent
        field the spec requires and nothing stands for is `:missing`.
     8. The checks of one value run in this order: its JSON kind, its size, its
        parts. Fields go in the order of their numbers, the entries of a map in
        the order of their keys, compared by UTF-16 code units as text is
        counted.
     9. Every text is valid Unicode, that of an integer, an enum or a timestamp
        too: a surrogate without its other half is `:not-unicode`, checked after
        the kind and before anything else of the text. So is every key of a map,
        checked after the size and before the entries; the path is then the
        map's own. An unknown field is `:unknown-field` whatever its name holds.
    10. Objects and arrays together nest at most `max-depth` deep, the outermost
        object being one. Deeper is `:too-deep` with an empty path, found before
        any field is looked at, also below a key no field has. A text that is
        too deep and no JSON besides may be answered either way. A level is one
        of the text: the writer also counts the empty lists and maps it fills
        in, after the fields. So a text of exactly `max-depth` levels that
        leaves one out may be read and not written back. No text satisfies a
        message that requires a chain of more than `max-depth` messages.
    11. Nothing is refused for its length. A JSON number is what the nearest
        double says, however many digits it has, so an integer beyond every
        double is `:not-an-integer`. How large a text may be is the business of
        the server in front of the codec.
    12. Of two equal keys in one object the last counts, in a message and in a
        map, and the size of a map counts them once. What the first held may be
        looked at or not, so a value too deep there may be answered either way.
        A service that checks a text must therefore pass on what it wrote
        itself, and not the text it got.

   The writer checks as the reader does, so what it writes can be read. It takes
   no absent scalar for a zero: that value is not one of the spec.

   Two things it cannot see. In ClojureScript 5.0 is 5, so the writer takes it
   for an integer there and refuses it on the JVM. And a float is written as the
   nearest double, so an integer or a ratio no double holds exactly is rounded."
  (:require [clojure.string :as str]
            [hive-dsl.result :as r]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def reasons
  "Every reason a value is refused for."
  #{:not-an-object :not-an-array :not-a-string :not-a-number :not-a-boolean
    :unknown-field :missing :not-an-integer :too-small :too-large :not-finite
    :too-short :too-long :unknown-name :not-a-timestamp :not-unicode
    :too-deep :not-json})

(defn- refused
  [reason]
  (r/err :wire/refused {:path [] :reason reason}))

(defn- under
  "`result`, its problem addressed below `step`."
  [step result]
  (cond-> result
    (r/err? result) (update :path #(into [step] %))))

(defn- code-unit
  "The UTF-16 code unit of `text` at `index`."
  ^long [text ^long index]
  #?(:clj (long (int (.charAt ^String text (int index))))
     :cljs (.charCodeAt text index)))

(defn- unicode?
  "True when every surrogate of `text` stands in a pair."
  [text]
  (let [length (count text)]
    (loop [index 0]
      (if (= index length)
        true
        (let [unit (code-unit text index)
              after (inc index)]
          (cond
            (or (< unit 0xd800) (< 0xdfff unit)) (recur after)
            (and (< unit 0xdc00) (< after length)
                 (= 0xdc00 (bit-and 0xfc00 (code-unit text after)))) (recur (inc after))
            :else false))))))

(defn- with-text
  "`(convert x)` when `x` is a text, and the refusal of `x` when it is none."
  [x convert]
  (cond
    (not (string? x)) (refused :not-a-string)
    (unicode? x) (convert x)
    :else (refused :not-unicode)))

;; --- numbers -----------------------------------------------------------------

(defn- finite?
  [x]
  #?(:clj (let [d (double x)] (not (or (Double/isNaN d) (Double/isInfinite d))))
     :cljs (js/Number.isFinite x)))

(defn- whole
  "The integer the number `x` is, or nil. A number no double holds is none, as
   in the languages that read every number as a double."
  [x]
  #?(:clj (when (finite? x)
            (cond
              (integer? x) x
              (== x (Math/rint (double x))) (bigint x)))
     :cljs (when (js/Number.isInteger x) (+ 0 x))))

(def ^:private digits (set "0123456789"))

(defn- integer-text?
  "True for the one decimal text of an integer."
  [text]
  (let [magnitude (cond-> text (str/starts-with? text "-") (subs 1))]
    (or (= "0" text)
        (and (seq magnitude)
             (every? digits magnitude)
             (not (str/starts-with? magnitude "0"))))))

(defn- text->integer
  "The integer `text` is the decimal text of; an infinity beyond 64 bits, which
   lies outside the bounds of every integer."
  [text]
  (or (parse-long text)
      (if (str/starts-with? text "-") ##-Inf ##Inf)))

(defn- within
  "`n`, when it lies in the bounds of `type`."
  [{:keys [min max]} n]
  (cond
    (< n min) (refused :too-small)
    (< max n) (refused :too-large)
    :else (r/ok #?(:clj (long n) :cljs n))))

(defn- read-int
  [type x]
  (if (number? x)
    (if-let [n (whole x)] (within type n) (refused :not-an-integer))
    (refused :not-a-number)))

(defn- read-int-text
  [type x]
  (with-text x #(if (integer-text? %)
                  (within type (text->integer %))
                  (refused :not-an-integer))))

(defn- write-int
  [type x]
  (cond
    (not (number? x)) (refused :not-a-number)
    (integer? x) (within type x)
    :else (refused :not-an-integer)))

(defn- convert-float
  [_type x]
  (cond
    (not (number? x)) (refused :not-a-number)
    (finite? x) (r/ok (+ 0.0 (double x)))
    :else (refused :not-finite)))

;; --- text --------------------------------------------------------------------

(defn- sized
  "`x`, when its count lies in the bounds `type` has."
  [{:keys [min max]} x]
  (cond
    (and min (< (count x) min)) (refused :too-short)
    (and max (< max (count x))) (refused :too-long)
    :else (r/ok x)))

(defn- days-in-month
  [year month]
  (let [leap? (and (zero? (mod year 4))
                   (or (pos? (mod year 100)) (zero? (mod year 400))))]
    (if (and leap? (= 2 month))
      29
      (get [31 28 31 30 31 30 31 31 30 31 30 31] (dec month) 0))))

(defn- date-and-time?
  "True when the numbers name a day of the calendar and a time of that day."
  [[year month day hour minute second]]
  (and (<= 1 year)
       (<= 1 month 12)
       (<= 1 day (days-in-month year month))
       (<= hour 23)
       (<= minute 59)
       (<= second 59)))

(def ^:private timestamp-lengths
  "Length of a timestamp -> its separators: none, 3, 6 or 9 digits of a
   fraction."
  {20 "--T::Z" 24 "--T::.Z" 27 "--T::.Z" 30 "--T::.Z"})

(defn- timestamp-text?
  "True for the RFC 3339 text of an instant in UTC."
  [text]
  (let [separators (get timestamp-lengths (count text))
        places (cond-> [4 7 10 13 16 19] (< 20 (count text)) (conj (dec (count text))))]
    (boolean
     (and separators
          (= (seq separators) (map #(nth text %) places))
          (every? digits (keep-indexed #(when-not (some #{%1} places) %2) text))
          (date-and-time? (map (fn [[from to]] (parse-long (subs text from to)))
                               [[0 4] [5 7] [8 10] [11 13] [14 16] [17 19]]))))))

(defn- convert-text
  [type x]
  (with-text x #(sized type %)))

(defn- convert-timestamp
  [_type x]
  (with-text x #(if (timestamp-text? %) (r/ok %) (refused :not-a-timestamp))))

(defn- convert-bool
  [_type x]
  (if (boolean? x) (r/ok x) (refused :not-a-boolean)))

;; --- enums -------------------------------------------------------------------

(defn- read-enum
  [{:keys [members]} x]
  (with-text x (fn [text]
                 (if-let [member (some #(when (= text (:json %)) %) members)]
                   (r/ok (:key member))
                   (refused :unknown-name)))))

(defn- write-enum
  [{:keys [members]} x]
  (if-let [member (some #(when (= x (:key %)) %) members)]
    (r/ok (:json member))
    (refused :unknown-name)))

;; --- the two directions ------------------------------------------------------

(def ^:private reading
  "JSON data to a value of the spec."
  {:from :json
   :to :key
   :fills #{:zero :empty}
   :enum read-enum
   :leaf {:int read-int
          :int-text read-int-text
          :float convert-float
          :bool convert-bool
          :text convert-text
          :timestamp convert-timestamp}})

(def ^:private writing
  "A value of the spec to JSON data."
  {:from :key
   :to :json
   :fills #{:empty}
   :enum write-enum
   :leaf {:int write-int
          :int-text (fn [type x] (r/map-ok (write-int type x) str))
          :float convert-float
          :bool convert-bool
          :text convert-text
          :timestamp convert-timestamp}})

;; --- the walk ----------------------------------------------------------------

(defn- gather
  "`into` with `(convert x)` added by `add` for each `[step x]` of `parts`; the
   first problem instead, addressed below its step."
  [into add parts convert]
  (reduce (fn [gathered [step x]]
            (let [converted (under step (convert x))]
              (if (r/err? converted)
                (reduced converted)
                (r/map-ok gathered #(add % step (:ok converted))))))
          (r/ok into)
          parts))

(defn- convert-list
  [type x convert]
  (if (sequential? x)
    (r/bind (sized type x)
            #(gather [] (fn [items _index item] (conj items item))
                     (map-indexed vector %) convert))
    (refused :not-an-array)))

(defn- convert-map
  [type x convert]
  (if (map? x)
    (r/bind (sized type x)
            #(if-let [[key] (seq (sort-by pr-str (remove string? (keys %))))]
               (under key (refused :not-a-string))
               (if (every? unicode? (keys %))
                 (gather {} assoc (sort-by key %) convert)
                 (refused :not-unicode))))
    (refused :not-an-object)))

(defn- unknown-keys
  "The keys of `x` no field has, the least first."
  [from fields x]
  (->> (reduce disj (set (keys x)) (map from fields))
       (sort-by str)))

(defn- present
  "The `[field x]` of what `message` holds, absence settled: a field that is
   filled in holds its zero, and one that is left out is not there."
  [{:keys [from fills]} fields message]
  (keep (fn [{:keys [absent zero] :as field}]
          (cond
            (contains? message (from field)) [field (get message (from field))]
            (fills absent) [field zero]
            (= :left-out absent) nil
            :else [field ::missing]))
        fields))

(defn- convert-message
  [{:keys [from to] :as side} {:keys [fields]} x convert]
  (if (map? x)
    (if-let [[unknown] (seq (unknown-keys from fields x))]
      (under unknown (refused :unknown-field))
      (reduce (fn [converted [field held]]
                (let [part (if (= ::missing held)
                             (refused :missing)
                             (convert (:type field) held))]
                  (if (r/err? part)
                    (reduced (under (from field) part))
                    (r/map-ok converted #(assoc % (to field) (:ok part))))))
              (r/ok {})
              (present side fields x)))
    (refused :not-an-object)))

(def max-depth
  "How deep objects and arrays nest together; the outermost object is one."
  100)

(defn deeper?
  "True when `x` nests more than `levels` deep. `(parts x)` answers what an
   object or an array holds, and nil for any other value."
  [parts levels x]
  (if-some [held (parts x)]
    (or (zero? levels)
        (boolean (some #(deeper? parts (dec levels) %) held)))
    false))

(defn- parts-of
  [x]
  (cond
    (map? x) (or (vals x) [])
    (sequential? x) x))

(defn- not-too-deep
  "A Result of `x`, refused when it nests too deep."
  [x]
  (if (deeper? parts-of max-depth x) (refused :too-deep) (r/ok x)))

(defn- codec
  "The `(fn [message-id x])` that converts in the direction `side`; `:made`
   checks what it makes."
  [{:keys [messages enums]} {:keys [made] :as side}]
  (letfn [(convert [{:keys [kind id] :as type} x]
            (case kind
              :message (convert-message side (get messages id) x convert)
              :enum ((:enum side) (get enums id) x)
              :list (convert-list type x #(convert (:element type) %))
              :map (convert-map type x #(convert (:value type) %))
              ((get-in side [:leaf kind]) type x)))]
    (fn [id x]
      (when-not (contains? messages id)
        (throw (ex-info "No such message on the wire"
                        {:error :wire/unknown-message :message id})))
      (-> (not-too-deep x)
          (r/bind #(convert {:kind :message :id id} %))
          (r/bind made)))))

(defn reader
  "A `(fn [message-id json])` for the wire plan `plan`: a Result of the value of
   the spec the JSON data `json` holds. Throws `:wire/unknown-message` for an id
   that is no message of the plan."
  [plan]
  (codec plan (assoc reading :made r/ok)))

(defn writer
  "A `(fn [message-id value])` for the wire plan `plan`: a Result of the JSON
   data that holds `value`. Throws `:wire/unknown-message` for an id that is no
   message of the plan."
  [plan]
  (codec plan (assoc writing :made not-too-deep)))
