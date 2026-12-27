(ns hive-domain.protojure
  "Values in Protojure's vocabulary, read as DomainSpec values and back.

   `protoc-gen-clojure` and the DomainSpec read the same proto, and disagree on
   how a message looks as a Clojure map:

     field name      Protojure keeps the case and every underscore of the proto
                     name (`userId` is `:userId`, `a__b` is `:a--b`); the
                     DomainSpec's key is kebab-case (`:user-id`, `:a-b`).
     enum value      Protojure keeps the whole value name
                     (`:publish-status-accepted`); the DomainSpec drops the
                     enum's prefix (`:accepted`).
     enum alias      Only the number is on the wire. Of the names `allow_alias`
                     gives one number, Protojure knows the last declared one
                     alone; the DomainSpec's value is the first declared one
                     that is no zero sentinel.
     oneof           Protojure nests the chosen member under the oneof's name
                     (`{:target {:chat-id \"c\"}}`); the DomainSpec holds it as
                     a field of the message (`{:chat-id \"c\"}`).
     absent scalar   A proto3 field without presence that is absent IS its zero
                     value. Protojure fills it in on decode, and a map written
                     by hand usually leaves it out; the DomainSpec requires it.
     absent message  Protojure carries an absent message field as a nil value;
                     the DomainSpec knows no nil, only a missing key.
     empty map       Protojure decodes a map field without entries as `[]`; the
                     DomainSpec holds `{}`.
     timestamp       Protojure holds a google.protobuf.Timestamp as
                     `{:seconds :nanos}`; the DomainSpec holds the RFC 3339
                     string.

   `reader` closes that gap in the direction a contract needs it: a value
   shaped the Protojure way becomes the value the spec's schemas rule on.
   `writer` goes back, for a value about to be handed to Protojure's `new-X`.

   Everything is decided by the `:wire :proto` facts the transpiler records on
   each type, so no name is guessed and nothing here requires Protojure.

   Not translated: bytes and every well-known type but Timestamp (Duration,
   Struct, the wrappers). Such values pass through unchanged, and the schema
   then rules on them as they are.

   Out of reach: Protojure's own writer leaves every zero of a repeated scalar
   out of the bytes (0, 0.0, false, the empty string, empty bytes), so
   `[1000 0 500]` arrives as `[1000 500]`. Repeated enums and messages, and the
   entries of a map, are written whole. Where a position or a zero matters,
   declare a message or a map.

   A spec written by hand must record `:name` and `:oneof-names` for proto names
   that are not lower_snake_case. And where a oneof is named like the DomainSpec
   key of a message field, one map can be read both ways; it is read as the
   oneof."
  (:require [clojure.string :as str]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- wire
  [spec type]
  (get-in spec [:types type :wire :proto]))

(defn enum-keyword
  "The keyword Protojure gives the enum value named `value-name`:
   `\"PUBLISH_STATUS_ACCEPTED\"` -> `:publish-status-accepted`."
  [value-name]
  (keyword (str/replace (str/lower-case value-name) "_" "-")))

(defn- enum-spellings
  "One `{:names [value-name ..] :admitted [value ..]}` per number of enum `type`
   that the spec admits a value for: every name declared for the number and
   every DomainSpec value it has, both in declaration order."
  [spec type]
  (let [{:keys [values values-by-number aliases]} (wire spec type)
        by-number (into {} (map (fn [[value number]] [number value])) values)
        aliased (into {} (map (fn [[value entry]]
                                [(:number entry)
                                 {:others (:aliases entry)
                                  :values (cons value (:keys entry))}]))
                      aliases)]
    (keep (fn [[number value-name]]
            (let [candidates (get-in aliased [number :values] [(by-number number)])
                  admitted (filterv #(contains? values %) candidates)]
              (when (seq admitted)
                {:names (into [value-name] (get-in aliased [number :others]))
                 :admitted admitted})))
          values-by-number)))

(defn enum-table
  "Protojure keyword -> DomainSpec keyword, for every name of enum `type` whose
   number the spec admits a value for. Names that share a number read as one
   value, the first the spec admits. A zero sentinel whose number has no
   DomainSpec value is absent, so it stays what it was and the schema refuses
   it."
  [spec type]
  (into {}
        (mapcat (fn [{:keys [names admitted]}]
                  (map (fn [value-name] [(enum-keyword value-name) (first admitted)])
                       names)))
        (enum-spellings spec type)))

(defn- wire-enum-table
  "DomainSpec keyword -> the one Protojure keyword its number is written as,
   the last declared name: Protojure's writer refuses the others."
  [spec type]
  (into {}
        (mapcat (fn [{:keys [names admitted]}]
                  (map (fn [value] [value (enum-keyword (peek names))]) admitted)))
        (enum-spellings spec type)))

(defn- wire-key
  "The key Protojure gives a field or a oneof named `source-name`: every `_` a
   `-` and the case kept, so `user_ID` is `:user-ID`. `key` when the facts
   record no name."
  [source-name key]
  (if source-name
    (keyword (str/replace source-name "_" "-"))
    key))

(defn- message-shape
  "Where Protojure keeps each field of a message, from its wire `facts`:
   `:plain` is `{wire-key key}`, `:oneofs` is `{oneof-wire-key {member-wire-key
   key}}`, and `:fields` are the fields themselves. nil for anything but a
   message."
  [{:keys [kind fields-by-number oneof-names]}]
  (when (= kind :message)
    (reduce (fn [shape {:keys [key name group]}]
              (assoc-in shape
                        (if group
                          [:oneofs (wire-key (get oneof-names group) group) (wire-key name key)]
                          [:plain (wire-key name key)])
                        key))
            {:plain {} :oneofs {} :fields (vals fields-by-number)}
            (vals fields-by-number))))

(defn- chosen-field
  "What `chosen`, the value under a oneof with `members`, is as a field of the
   message: `{key value}`, `{}` for an unset oneof (nil, empty or a nil member),
   nil for anything else."
  [members chosen]
  (let [[member value] (when (map? chosen) (first chosen))
        key (get members member)]
    (cond
      (or (nil? chosen) (= {} chosen)) {}
      (or (nil? key) (next chosen)) nil
      (nil? value) {}
      :else {key value})))

(defn- lift-oneofs
  "`message` with the chosen member of each of `oneofs` lifted from under the
   oneof's name to a field of the message. What is no oneof value (two members,
   a key that is no member) is left there, for the closed map to refuse. When
   the message already has a field that would be lifted, nothing is."
  [oneofs message]
  (let [lifted (into {} (for [[oneof members] oneofs
                              :let [field (chosen-field members (get message oneof))]
                              :when field]
                          [oneof field]))
        others (reduce dissoc message (keys lifted))
        fields (into {} (vals lifted))]
    (if (some #(contains? others %) (keys fields))
      message
      (merge others fields))))

(defn- nest-oneofs
  "`message` with the member it holds of each of `oneofs` under the oneof's
   name. Two members of one oneof have no Protojure form and stay where they
   are."
  [oneofs message]
  (let [held (for [[oneof members] oneofs
                   :let [[[member key] & others] (filter #(contains? message (val %)) members)]
                   :when (and key (empty? others))]
               [key oneof {member (get message key)}])]
    (into (reduce dissoc message (map first held))
          (map (fn [[_key oneof chosen]] [oneof chosen]))
          held)))

(defn- rename-field
  "`message` with its key `from` renamed `to`, unless it holds a `to` already."
  [message from to]
  (if (and (not= from to) (contains? message from) (not (contains? message to)))
    (assoc (dissoc message from) to (get message from))
    message))

(def ^:private zero
  "The value an absent proto3 scalar without presence stands for, by kind.
   Enums and bytes are left out: an absent enum stays absent, and the schema
   refuses it when the field is required."
  {:string "" :bool false :double 0.0 :float 0.0
   :int32 0 :int64 0 :uint32 0 :uint64 0 :sint32 0 :sint64 0
   :fixed32 0 :fixed64 0 :sfixed32 0 :sfixed64 0})

(def ^:private timestamp "google.protobuf.Timestamp")

(defn timestamp->string
  "Protojure's `{:seconds :nanos}` Timestamp as the RFC 3339 string the
   DomainSpec holds. Anything else is returned as it is."
  [value]
  (if (and (map? value) (integer? (:seconds value)))
    #?(:clj (str (java.time.Instant/ofEpochSecond (:seconds value) (or (:nanos value) 0)))
       :cljs (.toISOString (js/Date. (+ (* 1000 (:seconds value))
                                        (/ (or (:nanos value) 0) 1000000)))))
    value))

(defn string->timestamp
  "An RFC 3339 string as Protojure's `{:seconds :nanos}` Timestamp. A string
   that is no instant, and anything that is no string, is returned as it is."
  [value]
  (or (when (string? value)
        #?(:clj (try
                  (let [instant (java.time.Instant/parse value)]
                    {:seconds (.getEpochSecond instant) :nanos (.getNano instant)})
                  (catch java.time.format.DateTimeParseException _not-an-instant nil))
           :cljs (let [millis (.parse js/Date value)]
                   (when-not (js/isNaN millis)
                     {:seconds (js/Math.floor (/ millis 1000))
                      :nanos (* 1000000 (mod millis 1000))}))))
      value))

(defn- settle-absence
  "`message` with the absence of one field spelled the DomainSpec way: a nil
   that stands for an absent field becomes a missing key, a map field without
   entries an empty map, and an absent scalar without presence its zero value."
  [message {:keys [key kind presence]}]
  (case (get message key ::absent)
    nil (if (= presence :explicit) (dissoc message key) message)
    [] (if (= kind :map) (assoc message key {}) message)
    ::absent (if (and (= presence :implicit) (contains? zero kind))
               (assoc message key (zero kind))
               message)
    message))

(defn- each-value
  "`value` of `field` with `(one field value)` applied to each value it holds:
   the entries of a map, the elements of a list, or the value itself."
  [one {:keys [kind label] :as field} value]
  (cond
    (= kind :map) (if (map? value)
                    (update-vals value #(one (get-in field [:map :value]) %))
                    value)
    (= label :repeated) (if (sequential? value)
                          (mapv #(one field %) value)
                          value)
    :else (one field value)))

(defn- translator
  "A `(fn [type value])` that rewrites `value` of DomainSpec type `type`.
   `enum-value` is `(fn [enum-type keyword])` and `instant` rewrites a
   google.protobuf.Timestamp. `before` and `after` are `(fn [shape message])`
   over the type's `message-shape`, run before and after its fields are
   rewritten."
  [spec {:keys [enum-value instant before after]}]
  (let [shape-of (memoize (fn [type] (message-shape (wire spec type))))]
    (letfn [(one [{:keys [kind ref type-name]} value]
              (cond
                (and ref (= kind :enum)) (enum-value ref value)
                (and ref (= kind :message)) (message ref value)
                (= timestamp type-name) (instant value)
                :else value))
            (rewrite-field [result {:keys [key] :as field}]
              (if (contains? result key)
                (update result key #(each-value one field %))
                result))
            (message [type value]
              (let [shape (shape-of type)]
                (if (and shape (map? value))
                  (after shape (reduce rewrite-field
                                       (before shape (into {} value))
                                       (:fields shape)))
                  value)))]
      message)))

(defn- table-lookup
  "`(fn [enum-type keyword])` over `(table spec enum-type)`; a keyword the table
   lacks is returned as it is."
  [spec table]
  (let [table (memoize (partial table spec))]
    (fn [type value] (get (table type) value value))))

(defn- unchanged [_shape message] message)

(defn- from-wire-shape
  "`message`, whose fields sit where Protojure keeps them, with each under its
   DomainSpec key and its absence settled."
  [{:keys [plain oneofs fields]} message]
  (as-> message shaped
    (lift-oneofs oneofs shaped)
    (reduce-kv rename-field shaped plain)
    (reduce settle-absence shaped fields)))

(defn- to-wire-shape
  "`message` with each field where Protojure keeps it."
  [{:keys [plain oneofs]} message]
  (nest-oneofs oneofs (reduce-kv (fn [shaped wire-name key] (rename-field shaped key wire-name))
                                 message
                                 plain)))

(defn reader
  "A `(fn [type value])` for `spec`: `value`, shaped the Protojure way, as the
   value of DomainSpec type `type`. A field goes under its DomainSpec key, enum
   values lose their prefix, the chosen member of a oneof becomes a field of
   the message, an absent scalar without presence becomes its zero value, a nil
   message field becomes a missing key, and an empty vector in a map field
   becomes an empty map. A record becomes a plain map."
  [spec]
  (translator spec {:enum-value (table-lookup spec enum-table)
                    :instant timestamp->string
                    :before from-wire-shape
                    :after unchanged}))

(defn writer
  "A `(fn [type value])` for `spec`: the DomainSpec `value` of type `type`
   with every field name and enum value spelled the Protojure way and the
   member of a oneof under the oneof's name. Absence needs no translation in
   this direction: Protojure's constructors fill in what a map leaves out.

   It does not check `value`. Rule on it with the spec first: a value the spec
   refuses may lose data when Protojure serializes it."
  [spec]
  (translator spec {:enum-value (table-lookup spec wire-enum-table)
                    :instant string->timestamp
                    :before unchanged
                    :after to-wire-shape}))
