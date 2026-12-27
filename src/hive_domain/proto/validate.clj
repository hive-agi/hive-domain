(ns hive-domain.proto.validate
  "Read the standard protovalidate field rules (`buf.validate.field`) off a Proto
   field, as value constraints on the neutral type of that field.

   The extension is reached the way the hive-domain options are: its generated
   classes are not on the classpath, so `buf.validate.field` arrives as unknown
   field 1159 of `google.protobuf.FieldOptions`, and the rule message under it as
   unknown fields of its own. Field numbers are the contract, and they are the
   ones of the vendored `proto/buf/validate/validate.proto`.

   Only what the algebra (`hive-domain.core.type`) can hold is mapped, in one
   table (`mappings`), so that adding a rule is adding a row. A rule with no row
   is never dropped and never given an invented key: `apply-rules` throws, naming
   the message, the field and the rule. In this slice that is CEL, every float
   rule, the string `in` set, and the list bounds the list kind has no part for.

   Pure data and calculations only."
  (:refer-clojure :exclude [any?])
  (:import [com.google.protobuf ByteString DescriptorProtos$DescriptorProto
            DescriptorProtos$FieldDescriptorProto
            DescriptorProtos$OneofDescriptorProto
            Message UnknownFieldSet UnknownFieldSet$Field]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def field-rules-number
  "Field number of `buf.validate.field` in `google.protobuf.FieldOptions`."
  1159)

(def required-number
  "Field number of `FieldRules.required`, the one rule that is not a type rule."
  25)

(def ^:private cel-number
  "Field number of `FieldRules.cel` and of `FieldRules.cel_expression`."
  #{23 29})

(def ^:private ignore-number
  "Field number of `FieldRules.ignore`."
  27)

(def schema-option-number
  "Field number of `hive.domain.v1.domain_schema` in `google.protobuf.FieldOptions`."
  50001)

;; --- wire reading ------------------------------------------------------------
;; A rule message is read as unknown fields too: only field numbers and wire
;; kinds are known here, never a generated class. A rule message may arrive in
;; several records (see `merged`), so a singular rule may carry several values:
;; as protobuf merges them, the LAST one is the rule's value.

(def ^:private int-rule
  "An integer or boolean rule: one varint, the last on the wire."
  (fn [^UnknownFieldSet$Field field] (long (last (.getVarintList field)))))

(def ^:private ints-rule
  "A repeated integer rule: its varints, in wire order."
  (fn [^UnknownFieldSet$Field field] (mapv long (.getVarintList field))))

(def ^:private string-rule
  "A string rule: its UTF-8 value."
  (fn [^UnknownFieldSet$Field field]
    (.toStringUtf8 ^ByteString (last (.getLengthDelimitedList field)))))

(def ^:private strings-rule
  "A repeated string rule (`in`, `not_in`, `example`): every UTF-8 value, in
   wire order."
  (fn [^UnknownFieldSet$Field field]
    (mapv #(.toStringUtf8 ^ByteString %) (.getLengthDelimitedList field))))

(def ^:private float-rule
  "A `float` rule: its fixed32 bits, as the Java float."
  (fn [^UnknownFieldSet$Field field]
    (Float/intBitsToFloat (int (last (.getFixed32List field))))))

(def ^:private double-rule
  "A `double` rule: its fixed64 bits, as the Java double."
  (fn [^UnknownFieldSet$Field field]
    (Double/longBitsToDouble (long (last (.getFixed64List field))))))

(def ^:private floats-rule
  "A repeated `float` rule (`in`, `not_in`, `example`): every value, in wire
   order."
  (fn [^UnknownFieldSet$Field field]
    (mapv #(Float/intBitsToFloat (int %)) (.getFixed32List field))))

(def ^:private doubles-rule
  "A repeated `double` rule (`in`, `not_in`, `example`): every value, in wire
   order."
  (fn [^UnknownFieldSet$Field field]
    (mapv #(Double/longBitsToDouble (long %)) (.getFixed64List field))))

(declare merged)

(def ^:private message-rule
  "A message-valued rule (a well-known type, or `items` / `keys` / `values`):
   kept as its raw bytes, which no mapping of this slice reads yet. Its
   records are merged into one message (see `merged`), so a nested rule written
   as two dotted options is one value, as protobuf reads it."
  (fn [^UnknownFieldSet$Field field]
    [(merged field)]))

(def ^:private bytes-rule
  "A singular `bytes` rule: its raw value, the last on the wire."
  (fn [^UnknownFieldSet$Field field]
    (last (.getLengthDelimitedList field))))

(def ^:private bytes-list-rule
  "A repeated `bytes` rule: its raw values, in wire order."
  (fn [^UnknownFieldSet$Field field]
    (vec (.getLengthDelimitedList field))))

(defn- varints
  "The raw varint values of a rule field."
  [^UnknownFieldSet$Field field]
  (.getVarintList field))

(defn- uint64-value
  "A uint64 varint as the unsigned number it stands for (a BigInt)."
  [raw]
  (bigint (Long/toUnsignedString (long raw))))

(def ^:private uint64-rule
  "A uint64 rule: one varint, read unsigned."
  (fn [^UnknownFieldSet$Field field] (uint64-value (last (.getVarintList field)))))

(defn- fixed-rows
  "The rule rows of a fixed-width integer type, whose rules are fixed32 or
   fixed64 on the wire, never varints: `values` reads a rule's raw values and
   `convert` turns one into the number it stands for."
  [values convert]
  (let [one (fn [field] (convert (last (values field))))
        many (fn [field] (mapv convert (values field)))]
    {1 ["const" one] 2 ["lt" one] 3 ["lte" one] 4 ["gt" one] 5 ["gte" one]
     6 ["in" many] 7 ["not_in" many] 8 ["example" many]}))

(def ^:private rules-of
  "Per rule message (keyed by its `FieldRules` `type` field number), field
   number -> [rule name reader]. Every rule of the vendored file is named here,
   number for number (a test reads protoc's descriptor of the vendored file and
   compares), so a refusal names the rule instead of a number. Only a
   predefined-rule extension (field 1000 and up) has no row; it is spelled
   `<type>.#<number>`.

   A reader matters only for a rule `mappings` lowers; the others are refused
   by name, and their reader just keeps the raw value. The fixed-width types
   read fixed32 / fixed64 values (see `fixed-rows`). `example` is guidance
   rather than a constraint and is refused like any other unmapped rule."
  (let [numeric {1 ["const" int-rule] 2 ["lt" int-rule] 3 ["lte" int-rule]
                 4 ["gt" int-rule] 5 ["gte" int-rule] 6 ["in" ints-rule]
                 7 ["not_in" ints-rule] 8 ["example" ints-rule]}
        int64ish (-> numeric (dissoc 8) (assoc 9 ["example" ints-rule]))
        floaty {1 ["const" float-rule] 2 ["lt" float-rule] 3 ["lte" float-rule]
                4 ["gt" float-rule] 5 ["gte" float-rule] 6 ["in" floats-rule]
                7 ["not_in" floats-rule] 8 ["finite" int-rule]
                9 ["example" floats-rule]}
        doubly (assoc floaty 1 ["const" double-rule] 2 ["lt" double-rule]
                      3 ["lte" double-rule] 4 ["gt" double-rule]
                      5 ["gte" double-rule] 6 ["in" doubles-rule]
                      7 ["not_in" doubles-rule] 9 ["example" doubles-rule])
        flags (fn [names] (into {} (map (fn [[number name]] [number [name int-rule]]))
                                names))]
    {1 floaty                                          ; float
     2 doubly                                          ; double
     3 numeric                                         ; int32
     4 int64ish                                        ; int64
     5 numeric                                         ; uint32
     ;; uint64, sint32 and sint64 values are varints of another number:
     ;; unsigned 64 bits, and zigzag. Their own readers keep `declared`
     ;; truthful, though every rule of these families is refused today.
     6 (fixed-rows varints uint64-value)               ; uint64
     7 (fixed-rows varints                             ; sint32
                   #(com.google.protobuf.CodedInputStream/decodeZigZag32 (unchecked-int %)))
     8 (fixed-rows varints                             ; sint64
                   #(com.google.protobuf.CodedInputStream/decodeZigZag64 (long %)))
     9 (fixed-rows #(.getFixed32List ^UnknownFieldSet$Field %) ; fixed32
                   #(Integer/toUnsignedLong (int %)))
     10 (fixed-rows #(.getFixed64List ^UnknownFieldSet$Field %) ; fixed64
                    #(bigint (Long/toUnsignedString (long %))))
     11 (fixed-rows #(.getFixed32List ^UnknownFieldSet$Field %) ; sfixed32
                    #(long (int %)))
     12 (fixed-rows #(.getFixed64List ^UnknownFieldSet$Field %) ; sfixed64
                    long)
     13 {1 ["const" int-rule] 2 ["example" ints-rule]} ; bool
     14 (merge                                         ; string
         {1 ["const" string-rule] 2 ["min_len" uint64-rule]
          3 ["max_len" uint64-rule] 4 ["min_bytes" uint64-rule]
          5 ["max_bytes" uint64-rule] 6 ["pattern" string-rule]
          7 ["prefix" string-rule] 8 ["suffix" string-rule]
          9 ["contains" string-rule] 10 ["in" strings-rule]
          11 ["not_in" strings-rule] 19 ["len" uint64-rule]
          20 ["len_bytes" uint64-rule] 23 ["not_contains" string-rule]
          24 ["well_known_regex" int-rule] 25 ["strict" int-rule]
          34 ["example" strings-rule]}
         (flags {12 "email" 13 "hostname" 14 "ip" 15 "ipv4" 16 "ipv6" 17 "uri"
                 18 "uri_ref" 21 "address" 22 "uuid" 26 "ip_with_prefixlen"
                 27 "ipv4_with_prefixlen" 28 "ipv6_with_prefixlen"
                 29 "ip_prefix" 30 "ipv4_prefix" 31 "ipv6_prefix"
                 32 "host_and_port" 33 "tuuid" 35 "ulid" 37 "protobuf_fqn"
                 38 "protobuf_dot_fqn"}))
     15 (merge                                         ; bytes
         {1 ["const" bytes-rule] 13 ["len" uint64-rule]
          2 ["min_len" uint64-rule] 3 ["max_len" uint64-rule]
          4 ["pattern" string-rule] 5 ["prefix" bytes-rule]
          6 ["suffix" bytes-rule] 7 ["contains" bytes-rule]
          8 ["in" bytes-list-rule] 9 ["not_in" bytes-list-rule]
          14 ["example" bytes-list-rule]}
         (flags {10 "ip" 11 "ipv4" 12 "ipv6" 15 "uuid"}))
     16 {1 ["const" int-rule] 2 ["defined_only" int-rule] ; enum
         3 ["in" ints-rule] 4 ["not_in" ints-rule] 5 ["example" ints-rule]}
     18 {1 ["min_items" uint64-rule] 2 ["max_items" uint64-rule] ; repeated
         3 ["unique" int-rule] 4 ["items" message-rule]}
     19 {1 ["min_pairs" uint64-rule] 2 ["max_pairs" uint64-rule] ; map
         4 ["keys" message-rule] 5 ["values" message-rule]}
     20 {2 ["in" message-rule] 3 ["not_in" message-rule]} ; any
     21 {2 ["const" message-rule] 3 ["lt" message-rule]  ; duration
         4 ["lte" message-rule] 5 ["gt" message-rule] 6 ["gte" message-rule]
         7 ["in" message-rule] 8 ["not_in" message-rule]
         9 ["example" message-rule]}
     22 {2 ["const" message-rule] 3 ["lt" message-rule]  ; timestamp
         4 ["lte" message-rule] 7 ["lt_now" int-rule] 5 ["gt" message-rule]
         6 ["gte" message-rule] 8 ["gt_now" int-rule] 9 ["within" message-rule]
         10 ["example" message-rule]}
     28 {1 ["const" message-rule] 2 ["in" message-rule] ; field_mask
         3 ["not_in" message-rule] 4 ["example" message-rule]}}))

(def ^:private type-names
  "`FieldRules` `type` oneof field number -> the Proto name of that rule message."
  {1 "float" 2 "double" 3 "int32" 4 "int64" 5 "uint32" 6 "uint64" 7 "sint32"
   8 "sint64" 9 "fixed32" 10 "fixed64" 11 "sfixed32" 12 "sfixed64" 13 "bool"
   14 "string" 15 "bytes" 16 "enum" 18 "repeated" 19 "map" 20 "any"
   21 "duration" 22 "timestamp" 28 "field_mask"})

(defn- merged
  "Every length-delimited record of `field` as the one message they make.

   A non-repeated message field may arrive in several records: protoc 22.5 and
   older write one record of `(buf.validate.field)` per dotted option
   (`.string.min_len = 1, .string.max_len = 31` is two), 23.4 and newer one.
   Protobuf merges such records, and parsing their concatenation IS that merge
   (a scalar's last value wins, repeated values and nested messages merge), so
   no record is ever dropped. Nil when the field has no length-delimited
   record."
  ^ByteString [^UnknownFieldSet$Field field]
  (when-let [records (seq (.getLengthDelimitedList field))]
    (ByteString/copyFrom ^Iterable records)))

(defn- payload
  "Every length-delimited record of unknown field `number` of `options`,
   merged as protobuf merges a non-repeated message field (see `merged`)."
  ^ByteString [^UnknownFieldSet options number]
  (merged (.getField options (int number))))

(defn- sub-message
  "Unknown field `number` of `options`, parsed as a message; nil when absent."
  [^UnknownFieldSet options number]
  (when (.hasField options (int number))
    (when-let [bytes (payload options number)]
      (UnknownFieldSet/parseFrom bytes))))

(defn- rule-set
  "The `FieldRules` unknown field set `field` declares, or nil."
  ^UnknownFieldSet [^DescriptorProtos$FieldDescriptorProto field]
  (sub-message (.getUnknownFields (.getOptions ^Message field)) field-rules-number))

(declare declared rules-declared)

(defn- message-rules
  "The rules of one type's rule message `sub`: one `[rule-name value]` per rule
   carried, in field-number order. A rule field no table names is spelled
   `<type>.#<number>` so it still fails by name."
  [number sub]
  (let [type-name (get type-names number)
        layout (get rules-of number)]
    (into []
          (keep (fn [[number ^UnknownFieldSet$Field field]]
                  (let [name (str type-name
                                  "."
                                  (or (first (get layout (int number)))
                                      (str "#" number)))]
                    [name (when-let [reader (second (get layout (int number)))]
                            (reader field))])))
          (.asMap sub))))

(defn declared
  "`{:required? boolean :rules [[rule-name value] ...]}` for the protovalidate
   rules `field` carries, or nil when it carries none.

   A rule name is the Proto type and its rule (`int32.gte`, `string.pattern`), or
   `cel` for a CEL expression."
  [^DescriptorProtos$FieldDescriptorProto field]
  (some-> (rule-set field) rules-declared))

(defn- rules-declared
  "What `declared` answers, for the FieldRules unknown field set `rules`: a
   field's own, or the inner rules of `repeated.items`, `map.keys` or
   `map.values`."
  [^UnknownFieldSet rules]
  {:families (into [] (comp (filter #(.hasField rules (int %))) (map type-names))
                   (sort (keys type-names)))
   :required? (boolean (some-> (last (.getVarintList (.getField rules (int required-number))))
                               (not= 0)))
   :rules (into []
                (concat
                 (mapcat (fn [number]
                           (when-let [sub (sub-message rules number)]
                             (message-rules number sub)))
                         (sort (keys type-names)))
                 (map (fn [_] ["cel" nil])
                      (filterv cel-number (keys (.asMap rules))))
                 (when (.hasField rules (int ignore-number)) [["ignore" nil]])
                 (map (fn [number] [(str "#" number) nil])
                      (sort (remove (into (set (keys type-names))
                                          (conj cel-number required-number
                                                ignore-number))
                                    (keys (.asMap rules)))))))})

(defn presence-of
  "How a field's presence is expressed: the one place it is decided, for the
   wire facts `hive-domain.proto` records and for whether `required` applies.

   :oneof    an arm of a real oneof (mutually exclusive with its siblings)
   :explicit the field tracks absence on the wire: any message field, a proto3
             optional (scalar or message), a proto2 optional, a proto2 required
   :repeated a repeated field; the list itself is never absent
   :implicit a proto3 plain scalar or enum: the default value is on the wire

   group is the real oneof the field is an arm of, or nil. syntax is the
   file's syntax, proto3 or proto2."
  [^DescriptorProtos$FieldDescriptorProto field group syntax]
  (let [repeated? (= "LABEL_REPEATED" (str (.getLabel field)))
        message? (= "TYPE_MESSAGE" (str (.getType field)))
        proto2? (not= "proto3" syntax)]
    (cond
      group :oneof
      repeated? :repeated
      (.getProto3Optional field) :explicit
      proto2? :explicit
      message? :explicit
      :else :implicit)))

(defn any?
  "True when `field` carries a protovalidate rule at all."
  [^DescriptorProtos$FieldDescriptorProto field]
  (some? (declared field)))

;; --- rule type against field type --------------------------------------------
;; protovalidate admits one rule family per field shape (`int32` rules on an
;; `int32` field, `repeated` on a repeated one, `map` on a map, the scalar's own
;; family on its wrapper) and refuses any other at runtime as a type mismatch.
;; protoc accepts every combination, so the check is ours to make.

(def ^:private scalar-families
  "Proto field type -> the protovalidate rule family it admits."
  {"TYPE_DOUBLE" "double" "TYPE_FLOAT" "float" "TYPE_INT64" "int64"
   "TYPE_UINT64" "uint64" "TYPE_INT32" "int32" "TYPE_FIXED64" "fixed64"
   "TYPE_FIXED32" "fixed32" "TYPE_BOOL" "bool" "TYPE_STRING" "string"
   "TYPE_BYTES" "bytes" "TYPE_UINT32" "uint32" "TYPE_ENUM" "enum"
   "TYPE_SFIXED32" "sfixed32" "TYPE_SFIXED64" "sfixed64" "TYPE_SINT32" "sint32"
   "TYPE_SINT64" "sint64"})

(def ^:private message-families
  "Well-known message type -> the protovalidate rule family it admits."
  {".google.protobuf.Duration" "duration" ".google.protobuf.Timestamp" "timestamp"
   ".google.protobuf.Any" "any" ".google.protobuf.FieldMask" "field_mask"
   ".google.protobuf.DoubleValue" "double" ".google.protobuf.FloatValue" "float"
   ".google.protobuf.Int64Value" "int64" ".google.protobuf.UInt64Value" "uint64"
   ".google.protobuf.Int32Value" "int32" ".google.protobuf.UInt32Value" "uint32"
   ".google.protobuf.BoolValue" "bool" ".google.protobuf.StringValue" "string"
   ".google.protobuf.BytesValue" "bytes"})

(defn- element-family
  "The rule family one value of `field` admits, or nil (a domain message)."
  [^DescriptorProtos$FieldDescriptorProto field]
  (let [type (str (.getType field))]
    (if (= "TYPE_MESSAGE" type)
      (get message-families (.getTypeName field))
      (get scalar-families type))))

(defn- element-name
  [^DescriptorProtos$FieldDescriptorProto field]
  (or (element-family field)
      (let [type-name (.getTypeName field)]
        (if (.startsWith ^String type-name ".") (subs type-name 1) type-name))))

(defn field-shape
  "`{:family admitted-family-or-nil :name shape-name}` for `field`; `map?` says
   whether it is a map field (its entry type is known only to the index).
   A repeated field admits `repeated`, a map field `map`, anything else the
   family of its scalar or well-known type."
  [^DescriptorProtos$FieldDescriptorProto field map?]
  (cond
    map? {:family "map" :name "map"}
    (= "LABEL_REPEATED" (str (.getLabel field)))
    {:family "repeated" :name (str "repeated " (element-name field))}
    :else {:family (element-family field) :name (element-name field)}))

(defn- rule-family
  "The type family a rule name belongs to (`int32` of `int32.gte`), or nil for
   a rule of `FieldRules` itself (`cel`, `ignore`)."
  [rule]
  (let [dot (.indexOf ^String rule ".")
        family (if (neg? dot) rule (subs rule 0 dot))]
    (when (contains? (set (vals type-names)) family) family)))

(def ^:private element-parts
  "Element rule -> the part of the list or map type its inner FieldRules
   narrow: `repeated.items` the element, `map.keys` the key, `map.values` the
   value."
  {"repeated.items" :element "map.keys" :key "map.values" :value})

(defn- inner-rules
  "What `declared` answers for the inner FieldRules of an element rule, whose
   value is its one merged message (see `message-rule`)."
  [[^ByteString bytes]]
  (rules-declared (UnknownFieldSet/parseFrom bytes)))

(defn- mismatched-rule
  "The rule of `declared-rules` (as `declared` answers them) whose family the
   shape `family` does not admit, or nil.

   The family is the member of the FieldRules `type` oneof that is present,
   as protovalidate decides it, so an EMPTY rule message of the wrong family
   is a mismatch too: it is then named by the family itself (`int32`), and
   otherwise by the first rule of that family (`int32.gte`)."
  [family {:keys [families rules]}]
  (some (fn [found]
          (when (not= found family)
            (or (some (fn [[rule _]] (when (= found (rule-family rule)) rule)) rules)
                found)))
        families))

(defn- part-shapes
  "Element rule -> the shape of the values its inner rules constrain: the
   element of a repeated `field`, the key and the value of a map's `entry`
   (`[key-field value-field]`, nil for any other field)."
  [field entry]
  (let [[key-field value-field] entry
        shape (fn [part] (when part {:family (element-family part) :name (element-name part)}))]
    {"repeated.items" (shape field) "map.keys" (shape key-field)
     "map.values" (shape value-field)}))

(defn- inner-mismatch
  "`[rule field-type]` of the first element rule among `rules` whose inner
   rules the shape of its part does not admit, the rule named in full
   (`repeated.items.int32.gte`); nil when every one is admitted."
  [shapes rules]
  (some (fn [[rule value]]
          (when-let [{:keys [family name]} (get shapes rule)]
            (when-let [inner (mismatched-rule family (inner-rules value))]
              [(str rule "." inner) name])))
        rules))

(defn- field-location
  "Where in the .proto file a refused field rule is written: the field's own
   Proto name and number, which the neutral `:field` key (kebab-case) cannot
   be traced back to."
  [^DescriptorProtos$FieldDescriptorProto field]
  {:proto-field (.getName field) :number (.getNumber field)})

(defn no-type-mismatch!
  "Throws :hive-domain.proto/rule-type-mismatch, naming `message-id`,
   `field-key`, the rule and the shape it was refused for, when `field`
   carries a rule message of a family its shape does not admit (see
   `field-shape` and `mismatched-rule`), or an element rule (`repeated.items`,
   `map.keys`, `map.values`) whose inner rules the element, key or value does
   not admit. `entry` is `[key-field value-field]` of a map field's entry
   message, nil for any other field."
  [^DescriptorProtos$FieldDescriptorProto field entry message-id field-key]
  (let [{:keys [family name]} (field-shape field (some? entry))
        found (declared field)
        [rule field-type] (if-let [rule (mismatched-rule family found)]
                            [rule name]
                            (inner-mismatch (part-shapes field entry) (:rules found)))]
    (when rule
      (throw (ex-info (str "buf.validate rule " rule
                           " does not apply to a field of type " field-type)
                      {:error :hive-domain.proto/rule-type-mismatch
                       :message message-id
                       :field field-key
                       :location (field-location field)
                       :rule rule
                       :field-type field-type})))))

(defn no-schema-conflict!
  "Throws :hive-domain.proto/conflicting-constraint, naming `message-id` and
   `field-key`, when `field` carries both a `buf.validate` rule and our own
   `domain_schema` option: two sources for one value constraint.

   `domain_properties` alone is no conflict; it says nothing about the value."
  [^DescriptorProtos$FieldDescriptorProto field message-id field-key]
  (when (.hasField (.getUnknownFields (.getOptions ^Message field))
                   (int schema-option-number))
    (throw (ex-info "A field declares both domain_schema and a buf.validate rule"
                    {:error :hive-domain.proto/conflicting-constraint
                     :message message-id
                     :field field-key
                     :location (field-location field)}))))

(defn no-override-conflict!
  "Throws :hive-domain.proto/conflicting-constraint, naming `message-id` and
   `field-key`, when a field that carries a `buf.validate` rule is also given a
   schema by a `domain-gen.edn` `:overrides` entry (`overridden?`): the override
   would set the base the rule narrows, or be widened by it, so the two are one
   constraint too many, as with `domain_schema`.

   An override that adds only `:properties` says nothing about the value and is
   no conflict."
  [overridden? message-id field-key]
  (when overridden?
    (throw (ex-info "A field has both a domain-gen.edn override and a buf.validate rule"
                    {:error :hive-domain.proto/conflicting-constraint
                     :message message-id
                     :field field-key}))))

(defn no-presence-conflict!
  "Throws :hive-domain.proto/conflicting-constraint, naming `message-id` and
   `field-key`, when `field` carries `required = true` and its map-entry
   `properties` (from `domain_properties` or a properties override) carry the
   key `:optional`, whatever its value: two sources for one field's presence.
   Properties without `:optional` compose with `required`."
  [^DescriptorProtos$FieldDescriptorProto field properties message-id field-key]
  (when (and (contains? properties :optional) (:required? (declared field)))
    (throw (ex-info "A field states its presence both with buf.validate required and with :optional properties"
                    {:error :hive-domain.proto/conflicting-constraint
                     :message message-id
                     :field field-key
                     :location (field-location field)}))))

(defn no-required-held-arm!
  "Throws :hive-domain.proto/unsupported-rule, rule `required`, naming
   `message-id`, `field-key` and the oneof `group`, when `field` is an arm of
   a real oneof whose policy holds it (`:exactly-one`, `:at-most-one`) and
   carries `required = true`: protovalidate reads it as \"this arm is the one
   set\", and the neutral sum needs every variant optional. Under no policy the
   arm is a plain required key, which is exact."
  [^DescriptorProtos$FieldDescriptorProto field message-id field-key group]
  (when (:required? (declared field))
    (throw (ex-info "buf.validate rule required has no neutral type mapping on an arm of a oneof held by a policy"
                    {:error :hive-domain.proto/unsupported-rule
                     :message message-id
                     :field field-key
                     :oneof group
                     :rule "required"}))))

;; --- message and oneof rules -------------------------------------------------
;; `buf.validate.message` (MessageOptions 1159) and `buf.validate.oneof`
;; (OneofOptions 1159) constrain several fields at once: CEL over the message,
;; a group of which at most (or exactly) one is set, a oneof that must be set.
;; None of them is lowered yet, so each is refused by name rather than dropped.

(def ^:private message-rule-names
  "`MessageRules` field number -> rule name, from the vendored file."
  {3 "cel" 4 "oneof" 5 "cel_expression"})

(def ^:private oneof-rule-names
  "`OneofRules` field number -> rule name, from the vendored file."
  {1 "required"})

(defn- option-rule-names
  "The rule names `options` carries under extension 1159, prefixed by `scope`
   (`message.cel`, `oneof.required`), in field-number order; a number no table
   names is spelled `<scope>.#<number>`."
  [^Message options scope names]
  (when-let [rules (sub-message (.getUnknownFields options) field-rules-number)]
    (mapv (fn [number] (str scope "." (get names number (str "#" number))))
          (sort (keys (.asMap rules))))))

(defn no-message-rules!
  "Throws :hive-domain.proto/unsupported-rule when the message `descriptor`
   carries a `(buf.validate.message)` option, naming `message-id` and the rule,
   or when one of its oneofs carries a `(buf.validate.oneof)` option, naming the
   oneof too (as `(oneof-key oneof-index)`)."
  [^DescriptorProtos$DescriptorProto descriptor message-id oneof-key]
  (when-let [rule (first (option-rule-names (.getOptions descriptor)
                                            "message" message-rule-names))]
    (throw (ex-info (str "buf.validate rule " rule " has no neutral type mapping")
                    {:error :hive-domain.proto/unsupported-rule
                     :message message-id
                     :rule rule})))
  (doseq [[oneof-index ^DescriptorProtos$OneofDescriptorProto oneof]
          (map-indexed vector (.getOneofDeclList descriptor))]
    (when-let [rule (first (option-rule-names (.getOptions oneof)
                                              "oneof" oneof-rule-names))]
      (throw (ex-info (str "buf.validate rule " rule " has no neutral type mapping")
                      {:error :hive-domain.proto/unsupported-rule
                       :message message-id
                       :oneof (oneof-key oneof-index)
                       :rule rule})))))

;; --- the mapping -------------------------------------------------------------

(defn- narrow
  "`type` with its bound `key` narrowed to `value`: a bound already there is
   kept when it is the narrower one (`pick` chooses). Nil when `value` is past
   the edge of a long, where no integer lies."
  [type key pick value]
  (when (and (<= Long/MIN_VALUE value) (<= value Long/MAX_VALUE))
    (let [value (long value)]
      (assoc type key (if-let [old (get type key)] (pick old value) value)))))

(def ^:private integer-families
  "The integer rule families this slice lowers. `mappings` and the
   inverted-range check both read this one list."
  ["int32" "int64"])

(def ^:private integer-mappings
  "Integer rule name -> `(fn [type value])`, shared by every integer type. An
   exclusive bound is the next inclusive one, for an integer. Rules on one
   field narrow each other, as protovalidate requires all of them to hold;
   nil means the rule cannot be represented and is refused."
  {"gte" (fn [type value] (narrow type :min max value))
   "lte" (fn [type value] (narrow type :max min value))
   "gt" (fn [type value] (narrow type :min max (inc' value)))
   "lt" (fn [type value] (narrow type :max min (dec' value)))
   "const" (fn [type value] (some-> (narrow type :min max value)
                                    (narrow :max min value)))})

(defn- inverted-range
  "The upstream rule id of an inverted range among `rules`, or nil.
   protovalidate reads an upper bound below a lower one (`gt 10, lt 5`) as the
   values OUTSIDE the interval (rule `int32.gt_lt_exclusive`), which one
   integer range cannot hold."
  [rules]
  (let [by-name (into {} rules)]
    (some (fn [prefix]
            (some (fn [[lower upper]]
                    (let [low (get by-name (str prefix "." lower))
                          high (get by-name (str prefix "." upper))]
                      (when (and low high (< high low))
                        (str prefix "." lower "_" upper "_exclusive"))))
                  [["gt" "lt"] ["gt" "lte"] ["gte" "lt"] ["gte" "lte"]]))
          integer-families)))

(defn- integer-rows
  [prefix]
  (into {} (map (fn [[rule f]] [(str prefix "." rule) f])) integer-mappings))

(def mappings
  "Rule name -> `(fn [type value])` answering the type with that rule applied:
   the whole of what this slice understands. A rule name absent here is refused
   by `apply-rules`."
  (merge (into {} (mapcat integer-rows) integer-families)
         ;; A string length is a uint64: one past the largest long has no
         ;; neutral form, so the mapping answers nil and the rule is refused.
         {"string.min_len" (fn [type value]
                             (when (<= value Long/MAX_VALUE) (assoc type :min (long value))))
          "string.max_len" (fn [type value]
                             (when (<= value Long/MAX_VALUE) (assoc type :max (long value))))}
         ;; An item or pair count bounds the list or map itself, and narrows
         ;; a bound already there; a count past the largest long is refused.
         {"repeated.min_items" (fn [type value] (narrow type :min max value))
          "repeated.max_items" (fn [type value] (narrow type :max min value))
          "map.min_pairs" (fn [type value] (narrow type :min max value))
          "map.max_pairs" (fn [type value] (narrow type :max min value))}))

(def ^:private refusal-reasons
  "Rule name -> why it is refused, where the reason is not just that the
   algebra lacks a part for it. Read into the refusal's message."
  {"string.pattern"
   (str "protovalidate patterns are RE2 and the Malli projection runs"
        " java.util.regex; the two accept different sets (\"^[a-z]+$\" accepts"
        " \"abc\\n\" in Java and not in RE2), so an exact lowering needs an"
        " owner decision")})

(defn- refusal-message
  [rule]
  (str "buf.validate rule " rule " has no neutral type mapping"
       (when-let [reason (get refusal-reasons rule)] (str ": " reason))))

(defn- enum-narrowing
  "An enum rule as a narrowing of the members `type` admits: keep the declared
   members (`{:key :number}`, see `apply-rules`) whose number `admits?` the
   rule's value. The type is kept as it is while every declared member stays,
   and is the enum of those left otherwise; nil (refused) when none is left or
   the members are unknown."
  [admits?]
  (fn [type value members]
    (let [current (if (= :enum (:kind type))
                    (set (:members type))
                    (set (map :key members)))
          kept (filterv #(and (contains? current (:key %)) (admits? (long (:number %)) value))
                        members)]
      (cond
        (empty? kept) nil
        (= (count kept) (count members)) type
        :else {:kind :enum :members (mapv :key kept)}))))

(def ^:private enum-mappings
  "Enum rule name -> `(fn [type value members])`. The neutral enum of a field
   is its declared members without the zero sentinel, and admits no number
   outside them, so `defined_only` changes nothing; `in`, `not_in` and `const`
   keep the members whose numbers they admit. `example` has no row."
  {"enum.defined_only" (fn [type _ members] (when (seq members) type))
   "enum.in" (enum-narrowing (fn [number value] (contains? (set value) number)))
   "enum.not_in" (enum-narrowing (fn [number value] (not (contains? (set value) number))))
   "enum.const" (enum-narrowing (fn [number value] (= number value)))})

(defn- refuse-rule!
  "Throws :hive-domain.proto/unsupported-rule for `rule`, naming the message,
   the field and, when known, the location `site` carries."
  [site rule]
  (throw (ex-info (refusal-message rule)
                  (merge {:error :hive-domain.proto/unsupported-rule}
                         (select-keys site [:message :field :location])
                         {:rule rule}))))

(declare lower-rules)

(defn- apply-rule
  "`type` with one `[rule value]` applied, or nil when no row lowers it. An
   element rule lowers its inner rules on its part of the type, through the
   same table, each named under the element rule."
  [type [rule value] {:keys [site prefix members]}]
  (if-let [part (get element-parts rule)]
    (when-let [inner (get type part)]
      (assoc type part (lower-rules inner (inner-rules value) site (str prefix rule "."))))
    (if-let [narrowing (get enum-mappings rule)]
      (narrowing type value @members)
      (some-> (get mappings rule) (apply [type value])))))

(defn- lower-rules
  "`type` with the rules `found` (as `declared` answers them) applied, in wire
   order, each refused by `prefix` and its name when no row lowers it. Under a
   prefix (the inner rules of an element rule) `required` is refused too: an
   element is never absent."
  [type {:keys [rules required?]} site prefix]
  (let [refuse! #(refuse-rule! site (str prefix %))
        context {:site site
                 :prefix prefix
                 :members (delay (when (= :ref (:kind type))
                                   (some-> (:members-of site) (apply [(:id type)]))))}]
    (when (and required? (seq prefix)) (refuse! "required"))
    (some-> (inverted-range rules) refuse!)
    (reduce (fn [type rule]
              (or (apply-rule type rule context) (refuse! (first rule))))
            type
            rules)))

(defn apply-rules
  "`type` with every rule `field` carries applied, in wire order. `site` names
   the field in a refusal: `{:message message-id :field field-key}`, and
   optionally `:location` (where the option is written) and `:members-of`, a
   function from an enum type id to its declared members `[{:key :number}]`,
   which the enum rules need.

   Throws :hive-domain.proto/unsupported-rule, carrying the message, the field
   and the rule, for a rule no row of `mappings` covers."
  ([type field message-id field-key]
   (apply-rules type field {:message message-id :field field-key}))
  ([type ^DescriptorProtos$FieldDescriptorProto field site]
   (lower-rules type (declared field)
                (update site :location #(or % (field-location field))) "")))

(defn optional?
  "Whether a field Proto lets be absent (`optional?`) stays optional under its
   rules: `required = true` makes it required. Presence is `presence-of`'s
   (`group` the real oneof the field is an arm of, `syntax` the file's): on a
   field without presence (a plain proto3 scalar or enum, a repeated or a map
   field) protovalidate reads `required` as \"not the zero value\" or \"not
   empty\", which the neutral type cannot say: refused as
   :hive-domain.proto/unsupported-rule, rule `required`, naming `message-id`
   and `field-key`."
  [^DescriptorProtos$FieldDescriptorProto field group syntax message-id field-key
   optional?]
  (if-not (:required? (declared field))
    optional?
    (let [presence (presence-of field group syntax)]
      (if (#{:repeated :implicit} presence)
        (throw (ex-info "buf.validate rule required has no neutral type mapping on a field without presence"
                        {:error :hive-domain.proto/unsupported-rule
                         :message message-id
                         :field field-key
                         :location (field-location field)
                         :rule "required"}))
        false))))
