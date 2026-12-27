(ns hive-domain.proto.type
  "A Proto descriptor as a neutral type (`hive-domain.core.type`).

   This is the mapping from Proto3 to the algebra, apart from what a DomainSpec
   puts around it: the neutral type a scalar, a well-known type, a field, a map
   entry and a message stand for, and the sum a real oneof is under a policy.

   It requires the algebra, the pure oneof tables, the Malli adapter and the
   protovalidate reader (as `validate`), the adapter because an override is
   declared as a Malli form and because the one group no sum carries keeps its
   Malli form, the reader because a `buf.validate` rule on a field is a fact
   about that field's value. It requires nothing else of hive-domain and
   nothing of hive-spi.

   It derives no name either. What it is told comes as plain data beside the
   descriptors:

     index      full Proto name (`.pkg.Name`) -> `{:id type-id :map-entry?
                boolean :descriptor DescriptorProto}`, for every message and
                enum a field may name;
     overrides  `{:aliases {keyword form} :fields {type-id {field-key
                declaration}}}`, a declaration being a Malli form, an alias, or
                `{:schema form-or-alias :properties map-entry-properties}`;
     policy     a normalized oneof policy (`hive-domain.proto.oneof/normalize`);
     fields     `[field-key FieldDescriptorProto]` pairs, in the order the
                record lists them;
     oneofs     `{group-key [arm keys in declaration order]}`, the real oneofs
                of the message, its arms being keys of `fields`."
  (:require [hive-domain.adapter.malli :as malli]
            [hive-domain.core.type :as t]
            [hive-domain.proto.oneof :as oneof]
            [hive-domain.proto.validate :as validate])
  (:import [com.google.protobuf
            DescriptorProtos$DescriptorProto
            DescriptorProtos$FieldDescriptorProto]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private well-known-types
  "Proto well-known type -> the neutral type it stands for in a domain.

   The wrappers of `double` and `float` have always been Malli's strict
   `:double`, unlike a `double` field, which also admits an integer. The
   algebra has one float, so the two wrappers stay that Malli form, kept
   opaque, until what is emitted may change."
  {".google.protobuf.Timestamp" (t/string)
   ".google.protobuf.Duration" (t/string)
   ".google.protobuf.Any" (t/any)
   ".google.protobuf.Struct" (t/record [] {:closed false})
   ".google.protobuf.Value" (t/any)
   ".google.protobuf.ListValue" (t/list (t/any))
   ".google.protobuf.BoolValue" (t/bool)
   ".google.protobuf.BytesValue" (t/any)
   ".google.protobuf.DoubleValue" (malli/raise :double)
   ".google.protobuf.FloatValue" (malli/raise :double)
   ".google.protobuf.Int32Value" (t/int)
   ".google.protobuf.Int64Value" (t/int)
   ".google.protobuf.StringValue" (t/string)
   ".google.protobuf.UInt32Value" (t/int {:min 0})
   ".google.protobuf.UInt64Value" (t/int {:min 0})})

(def ^:private field-types
  "Proto field type -> its wire `:kind` and, for a scalar, its neutral `:type`.
   A named reference (message, enum, group) has no scalar type.

   `bytes` is `any`, as its Malli form has always been `:any`: the wire kind
   keeps the fact, and the type can follow when what is emitted may change."
  {"TYPE_DOUBLE" {:kind :double :type (t/float)}
   "TYPE_FLOAT" {:kind :float :type (t/float)}
   "TYPE_INT64" {:kind :int64 :type (t/int)}
   "TYPE_UINT64" {:kind :uint64 :type (t/int {:min 0})}
   "TYPE_INT32" {:kind :int32 :type (t/int)}
   "TYPE_FIXED64" {:kind :fixed64 :type (t/int {:min 0})}
   "TYPE_FIXED32" {:kind :fixed32 :type (t/int {:min 0})}
   "TYPE_BOOL" {:kind :bool :type (t/bool)}
   "TYPE_STRING" {:kind :string :type (t/string)}
   "TYPE_GROUP" {:kind :group}
   "TYPE_MESSAGE" {:kind :message}
   "TYPE_BYTES" {:kind :bytes :type (t/any)}
   "TYPE_UINT32" {:kind :uint32 :type (t/int {:min 0})}
   "TYPE_ENUM" {:kind :enum}
   "TYPE_SFIXED32" {:kind :sfixed32 :type (t/int)}
   "TYPE_SFIXED64" {:kind :sfixed64 :type (t/int)}
   "TYPE_SINT32" {:kind :sint32 :type (t/int)}
   "TYPE_SINT64" {:kind :sint64 :type (t/int)}})

(defn field-type
  "The wire `:kind` of `field` and, for a scalar, its neutral `:type`; nil for
   a Proto field type this mapping does not know."
  [^DescriptorProtos$FieldDescriptorProto field]
  (get field-types (str (.getType field))))

(declare value-type)

(defn- map-type
  [index node]
  (let [[key-field value-field]
        (.getFieldList ^DescriptorProtos$DescriptorProto (:descriptor node))]
    (t/map (value-type index key-field)
           (value-type index value-field))))

(defn- referenced-type
  "Neutral type of a field that names a type: a well-known type's own, a map
   for a map entry, else a reference to the domain type."
  [index ^DescriptorProtos$FieldDescriptorProto field]
  (let [type-name (.getTypeName field)]
    (or (get well-known-types type-name)
        (when-let [node (get index type-name)]
          (if (:map-entry? node)
            (map-type index node)
            (t/ref (:id node))))
        (throw (ex-info "Unknown Proto type reference"
                        {:error :hive-domain.proto/unknown-type
                         :field (.getName field)
                         :type-name type-name})))))

(defn- resolve-override
  "The neutral type an override declares, and the map-entry properties it adds.

   A keyword resolves against `:aliases` first; anything else is taken as a
   Malli form verbatim. The form is raised: one the algebra has no kind for is
   kept opaque, so it reaches the schema exactly as it was written."
  [aliases declaration]
  (let [{:keys [schema properties]} (if (map? declaration)
                                      declaration
                                      {:schema declaration})
        form (get aliases schema schema)]
    {:type (when form (malli/raise form))
     :properties properties}))

(defn- map-field?
  "True when `field` is a Proto map: a repeated field of a map-entry message."
  [index ^DescriptorProtos$FieldDescriptorProto field]
  (boolean (and (= "TYPE_MESSAGE" (str (.getType field)))
                (:map-entry? (get index (.getTypeName field))))))

(defn- map-entry-fields
  "`[key-field value-field]` of a map field's entry message, nil for any
   other field."
  [index ^DescriptorProtos$FieldDescriptorProto field]
  (when (map-field? index field)
    (vec (.getFieldList ^DescriptorProtos$DescriptorProto
                        (:descriptor (get index (.getTypeName field)))))))

(defn- enum-members
  "The declared members `[{:key :number}]` of the enum `type-id` names, as its
   neutral enum holds them (an index enum node's `:members`), or nil."
  [index type-id]
  (some #(when (= type-id (:id %)) (:members %)) (vals index)))

(defn value-type
  "Neutral type of one field's value. `override`, when given, replaces the BASE
   value type; Proto keeps its say over cardinality."
  ([index field] (value-type index field nil))
  ([index ^DescriptorProtos$FieldDescriptorProto field override]
   (let [base (or override
                  (:type (field-type field))
                  (referenced-type index field))
         repeated? (= "LABEL_REPEATED" (str (.getLabel field)))
         map? (map-field? index field)]
     (if (and repeated? (not map?))
       (t/list base)
       base))))

(defn- optional-field?
  [^DescriptorProtos$FieldDescriptorProto field]
  (or (.getProto3Optional field)
      (.hasOneofIndex field)
      (= "LABEL_REPEATED" (str (.getLabel field)))))

(defn- record-field
  "One field of a message as a neutral field: optional when Proto lets it be
   absent, with the value type an override may replace.

   The map-entry properties an override adds are Malli's own, so the adapter
   reads them, `:optional` included, as the entry they have always produced.

   A field carrying the standard `buf.validate.field` rules takes them as
   constraints on its neutral type (see `hive-domain.proto.validate`), and
   `required` as its presence. A field carrying those rules is refused, naming
   the field, when it also carries our own `domain_schema`, when a
   `domain-gen.edn` override gives it a schema (properties alone compose), or
   when a rule's type does not match the field's."
  [index overrides type-id group syntax [field-key field]]
  (let [{:keys [type properties]}
        (some->> (get-in overrides [:fields type-id field-key])
                 (resolve-override (:aliases overrides)))
        validated? (validate/any? field)
        _ (when validated?
            (validate/no-schema-conflict! field type-id field-key)
            (validate/no-override-conflict! (some? type) type-id field-key)
            (validate/no-presence-conflict! field properties type-id field-key)
            (validate/no-type-mismatch! field (map-entry-fields index field)
                                        type-id field-key))
        value (cond-> (value-type index field type)
                validated? (validate/apply-rules field {:message type-id
                                                        :field field-key
                                                        :members-of #(enum-members index %)}))
        optional? (cond->> (optional-field? field)
                    validated? (validate/optional? field group syntax type-id field-key))]
    (if (seq properties)
      (malli/raise-field field-key
                         (cond-> properties optional? (assoc :optional true))
                         value)
      (t/field field-key value (if optional? :optional :required)))))

(defn- sum-of
  "The sum a held oneof is, from its `[policy arms]` (see `oneof/held`). Nil
   for one arm held to at most one: it constrains nothing, so it is no sum."
  [[policy arms]]
  (case policy
    :exactly-one (t/sum arms :required)
    :at-most-one (when (< 1 (count arms)) (t/sum arms :optional))))

(defn message-type
  "The neutral type of the message `type-id`: a closed record of `fields`, in
   the order given, with one sum per real oneof of `oneofs` the policy holds.

   A group that is no sum (see `sum-of`) still shapes the sampling cases
   `oneof/constrain-held` writes. A message with one takes its form from
   there and raises it, so the type lowers to the form that was always
   emitted, kept opaque when no record carries it."
  ([index overrides policy type-id fields oneofs]
   (message-type index overrides policy type-id fields oneofs "proto3"))
  ([index overrides policy type-id fields oneofs syntax]
   (let [by-key (into {} fields)]
     (doseq [[group arms] oneofs
             :when (some sum-of (oneof/held policy type-id {group arms}))
             arm arms]
       (validate/no-required-held-arm! (get by-key arm) type-id arm group)))
   (let [group-of (into {} (for [[group arms] oneofs arm arms] [arm group]))
         product (t/record (mapv (fn [[field-key :as pair]]
                                   (record-field index overrides type-id
                                                 (group-of field-key) syntax pair))
                                 fields))
         held (oneof/held policy type-id oneofs)
         sums (into [] (keep sum-of) held)]
     (if (= (count held) (count sums))
       (t/record (:fields product) {:sums sums})
       (malli/raise (oneof/constrain-held (malli/lower product) held))))))
