(ns hive-domain.proto.options
  "Read hive-domain custom options from Proto descriptors as raw values.

   Custom options arrive as unknown fields, because their generated extension
   classes are not on the classpath; the field numbers in
   `proto/hive/domain/v1/options.proto` are the contract. This namespace only
   collects: it returns option text, bytes or booleans, never interpreting them."
  (:import [com.google.protobuf ByteString Message UnknownFieldSet
            UnknownFieldSet$Field]
           [com.google.protobuf DescriptorProtos$MethodDescriptorProto
            DescriptorProtos$ServiceDescriptorProto]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def service-numbers
  "ServiceOptions field numbers -> [key cardinality kind]."
  {50101 [:state :one :text]
   50102 [:initial :one :text]
   50103 [:invariants :many :text]
   50104 [:liveness :many :text]
   50105 [:laws :many :text]
   50106 [:state-domain :one :text]
   50107 [:terminates :one :bool]
   50108 [:types :many :text]
   50109 [:terminal :one :text]})

(def method-numbers
  "MethodOptions field numbers -> [key cardinality kind]."
  {50201 [:guard :one :text]
   50202 [:updates :one :text]
   50203 [:input-domain :one :text]
   50204 [:fairness :one :text]
   50205 [:laws :many :text]
   50206 [:refinement-contract :one :message]
   50207 [:refinement-tree :one :text]})

(def ^:private decoders
  "Kind -> how one unknown field yields its values, in wire order."
  {:text (fn [^UnknownFieldSet$Field field]
           (mapv #(.toStringUtf8 ^ByteString %) (.getLengthDelimitedList field)))
   ;; A message option may arrive in several records: protoc 22.5 and older
   ;; write one per dotted option (`(refinement_contract).pre = ...` and
   ;; `(refinement_contract).post = ...` are two). Protobuf merges them, and
   ;; parsing their concatenation is that merge, so they are one value here.
   :message (fn [^UnknownFieldSet$Field field]
              (when-let [records (seq (.getLengthDelimitedList field))]
                [(ByteString/copyFrom ^Iterable records)]))
   :bool (fn [^UnknownFieldSet$Field field]
           (mapv #(not (zero? (long %))) (.getVarintList field)))})

(defn- field-values
  "Every value of unknown field `number`, decoded as `kind`, in wire order."
  [^UnknownFieldSet unknown number kind]
  (when (.hasField unknown (int number))
    ((get decoders kind) (.getField unknown (int number)))))

(defn unknown-utf8
  "The UTF-8 value of custom option `number` on `options`, or nil."
  [^Message options number]
  (first (field-values (.getUnknownFields options) number :text)))

(defn- declared
  "`{key value}` of the options in `numbers` that `options` declares."
  [^Message options numbers]
  (let [unknown (.getUnknownFields options)]
    (into {}
          (keep (fn [[number [k cardinality kind]]]
                  (when-let [values (seq (field-values unknown number kind))]
                    [k (if (= :many cardinality) (vec values) (last values))])))
          numbers)))

(defn service-options
  "The hive-domain behaviour options a service declares, as raw values."
  [^DescriptorProtos$ServiceDescriptorProto service]
  (declared (.getOptions service) service-numbers))

(defn method-options
  "The hive-domain behaviour options a method declares, as raw values."
  [^DescriptorProtos$MethodDescriptorProto method]
  (declared (.getOptions method) method-numbers))
