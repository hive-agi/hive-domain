(ns hive-domain.proto-validate-readers-test
  "The readers behind `declared`
   and the `domain_schema` deprecation line.

   Every fixture is wire bytes written by hand, so no test depends on protoc."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.proto :as proto]
            [hive-domain.proto.validate :as validate])
  (:import [com.google.protobuf DescriptorProtos$DescriptorProto
            DescriptorProtos$FieldDescriptorProto
            DescriptorProtos$FieldDescriptorProto$Label
            DescriptorProtos$FieldDescriptorProto$Type DescriptorProtos$FieldOptions
            DescriptorProtos$FileDescriptorProto DescriptorProtos$FileDescriptorSet]
           [java.io StringWriter]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; --- wire bytes by hand ------------------------------------------------------

(defn- varint-bytes
  "The varint of `n`, read as an UNSIGNED 64-bit value (so -1 is 2^64-1)."
  [n]
  (loop [n (long n) out []]
    (if (neg? (Long/compareUnsigned n 0x80))
      (conj out n)
      (recur (unsigned-bit-shift-right n 7) (conj out (bit-or 0x80 (bit-and n 0x7f)))))))

(defn- vi [number value]
  (into (varint-bytes (bit-shift-left number 3)) (varint-bytes value)))

(defn- little-endian [n width]
  (mapv #(bit-and (unsigned-bit-shift-right (long n) (* 8 %)) 0xff) (range width)))

(defn- f32 [number value]
  (into (varint-bytes (bit-or (bit-shift-left number 3) 5))
        (little-endian (Float/floatToIntBits (float value)) 4)))

(defn- f64 [number value]
  (into (varint-bytes (bit-or (bit-shift-left number 3) 1))
        (little-endian (Double/doubleToLongBits (double value)) 8)))

(defn- ld [number & body]
  (let [body (vec (apply concat body))]
    (-> (varint-bytes (bit-or (bit-shift-left number 3) 2))
        (into (varint-bytes (count body)))
        (into body))))

(defn- wire ^bytes [& records]
  (byte-array (map unchecked-byte (apply concat records))))

(defn- field-of
  [name type number options]
  (-> (DescriptorProtos$FieldDescriptorProto/newBuilder)
      (.setName name) (.setNumber (int number)) (.setJsonName name)
      (.setType (DescriptorProtos$FieldDescriptorProto$Type/valueOf (str "TYPE_" type)))
      (.setLabel DescriptorProtos$FieldDescriptorProto$Label/LABEL_OPTIONAL)
      (.setOptions (DescriptorProtos$FieldOptions/parseFrom ^bytes options))
      .build))

(defn- rules-of [rule-bytes]
  (:rules (validate/declared (field-of "v" "STRING" 1 (wire (ld 1159 rule-bytes))))))

;; --- row 1: every uint64 rule is read unsigned -------------------------------

(def ^:private uint64-rules
  "[family-number family-name rule-number rule-name] of every uint64 rule field
   of the vendored validate.proto."
  [[14 "string" 2 "min_len"] [14 "string" 3 "max_len"] [14 "string" 4 "min_bytes"]
   [14 "string" 5 "max_bytes"] [14 "string" 19 "len"] [14 "string" 20 "len_bytes"]
   [15 "bytes" 13 "len"] [15 "bytes" 2 "min_len"] [15 "bytes" 3 "max_len"]
   [18 "repeated" 1 "min_items"] [18 "repeated" 2 "max_items"]
   [19 "map" 1 "min_pairs"] [19 "map" 2 "max_pairs"]])

(deftest every-uint64-rule-is-read-as-the-number-it-is
  (doseq [[family family-name number rule-name] uint64-rules
          [raw expected] [[0 0]
                          [Long/MIN_VALUE 9223372036854775808N]   ; 2^63
                          [-1 18446744073709551615N]]]            ; 2^64-1
    (let [[[rule value]] (rules-of (ld family (vi number raw)))]
      (is (= [(str family-name "." rule-name) expected] [rule value])
          (str family-name "." rule-name " at " expected)))))

;; --- row 2: float and double list rules read every value ---------------------

(deftest float-and-double-list-rules-read-every-value
  (testing "float in / not_in / example"
    (is (= [["float.in" [1.5 2.5]] ["float.not_in" [3.0]] ["float.example" [4.0 5.0]]]
           (rules-of (ld 1 (f32 6 1.5) (f32 6 2.5) (f32 7 3.0) (f32 9 4.0) (f32 9 5.0))))))
  (testing "double in / not_in / example"
    (is (= [["double.in" [1.25 2.25]] ["double.not_in" [3.0]] ["double.example" [4.0]]]
           (rules-of (ld 2 (f64 6 1.25) (f64 6 2.25) (f64 7 3.0) (f64 9 4.0))))))
  (testing "a singular float rule still reads one value"
    (is (= [["float.gte" 1.5]] (rules-of (ld 1 (f32 5 1.5)))))))

;; --- row 3: string list rules read every value -

(defn- text [s] (map int s))

(deftest string-list-rules-read-every-value
  (testing "string in / not_in / example are repeated: every value, in wire order"
    (is (= [["string.in" ["a" "b"]] ["string.not_in" ["c"]] ["string.example" ["d" "e"]]]
           (rules-of (ld 14 (ld 10 (text "a")) (ld 10 (text "b")) (ld 11 (text "c"))
                         (ld 34 (text "d")) (ld 34 (text "e")))))))
  (testing "a singular string rule still reads one value, the last"
    (is (= [["string.prefix" "y"]]
           (rules-of (ld 14 (ld 7 (text "x")) (ld 7 (text "y"))))))))

;; --- the domain_schema deprecation line --------------------------------------

(defn- generation-stderr
  "What generating rv/v1/m.proto with `fields` in message M writes to stderr."
  [fields]
  (let [message (reduce (fn [b f]
                          (.addField b ^DescriptorProtos$FieldDescriptorProto f))
                        (-> (DescriptorProtos$DescriptorProto/newBuilder) (.setName "M"))
                        fields)
        file (-> (DescriptorProtos$FileDescriptorProto/newBuilder)
                 (.setName "rv/v1/m.proto") (.setPackage "rv.v1") (.setSyntax "proto3")
                 (.addMessageType (.build message))
                 .build)
        set (-> (DescriptorProtos$FileDescriptorSet/newBuilder) (.addFile file) .build)
        err (StringWriter.)]
    (binding [*err* err]
      (proto/descriptor->domain set {:namespace 'rv.generated :domain-id :rv/v1
                                     :domain-version "1.0.0" :tooling? false}))
    (str err)))

(defn- schema-option [text]
  (wire (ld 50001 (map int text))))

(deftest domain-schema-prints-one-deprecation-line-per-run
  (testing "two fields with domain_schema: ONE line naming both"
    (let [lines (str/split-lines
                 (generation-stderr [(field-of "a" "INT64" 1 (schema-option "[:int {:min 1}]"))
                                     (field-of "b" "INT64" 2 (schema-option "[:int {:max 9}]"))
                                     (field-of "c" "INT64" 3 (wire))]))]
      (is (= 1 (count lines)))
      (is (str/includes? (first lines) "DEPRECATED"))
      (is (str/includes? (first lines) "rv.v1.M.a, rv.v1.M.b"))
      (is (not (str/includes? (first lines) "rv.v1.M.c")))
      (is (str/includes? (first lines) "buf.validate"))
      (is (str/includes? (first lines) ":overrides"))))
  (testing "no field with domain_schema: nothing is printed"
    (is (= "" (generation-stderr [(field-of "c" "INT64" 1 (wire))])))))

(deftest the-deprecation-line-is-nil-without-fields
  (is (nil? (proto/deprecation-line [])))
  (testing "it promises the refusal for a later version and names no number"
    (let [line (proto/deprecation-line ["M.a"])]
      (is (str/ends-with? line "a later version refuses domain_schema."))
      (is (nil? (re-find #"\d+\.\d+" line))))))
