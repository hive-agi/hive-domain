(ns hive-domain.proto-validate-records-test
  "One option message in several records.

   protoc 22.5 and older write one record of an option extension per dotted
   option: `(buf.validate.field).string.min_len = 1, (buf.validate.field)
   .string.max_len = 31` is two records of FieldOptions field 1159. protoc 23.4
   and newer write one. Protobuf merges repeated records of a non-repeated
   message field, so both descriptor sets must read the same.

   The fixtures are wire bytes written by hand, so no test depends on which
   protoc is on the PATH. The first fixture is byte for byte what protoc
   3.21.12 writes for the `table` field."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.proto :as proto]
            [hive-domain.proto.options :as options]
            [hive-domain.proto.validate :as validate])
  (:import [com.google.protobuf ByteString DescriptorProtos$DescriptorProto
            DescriptorProtos$FieldDescriptorProto
            DescriptorProtos$FieldDescriptorProto$Label
            DescriptorProtos$FieldDescriptorProto$Type DescriptorProtos$FieldOptions
            DescriptorProtos$FileDescriptorProto DescriptorProtos$FileDescriptorSet
            DescriptorProtos$MessageOptions DescriptorProtos$MethodDescriptorProto
            DescriptorProtos$MethodOptions DescriptorProtos$OneofDescriptorProto
            DescriptorProtos$OneofOptions]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; --- wire bytes by hand ------------------------------------------------------

(defn- varint-bytes [n]
  (loop [n (long n) out []]
    (if (< n 0x80)
      (conj out n)
      (recur (unsigned-bit-shift-right n 7) (conj out (bit-or 0x80 (bit-and n 0x7f)))))))

(defn- vi
  "Wire bytes of varint field `number` holding `value`."
  [number value]
  (into (varint-bytes (bit-shift-left number 3)) (varint-bytes value)))

(defn- ld
  "Wire bytes of length-delimited field `number` holding the bytes `body`."
  [number & body]
  (let [body (vec (apply concat body))]
    (-> (varint-bytes (bit-or (bit-shift-left number 3) 2))
        (into (varint-bytes (count body)))
        (into body))))

(defn- text [s] (map int s))

(defn- wire ^bytes [& records]
  (byte-array (map unchecked-byte (apply concat records))))

(def ^:private int32-rules 3)
(def ^:private string-rules 14)
(def ^:private repeated-rules 18)

;; --- descriptors by hand -----------------------------------------------------

(defn- field-of
  "A FieldDescriptorProto `name` (number 1) of `type` (`STRING`, `INT32`),
   whose FieldOptions are the wire bytes `records`."
  [name type records & {:keys [repeated? oneof]}]
  (cond-> (-> (DescriptorProtos$FieldDescriptorProto/newBuilder)
              (.setName name) (.setNumber 1) (.setJsonName name)
              (.setType (DescriptorProtos$FieldDescriptorProto$Type/valueOf (str "TYPE_" type)))
              (.setLabel (if repeated?
                           DescriptorProtos$FieldDescriptorProto$Label/LABEL_REPEATED
                           DescriptorProtos$FieldDescriptorProto$Label/LABEL_OPTIONAL))
              (.setOptions (DescriptorProtos$FieldOptions/parseFrom (apply wire records))))
    oneof (.setOneofIndex (int oneof))
    true .build))

(defn- message-of
  "Message M with `fields`; `options` and `oneof-options` are the wire bytes of
   its MessageOptions and of the OneofOptions of its one oneof `o`."
  [fields & {:keys [options oneof-options]}]
  (let [builder (-> (DescriptorProtos$DescriptorProto/newBuilder) (.setName "M"))]
    (doseq [field fields] (.addField builder ^DescriptorProtos$FieldDescriptorProto field))
    (when options
      (.setOptions builder (DescriptorProtos$MessageOptions/parseFrom (apply wire options))))
    (when oneof-options
      (.addOneofDecl builder
                     (-> (DescriptorProtos$OneofDescriptorProto/newBuilder)
                         (.setName "o")
                         (.setOptions (DescriptorProtos$OneofOptions/parseFrom
                                       (apply wire oneof-options)))
                         .build)))
    (.build builder)))

(defn- domain-of
  "Generate rv/v1/m.proto holding `message` alone: the schema of M, or the
   refusal's ex-data, cut to what names it."
  [^DescriptorProtos$DescriptorProto message]
  (let [file (-> (DescriptorProtos$FileDescriptorProto/newBuilder)
                 (.setName "rv/v1/m.proto") (.setPackage "rv.v1") (.setSyntax "proto3")
                 (.addMessageType message)
                 .build)
        set (-> (DescriptorProtos$FileDescriptorSet/newBuilder) (.addFile file) .build)]
    (try (get-in (proto/descriptor->domain set {:namespace 'rv.generated
                                                :domain-id :rv/v1
                                                :domain-version "1.0.0"
                                                :tooling? false})
                 [:types :rv.v1/m :schema])
         (catch clojure.lang.ExceptionInfo error
           (select-keys (ex-data error) [:error :message :field :oneof :rule])))))

(defn- declared-of [type records]
  (validate/declared (field-of "v" type records)))

;; --- field rules -------------------------------------------------------------

(deftest a-field-rule-in-two-records-keeps-both-rules
  (let [;; [(buf.validate.field).string.min_len = 1,
        ;;  (buf.validate.field).string.max_len = 31] under protoc 3.21.12
        records [(ld 1159 (ld string-rules (vi 2 1)))
                 (ld 1159 (ld string-rules (vi 3 31)))]
        ;; the same under protoc 23.4 and newer
        merged [(ld 1159 (ld string-rules (vi 2 1) (vi 3 31)))]]
    (testing "the reader sees every rule of every record"
      (is (= [["string.min_len" 1] ["string.max_len" 31]]
             (:rules (declared-of "STRING" records)))))
    (testing "the generated schema carries both bounds, as with one record"
      (is (= [:map {:closed true} [:table [:string {:min 1 :max 31}]]]
             (domain-of (message-of [(field-of "table" "STRING" records)]))
             (domain-of (message-of [(field-of "table" "STRING" merged)])))))))

(deftest a-required-rule-in-its-own-record-is-read
  (testing "[(buf.validate.field).int32.gte = 1, (buf.validate.field).required = true]"
    (is (= {:families ["int32"] :required? true :rules [["int32.gte" 1]]}
           (declared-of "INT32" [(ld 1159 (ld int32-rules (vi 5 1)))
                                 (ld 1159 (vi 25 1))])))))

(deftest an-empty-first-record-does-not-hide-the-rules-after-it
  (testing "[(buf.validate.field) = {}, (buf.validate.field).int32.gte = 1]"
    (is (= {:families ["int32"] :required? false :rules [["int32.gte" 1]]}
           (declared-of "INT32" [(ld 1159) (ld 1159 (ld int32-rules (vi 5 1)))]))))
  (testing "[(buf.validate.field).string = {}, (buf.validate.field).string.max_len = 31]"
    (is (= [:map {:closed true} [:s [:string {:max 31}]]]
           (domain-of (message-of [(field-of "s" "STRING"
                                             [(ld 1159 (ld string-rules))
                                              (ld 1159 (ld string-rules (vi 3 31)))])]))))))

(deftest a-rule-in-a-later-record-is-still-checked-and-refused
  (testing "a string field whose second record carries int32 rules is a mismatch"
    (is (= {:error :hive-domain.proto/rule-type-mismatch :message :rv.v1/m :field :v
            :rule "int32.gte"}
           (domain-of (message-of [(field-of "v" "STRING"
                                             [(ld 1159 (ld string-rules (vi 2 1)))
                                              (ld 1159 (ld int32-rules (vi 5 1)))])])))))
  (testing "an unmapped rule in the second record is refused by its name"
    (is (= {:error :hive-domain.proto/unsupported-rule :message :rv.v1/m :field :v
            :rule "string.pattern"}
           (domain-of (message-of [(field-of "v" "STRING"
                                             [(ld 1159 (ld string-rules (vi 2 1)))
                                              (ld 1159 (ld string-rules (ld 6 (text "^a$"))))])]))))))

(deftest a-scalar-rule-given-twice-keeps-the-last-as-protobuf-merges
  (testing "protoc refuses this in source, but on the wire the last value wins"
    (is (= [["int32.gte" 4]]
           (:rules (declared-of "INT32" [(ld 1159 (ld int32-rules (vi 5 1)))
                                         (ld 1159 (ld int32-rules (vi 5 4)))]))))))

(deftest a-repeated-rule-in-two-records-keeps-every-value
  (testing "[(buf.validate.field).int32.in = 1, (buf.validate.field).int32.in = 2]"
    (is (= [["int32.in" [1 2]]]
           (:rules (declared-of "INT32" [(ld 1159 (ld int32-rules (vi 6 1)))
                                         (ld 1159 (ld int32-rules (vi 6 2)))]))))))

(deftest a-nested-rule-message-in-two-records-is-merged
  (let [items-a (ld string-rules (vi 2 1))
        items-b (ld string-rules (vi 3 2))
        ;; [(buf.validate.field).repeated.items.string.min_len = 1,
        ;;  (buf.validate.field).repeated.items.string.max_len = 2] under protoc 3.21.12
        records [(ld 1159 (ld repeated-rules (ld 4 items-a)))
                 (ld 1159 (ld repeated-rules (ld 4 items-b)))]
        rules (:rules (declared-of "STRING" records))]
    (testing "repeated.items is one rule whose value is one message holding both rules"
      (is (= ["repeated.items"] (mapv first rules)))
      (is (= 1 (count (second (first rules)))))
      (is (= (seq (wire items-a items-b))
             (seq (.toByteArray ^ByteString (first (second (first rules))))))))
    (testing "and it lowers with both inner rules: neither record is dropped"
      (is (= [:map {:closed true} [:r {:optional true} [:vector [:string {:min 1 :max 2}]]]]
             (domain-of (message-of [(field-of "r" "STRING" records :repeated? true)])))))
    (testing "an unmapped inner rule in the second record is still refused, named in full"
      (is (= {:error :hive-domain.proto/unsupported-rule :message :rv.v1/m :field :r
              :rule "repeated.items.string.pattern"}
             (domain-of (message-of
                         [(field-of "r" "STRING"
                                    [(ld 1159 (ld repeated-rules (ld 4 items-a)))
                                     (ld 1159 (ld repeated-rules
                                                  (ld 4 (ld string-rules (ld 6 (text "^a$"))))))]
                                    :repeated? true)])))))))

;; --- message and oneof rules -------------------------------------------------

(deftest a-message-rule-after-an-empty-record-is-still-refused
  (testing "[(buf.validate.message) = {}, (buf.validate.message).cel = {...}]: the
            refusal reaches the generator's ex-data, naming the rule"
    (is (= {:error :hive-domain.proto/unsupported-rule :message :rv.v1/m :rule "message.cel"}
           (domain-of (message-of [(field-of "v" "INT32" [])]
                                  :options [(ld 1159)
                                            (ld 1159 (ld 3 (ld 1 (text "a"))
                                                         (ld 3 (text "true"))))])))))
  (testing "message.cel and message.oneof in two records are both read"
    (is (= ["message.cel" "message.oneof"]
           (#'validate/option-rule-names
            (DescriptorProtos$MessageOptions/parseFrom
             (wire (ld 1159 (ld 3 (ld 1 (text "a")) (ld 3 (text "true"))))
                   (ld 1159 (ld 4 (ld 1 (text "x")) (ld 1 (text "y"))))))
            "message" {3 "cel" 4 "oneof" 5 "cel_expression"})))))

(deftest a-oneof-rule-after-an-empty-record-is-still-refused
  (testing "[(buf.validate.oneof) = {}, (buf.validate.oneof).required = true]"
    (is (= {:error :hive-domain.proto/unsupported-rule :message :rv.v1/m :oneof :o
            :rule "oneof.required"}
           (domain-of (message-of [(field-of "v" "INT32" [] :oneof 0)]
                                  :oneof-options [(ld 1159) (ld 1159 (vi 1 1))]))))))

;; --- the hive-domain message option ------------------------------------------

(deftest a-refinement-contract-in-two-records-is-merged
  (testing "refinement_contract is a message option too: protoc 3.21.12 writes
            `.result = ...` and `.pre = ...` as two records of 50206"
    (let [method (-> (DescriptorProtos$MethodDescriptorProto/newBuilder)
                     (.setName "Op")
                     (.setOptions (DescriptorProtos$MethodOptions/parseFrom
                                   (wire (ld 50206 (ld 5 (text "x")))
                                         (ld 50206 (ld 2 (text "true"))))))
                     .build)]
      (is (= (seq (wire (ld 5 (text "x")) (ld 2 (text "true"))))
             (seq (.toByteArray ^ByteString
                   (:refinement-contract (options/method-options method)))))))))
