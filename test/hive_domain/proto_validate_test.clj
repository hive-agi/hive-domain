(ns hive-domain.proto-validate-test
  "PROTOVALIDATE-READER: a `buf.validate` field rule reaches the neutral type, and
   a rule the algebra cannot hold fails generation by name.

   The equivalence leg is the point of the slice: for every mapped rule the Malli
   form generated from the protovalidate field must equal the form generated from
   the twin field that says the same thing with `domain_schema`."
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [clojure.string :as str]
            [hive-domain.proto :as proto]
            [malli.core :as m])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def fixture-root "test/fixtures/proto")
(def validated-file "hive/domain/test/v1/validated.proto")

(def mapped
  "Every rule this slice maps: [field key the rule's rule name], one per row."
  [["int32-gte" "int32.gte"] ["int32-lte" "int32.lte"] ["int32-gt" "int32.gt"]
   ["int32-lt" "int32.lt"] ["int32-const" "int32.const"]
   ["int64-gte" "int64.gte"] ["int64-lte" "int64.lte"] ["int64-gt" "int64.gt"]
   ["int64-lt" "int64.lt"] ["int64-const" "int64.const"]
   ["string-min-len" "string.min_len"] ["string-max-len" "string.max_len"]])

(defn- temp-project []
  (.toFile (Files/createTempDirectory "hive-domain-proto-validate"
                                      (make-array FileAttribute 0))))

(defn- config [file]
  {:project-dir (.getAbsolutePath (temp-project))
   :proto-paths [(.getCanonicalPath (io/file fixture-root))
                 (.getCanonicalPath (io/file "proto"))]
   :files [file]
   :namespace 'hive-domain.generated.validated
   :tooling? false
   :domain-id :hive.domain.test/v1
   :domain-version "1.0.0"})

(defn- generated [file]
  (:domain (proto/transpile! (config file))))

(defn- schema-of
  "The generated Malli form of the message whose type key is `type-key`."
  [file type-key]
  (get-in (generated file)
          [:types (keyword "hive.domain.test.v1" (str/lower-case (name type-key)))
           :schema]))

(defn- entry [schema field]
  (some #(when (= field (first %)) %) (drop 2 schema)))

(defn- field [schema key]
  (last (entry schema key)))

(defn- one-field-schema
  "`[:map <entry>]`, i.e. the schema of one field alone, for validating values."
  [schema key]
  (into [:map] [(entry schema key)]))

(defn- generation-error [file]
  (try (generated file) nil
       (catch clojure.lang.ExceptionInfo error (ex-data error))))

(deftest each-mapped-rule-gives-the-expected-neutral-type
  (let [schema (schema-of validated-file "Validated")]
    (testing "an inclusive integer bound is a :min / :max on the field"
      (is (= [:int {:min 3}] (field schema :int32-gte)))
      (is (= [:int {:max 9}] (field schema :int32-lte)))
      (is (= [:int {:min 3}] (field schema :int64-gte)))
      (is (= [:int {:max 9}] (field schema :int64-lte))))
    (testing "an exclusive integer bound is the next inclusive one"
      (is (= [:int {:min 4}] (field schema :int32-gt)))
      (is (= [:int {:max 8}] (field schema :int32-lt)))
      (is (= [:int {:min 4}] (field schema :int64-gt)))
      (is (= [:int {:max 8}] (field schema :int64-lt))))
    (testing "const is a single point"
      (is (= [:int {:min 7 :max 7}] (field schema :int32-const)))
      (is (= [:int {:min 7 :max 7}] (field schema :int64-const))))
    (testing "a string length bound is :min / :max"
      (is (= [:string {:min 2}] (field schema :string-min-len)))
      (is (= [:string {:max 8}] (field schema :string-max-len))))
    (testing "no protovalidate rule produces a pattern"
      (is (nil? (entry schema :string-pattern))))
    (testing "a plain field keeps the bare scalar"
      (is (= :string (field schema :plain))))
    (testing "the rules survive as a neutral type an adapter can read"
      (is (= :int (first (field schema :int32-gte))))
      (is (= :string (first (field schema :string-min-len)))))))

(deftest a-required-rule-makes-an-optional-field-required
  (let [schema (schema-of validated-file "Validated")]
    (testing "an optional proto field with required carries no {:optional true}"
      (is (= [:required-one :string] (entry schema :required-one))))
    (testing "a plain proto3 scalar stays required, as it always was"
      (is (= [:plain :string] (entry schema :plain))))))

(deftest a-protovalidate-rule-generates-the-same-malli-as-its-domain-schema-twin
  (let [validated (schema-of validated-file "Validated")
        twin (schema-of validated-file "Twin")]
    (doseq [[key rule] mapped]
      (testing (str key ": " rule " equals its twin")
        (is (= (entry twin (keyword key)) (entry validated (keyword key)))
            (str "the " rule " form differs from the domain_schema twin"))))
    (testing "and so does presence"
      (is (= (entry twin :required-one) (entry validated :required-one))))))

(deftest an-unmapped-rule-fails-generation-naming-the-rule
  (doseq [[file rule] [["refused/protovalidate_string_in.proto" "string.in"]
                       ["refused/protovalidate_repeated_unique.proto"
                        "repeated.unique"]
                       ["refused/protovalidate_float_gte.proto" "float.gte"]
                       ["refused/protovalidate_cel.proto" "cel"]]]
    (testing rule
      (let [data (generation-error file)]
        (is (= :hive-domain.proto/unsupported-rule (:error data)))
        (is (= rule (:rule data)))
        (is (keyword? (:message data)) "the message is named")
        (is (keyword? (:field data)) "the field is named")))))

(deftest a-field-rule-refusal-says-where-in-the-proto-it-is-written
  (testing "the Proto field name and number, which the kebab-case :field cannot give back"
    (doseq [file ["refused/protovalidate_string_in.proto"
                  "refused/protovalidate_conflict.proto"
                  "refused/pv_r1_mismatch_string_int32.proto"]]
      (let [{:keys [location]} (generation-error file)]
        (is (string? (:proto-field location)) file)
        (is (pos-int? (:number location)) file))))
  (testing "string_in.proto writes the rule on `string value = 1`"
    (is (= {:proto-field "value" :number 1}
           (:location (generation-error "refused/protovalidate_string_in.proto"))))))

(defn- refusal
  "The ex-data of the refusal of fixture `file`, cut to what names it."
  [file]
  (select-keys (generation-error file) [:error :message :field :rule]))

(def ^:private unsupported :hive-domain.proto/unsupported-rule)

(deftest an-inverted-range-is-refused-by-its-upstream-rule-id
  (testing "gt above lt is protovalidate's exclusive range, outside [lt, gt]"
    (is (= {:error unsupported
            :message :hive.domain.test.v1/refused-exclusive-range
            :field :value
            :rule "int32.gt_lt_exclusive"}
           (refusal "refused/protovalidate_exclusive_range.proto"))))
  (testing "and so is gte above lte"
    (is (= {:error unsupported
            :message :hive.domain.test.v1/refused-exclusive-range-inclusive
            :field :value
            :rule "int64.gte_lte_exclusive"}
           (refusal "refused/protovalidate_exclusive_range_inclusive.proto")))))

(deftest rules-on-one-field-narrow-each-other
  (let [schema (schema-of validated-file "Validated")
        valid? (fn [key value] (m/validate (one-field-schema schema key) {key value}))]
    (testing "const beside gte is still the one point"
      (is (= [:int {:min 7 :max 7}] (field schema :const-and-gte)))
      (is (not (valid? :const-and-gte 6)))
      (is (valid? :const-and-gte 7))
      (is (not (valid? :const-and-gte 8))))))

(deftest required-is-read-by-its-value
  (let [schema (schema-of validated-file "Validated")]
    (testing "required = false leaves an optional field optional"
      (is (= [:not-required {:optional true} :string] (entry schema :not-required))))
    (testing "required = true holds beside domain_properties"
      (is (= [:described-required {:doc "kept"} :string]
             (entry schema :described-required))))))

(deftest required-on-a-field-without-presence-is-refused
  (doseq [[file message] [["refused/protovalidate_required_scalar.proto"
                           :hive.domain.test.v1/refused-required-scalar]
                          ["refused/protovalidate_required_repeated.proto"
                           :hive.domain.test.v1/refused-required-repeated]
                          ["refused/protovalidate_required_map.proto"
                           :hive.domain.test.v1/refused-required-map]]]
    (testing file
      (is (= {:error unsupported :message message :field :value :rule "required"}
             (refusal file))))))

(deftest a-fixed-width-rule-is-refused-by-name
  (doseq [[file message rule]
          [["refused/protovalidate_fixed32_gt.proto"
            :hive.domain.test.v1/refused-fixed32-gt "fixed32.gt"]
           ["refused/protovalidate_fixed64_gt.proto"
            :hive.domain.test.v1/refused-fixed64-gt "fixed64.gt"]
           ["refused/protovalidate_sfixed32_gt.proto"
            :hive.domain.test.v1/refused-sfixed32-gt "sfixed32.gt"]
           ["refused/protovalidate_sfixed64_gt.proto"
            :hive.domain.test.v1/refused-sfixed64-gt "sfixed64.gt"]]]
    (testing rule
      (is (= {:error unsupported :message message :field :value :rule rule}
             (refusal file))))))

(deftest a-bound-past-the-edge-of-a-long-is-refused-by-name
  (is (= {:error unsupported
          :message :hive.domain.test.v1/refused-int64-gt-max
          :field :value
          :rule "int64.gt"}
         (refusal "refused/protovalidate_int64_gt_max.proto")))
  (is (= {:error unsupported
          :message :hive.domain.test.v1/refused-int64-lt-min
          :field :value
          :rule "int64.lt"}
         (refusal "refused/protovalidate_int64_lt_min.proto"))))

(deftest a-field-with-both-channels-fails-generation-naming-the-field
  (let [data (generation-error "refused/protovalidate_conflict.proto")]
    (is (= :hive-domain.proto/conflicting-constraint (:error data)))
    (is (= :hive.domain.test.v1/refused-conflict (:message data)))
    (is (= :value (:field data)))))

(deftest a-message-or-oneof-rule-fails-generation-naming-it
  (testing "a (buf.validate.message) option is refused with the message and the rule"
    (doseq [[file message rule]
            [["refused/pv_r1_message_cel.proto"
              :hive.domain.test.v1/pv-r1-message-cel "message.cel"]
             ["refused/pv_r1_message_cel_expression.proto"
              :hive.domain.test.v1/pv-r1-message-cel-expression
              "message.cel_expression"]
             ["refused/pv_r1_message_oneof.proto"
              :hive.domain.test.v1/pv-r1-message-oneof "message.oneof"]]]
      (testing rule
        (is (= {:error :hive-domain.proto/unsupported-rule
                :message message
                :rule rule}
               (select-keys (generation-error file) [:error :message :field :oneof :rule]))))))
  (testing "a (buf.validate.oneof) option is refused with the message, the oneof and the rule"
    (is (= {:error :hive-domain.proto/unsupported-rule
            :message :hive.domain.test.v1/pv-r1-oneof-required
            :oneof :choice
            :rule "oneof.required"}
           (select-keys (generation-error "refused/pv_r1_oneof_required.proto")
                        [:error :message :field :oneof :rule])))))

(deftest a-rule-of-another-type-than-the-field-fails-generation-naming-it
  (doseq [[file message rule field-type]
          [["refused/pv_r1_mismatch_string_int32.proto"
            :hive.domain.test.v1/pv-r1-mismatch-string-int32 "int32.gte" "string"]
           ["refused/pv_r1_mismatch_int32_string.proto"
            :hive.domain.test.v1/pv-r1-mismatch-int32-string "string.min_len" "int32"]
           ["refused/pv_r1_mismatch_uint32_int32.proto"
            :hive.domain.test.v1/pv-r1-mismatch-uint32-int32 "int32.gte" "uint32"]
           ["refused/pv_r1_mismatch_fixed64_int64.proto"
            :hive.domain.test.v1/pv-r1-mismatch-fixed64-int64 "int64.gte" "fixed64"]
           ["refused/pv_r1_mismatch_repeated_int32.proto"
            :hive.domain.test.v1/pv-r1-mismatch-repeated-int32 "int32.gte"
            "repeated int32"]
           ["refused/pv_r1_mismatch_map_string.proto"
            :hive.domain.test.v1/pv-r1-mismatch-map-string "string.min_len" "map"]]]
    (testing (str rule " on " field-type)
      (is (= {:error :hive-domain.proto/rule-type-mismatch
              :message message
              :field :v
              :rule rule
              :field-type field-type}
             (select-keys (generation-error file)
                          [:error :message :field :rule :field-type]))))))

(deftest an-override-on-a-field-with-a-rule-fails-generation-naming-the-field
  (let [file "refused/pv_r1_override_rule.proto"
        with-overrides (fn [fields]
                         (try (proto/transpile!
                               (assoc (config file)
                                      :overrides
                                      {:fields {:hive.domain.test.v1/pv-r1-override-rule
                                                fields}}))
                              nil
                              (catch clojure.lang.ExceptionInfo error (ex-data error))))]
    (testing "alone, the rule is lowered"
      (is (= [:int {:min 10}]
             (field (get-in (generated file)
                            [:types :hive.domain.test.v1/pv-r1-override-rule :schema])
                    :value))))
    (doseq [[label declaration] [["a Malli form" [:int {:min 20}]]
                                 ["a wider bound" [:int {:max 5}]]
                                 ["another kind" :string]
                                 ["a schema with properties"
                                  {:schema :uuid :properties {:doc "x"}}]]]
      (testing (str "an override giving " label " is refused")
        (is (= {:error :hive-domain.proto/conflicting-constraint
                :message :hive.domain.test.v1/pv-r1-override-rule
                :field :value}
               (select-keys (with-overrides {:value declaration})
                            [:error :message :field])))))
    (testing "an override on another field of the message is no conflict"
      (is (nil? (with-overrides {:other [:int {:min 20}]}))))
    (testing "properties alone say nothing about the value, so they compose"
      (is (nil? (with-overrides {:value {:properties {:doc "x"}}}))))))

(deftest a-string-pattern-fails-generation-naming-the-rule-and-why
  (testing "an RE2 pattern is not run as a java.util.regex one"
    (is (m/validate [:re "^[a-z]+$"] "abc\n")
        "the divergence the refusal exists for: Java's $ matches before a final newline")
    (let [error (try (generated "refused/pv_r1_string_pattern.proto") nil
                     (catch clojure.lang.ExceptionInfo error error))]
      (is (= {:error :hive-domain.proto/unsupported-rule
              :message :hive.domain.test.v1/pv-r1-string-pattern
              :field :value
              :rule "string.pattern"}
             (select-keys (ex-data error) [:error :message :field :rule])))
      (is (str/includes? (str (ex-message error)) "RE2")
          "the error says why"))))

(defn- vendored-rule-tables
  "From protoc's own descriptor of the vendored validate.proto: `FieldRules`
   type-oneof field number -> {rule field number -> rule name} of the rule
   message that field holds."
  []
  (let [set (#'proto/protoc-descriptor!
             {:proto-paths [(.getCanonicalPath (io/file "proto"))]
              :files ["buf/validate/validate.proto"]})
        file (some #(when (= "buf/validate/validate.proto" (.getName %)) %)
                   (.getFileList set))
        messages (into {} (map (juxt #(str ".buf.validate." (.getName %)) identity))
                       (.getMessageTypeList file))
        field-rules (get messages ".buf.validate.FieldRules")
        type-oneof (some (fn [[index oneof]] (when (= "type" (.getName oneof)) index))
                         (map-indexed vector (.getOneofDeclList field-rules)))]
    (into {}
          (keep (fn [field]
                  (when (and (.hasOneofIndex field)
                             (= type-oneof (.getOneofIndex field)))
                    [(.getNumber field)
                     {:family (.getName field)
                      :rules (into {} (map (juxt #(.getNumber %) #(.getName %)))
                                   (.getFieldList (get messages (.getTypeName field))))}])))
          (.getFieldList field-rules))))

(deftest every-rule-is-named-as-the-vendored-file-names-it
  (testing "the reader's rule table is the vendored validate.proto's, number for number"
    (let [ours (update-vals @#'hive-domain.proto.validate/rules-of
                            #(update-vals % first))
          vendored (vendored-rule-tables)]
      (is (= (set (keys vendored)) (set (keys ours))) "one table per rule message")
      (doseq [[number {:keys [rules]}] vendored]
        (is (= rules (get ours number)) (str "rule message #" number)))))
  (testing "the family names are the FieldRules `type` oneof's, number for number"
    (is (= (update-vals (vendored-rule-tables) :family)
           @#'hive-domain.proto.validate/type-names)))
  (testing "a refused rule carries its own name, never a number"
    (doseq [[file message rule]
            [["string_email" :pv-r1-named-email "string.email"]
             ["string_uuid" :pv-r1-named-uuid "string.uuid"]
             ["string_hostname" :pv-r1-named-hostname "string.hostname"]
             ["string_well_known_regex" :pv-r1-named-well-known-regex
              "string.well_known_regex"]
             ["map_keys" :pv-r1-named-map-keys "map.keys.string.pattern"]
             ["map_values" :pv-r1-named-map-values "map.values.int32.in"]
             ["bytes_pattern" :pv-r1-named-bytes-pattern "bytes.pattern"]
             ["duration_gt" :pv-r1-named-duration-gt "duration.gt"]
             ["int64_example" :pv-r1-named-int64-example "int64.example"]
             ["any_in" :pv-r1-named-any-in "any.in"]]]
      (testing rule
        (is (= {:error :hive-domain.proto/unsupported-rule
                :message (keyword "hive.domain.test.v1" (name message))
                :field :v
                :rule rule}
               (select-keys (generation-error (str "refused/pv_r1_named_" file ".proto"))
                            [:error :message :field :rule])))))))

;; --- where the two fix rounds meet -------------------------------------------

(defn- refused-as
  "The refusal of `refused/<file>.proto`, with the field type of a mismatch."
  [file]
  (select-keys (generation-error (str "refused/" file ".proto"))
               [:error :message :field :rule :field-type]))

(defn- with-overrides
  "ex-data of generating `file` with `fields` as its `:overrides`, or the
   generated schema of `type-key` when it generates."
  [file type-key fields]
  (try (get-in (:domain (proto/transpile!
                         (assoc (config file) :overrides {:fields {type-key fields}})))
               [:types type-key :schema])
       (catch clojure.lang.ExceptionInfo error
         (select-keys (ex-data error) [:error :message :field :rule]))))

(deftest a-type-check-and-a-fixed-width-reader-do-not-swallow-each-other
  (testing "a fixed32 rule on a fixed32 field passes the type check and is refused by its name"
    (is (= {:error :hive-domain.proto/unsupported-rule
            :message :hive.domain.test.v1/pv-r1-fixed32-gt
            :field :v
            :rule "fixed32.gt"}
           (refused-as "pv_r1_fixed32_gt"))))
  (testing "an int32 rule on a fixed64 field is a type mismatch, before any reader"
    (is (= {:error :hive-domain.proto/rule-type-mismatch
            :message :hive.domain.test.v1/pv-r1-mismatch-fixed64-int32
            :field :v
            :rule "int32.gt"
            :field-type "fixed64"}
           (refused-as "pv_r1_mismatch_fixed64_int32")))))

(deftest required-is-never-a-type-mismatch
  (testing "on every field shape with presence, required makes the field required"
    (is (= [:map {:closed true}
            [:s :string]
            [:f [:int {:min 0}]]
            [:b :boolean]
            [:n :hive.domain.test.v1/pv-r1-required-every-shape]
            [:d [:or :int :double]]]
           (get-in (generated "refused/pv_r1_required_every_shape.proto")
                   [:types :hive.domain.test.v1/pv-r1-required-every-shape :schema]))))
  (testing "without presence it is refused as `required`, never as a mismatch"
    (doseq [[file message] [["pv_r1_required_scalar" :pv-r1-required-scalar]
                            ["pv_r1_required_repeated" :pv-r1-required-repeated]
                            ["pv_r1_required_map" :pv-r1-required-map]]]
      (is (= {:error :hive-domain.proto/unsupported-rule
              :message (keyword "hive.domain.test.v1" (name message))
              :field :v
              :rule "required"}
             (refused-as file))
          file))))

(deftest required-under-an-override
  (let [file "refused/pv_r1_override_required.proto"
        type-key :hive.domain.test.v1/pv-r1-override-required]
    (testing "properties alone compose: the entry is required and keeps them"
      (is (= [:map {:closed true} [:v {:doc "x"} :int]]
             (with-overrides file type-key {:v {:properties {:doc "x"}}}))))
    (testing "a schema override conflicts with any rule, required included:
              `required` is a buf.validate rule like the others, one source"
      (doseq [declaration [[:int {:min 20}] {:schema :int :properties {:doc "x"}}]]
        (is (= {:error :hive-domain.proto/conflicting-constraint
                :message type-key
                :field :v}
               (with-overrides file type-key {:v declaration}))
            (pr-str declaration))))))

(deftest const-and-a-bound-on-a-matching-type-intersect
  (let [schema (get-in (generated "refused/pv_r1_const_bound.proto")
                       [:types :hive.domain.test.v1/pv-r1-const-bound :schema])
        valid? (fn [key value] (m/validate (one-field-schema schema key) {key value}))]
    (testing "const 7 with gte 3 is the one point 7"
      (is (= [:int {:min 7 :max 7}] (field schema :v)))
      (is (valid? :v 7))
      (is (not (valid? :v 6)))
      (is (not (valid? :v 8))))
    (testing "const 1 with gt 3 is empty, as protovalidate says (both must hold)"
      (is (= [:int {:min 4 :max 1}] (field schema :w)))
      (is (not-any? #(valid? :w %) [0 1 3 4 5])))))

(deftest the-table-names-fields-and-a-refusal-may-name-a-cel-rule-id
  (testing "rules-of holds field names only; an inverted range is named by the
            upstream CEL rule id, which is no field of Int32Rules, so the table
            check does not see it and does not need to"
    (let [int32-names (set (map first (vals (get @#'hive-domain.proto.validate/rules-of 3))))]
      (is (not (contains? int32-names "gt_lt_exclusive")))
      (is (= "int32.gt_lt_exclusive"
             (:rule (refused-as "protovalidate_exclusive_range")))))))

(deftest a-mismatched-rule-under-an-override-is-the-override-conflict
  (testing "the checks run in a fixed order: domain_schema, override, then type"
    (is (= {:error :hive-domain.proto/conflicting-constraint
            :message :hive.domain.test.v1/pv-r1-mismatch-string-int32
            :field :v}
           (with-overrides "refused/pv_r1_mismatch_string_int32.proto"
             :hive.domain.test.v1/pv-r1-mismatch-string-int32
             {:v :string})))
    (is (= "rule-type-mismatch"
           (name (:error (refused-as "pv_r1_mismatch_string_int32"))))
        "and without the override the same field is the mismatch")))

(deftest an-empty-rule-message-of-the-wrong-type-is-a-mismatch
  (testing "the FieldRules type oneof member decides, even with no rule inside"
    (doseq [[file message family field-type]
            [["pv_r2_empty_int32_on_string" :pv-r2-empty-int32-on-string "int32" "string"]
             ["pv_r2_empty_fixed64_on_int64" :pv-r2-empty-fixed64-on-int64 "fixed64" "int64"]
             ["pv_r2_empty_int32_on_repeated" :pv-r2-empty-int32-on-repeated "int32"
              "repeated int32"]
             ["pv_r2_empty_repeated_on_map" :pv-r2-empty-repeated-on-map "repeated" "map"]]]
      (is (= {:error :hive-domain.proto/rule-type-mismatch
              :message (keyword "hive.domain.test.v1" (name message))
              :field :v
              :rule family
              :field-type field-type}
             (refused-as file))
          file)))
  (testing "the message names the rule and the field's type in plain words"
    (is (= "buf.validate rule int32 does not apply to a field of type string"
           (try (generated "refused/pv_r2_empty_int32_on_string.proto") nil
                (catch clojure.lang.ExceptionInfo error (ex-message error)))))
    (is (= "buf.validate rule int32.gt does not apply to a field of type fixed64"
           (try (generated "refused/pv_r1_mismatch_fixed64_int32.proto") nil
                (catch clojure.lang.ExceptionInfo error (ex-message error))))))
  (testing "an empty rule message of the field's own family changes nothing"
    (is (= [:map {:closed true} [:v :int]]
           (get-in (generated "refused/pv_r2_empty_right_family.proto")
                   [:types :hive.domain.test.v1/pv-r2-empty-right-family :schema])))))

;; --- round 2 ------------------------------------------------------------------

(deftest required-against-properties-that-state-presence
  (testing "domain_properties carrying :optional beside required = true is a conflict"
    (is (= {:error :hive-domain.proto/conflicting-constraint
            :message :hive.domain.test.v1/pv-r2-required-optional-props
            :field :v}
           (select-keys (generation-error "refused/pv_r2_required_optional_props.proto")
                        [:error :message :field :rule]))))
  (let [file "refused/pv_r2_required_override.proto"
        type-key :hive.domain.test.v1/pv-r2-required-override
        with (fn [fields] (with-overrides file type-key fields))]
    (testing "a properties override carrying :optional, whatever its value, conflicts with required"
      (doseq [value [true false nil]]
        (is (= {:error :hive-domain.proto/conflicting-constraint :message type-key :field :v}
               (with {:v {:properties {:optional value :doc "o"}}}))
            (pr-str value))))
    (testing "properties without :optional still compose with required"
      (is (= [:v {:doc "o"} :string]
             (entry (with {:v {:properties {:doc "o"}}}) :v))))
    (testing "required = false, or no required, renders the properties as before
              round 2: an optional field's :optional true wins, as it always has"
      (let [schema (with {:w {:properties {:optional false :doc "w"}}
                          :x {:properties {:optional false :doc "x"}}})]
        (is (= [:w {:optional true :doc "w"} :string] (entry schema :w)))
        (is (= [:x {:optional true :doc "x"} :string] (entry schema :x)))))))

(deftest required-on-a-real-oneof-arm-under-a-held-policy-is-refused
  (let [file "refused/pv_r2_required_oneof_arm.proto"
        type-key :hive.domain.test.v1/pv-r2-required-oneof-arm
        under (fn [policy]
                (try (get-in (:domain (proto/transpile!
                                       (assoc (config file) :oneof-policy policy)))
                             [:types type-key :schema])
                     (catch clojure.lang.ExceptionInfo error (ex-data error))))]
    (testing "with no policy the arm is a required key, and the synthetic oneof of
              a proto3 optional is no arm: required makes it required"
      (is (= [:map {:closed true} [:v :string] [:w {:optional true} :int] [:s :string]]
             (under nil))))
    (testing "under a held policy, required on the arm is refused by name"
      (doseq [policy [:exactly-one :at-most-one]]
        (is (= {:error :hive-domain.proto/unsupported-rule
                :message type-key
                :field :v
                :oneof :o
                :rule "required"}
               (select-keys (under policy) [:error :message :field :oneof :rule]))
            (name policy))))))

(deftest required-on-a-proto2-field-with-presence
  (testing "a proto2 optional or required field has presence: required = true is admitted
            and the entry is required; a rule-less proto2 optional renders as before"
    (is (= [:map {:closed true} [:o :string] [:r :string] [:plain :string]]
           (get-in (generated "refused/pv_r2_proto2_required.proto")
                   [:types :hive.domain.test.v1/pv-r2-proto2-required :schema]))))
  (testing "a proto2 repeated field has no presence: refused as in proto3"
    (is (= {:error :hive-domain.proto/unsupported-rule
            :message :hive.domain.test.v1/pv-r2-proto2-repeated
            :field :v
            :rule "required"}
           (select-keys (generation-error "refused/pv_r2_proto2_repeated.proto")
                        [:error :message :field :oneof :rule])))))

(defn- field-with-rules
  "An int32 FieldDescriptorProto named `v` whose FieldOptions carry FieldRules
   (extension 1159) built by hand from `fields`: {number {number varint}}."
  [fields]
  (let [unknown (fn unknown [m]
                  (let [b (com.google.protobuf.UnknownFieldSet/newBuilder)]
                    (doseq [[n v] m]
                      (.addField b (int n)
                                 (.build (if (map? v)
                                           (.addLengthDelimited (com.google.protobuf.UnknownFieldSet$Field/newBuilder)
                                                                (.toByteString (unknown v)))
                                           (.addVarint (com.google.protobuf.UnknownFieldSet$Field/newBuilder) (long v))))))
                    (.build b)))
        options (-> (com.google.protobuf.DescriptorProtos$FieldOptions/newBuilder)
                    (.setUnknownFields (unknown {1159 fields}))
                    .build)]
    (-> (com.google.protobuf.DescriptorProtos$FieldDescriptorProto/newBuilder)
        (.setName "v") (.setNumber 1)
        (.setType com.google.protobuf.DescriptorProtos$FieldDescriptorProto$Type/TYPE_INT32)
        (.setOptions options)
        .build)))

(deftest an-unknown-field-rules-number-is-refused-by-number
  (testing "a FieldRules field that is no type family, required, cel or ignore"
    (is (= {:error :hive-domain.proto/unsupported-rule
            :message :rv.v1/m
            :field :v
            :location {:proto-field "v" :number 1}
            :rule "#30"}
           (try (hive-domain.proto.validate/apply-rules
                 {:kind :int} (field-with-rules {30 {1 5}}) :rv.v1/m :v)
                nil
                (catch clojure.lang.ExceptionInfo error (ex-data error))))))
  (testing "the hand-built field reads like a real one where the numbers are known"
    (is (= [:int {:min 5}]
           (hive-domain.adapter.malli/lower
            (hive-domain.proto.validate/apply-rules
             {:kind :int} (field-with-rules {3 {5 5}}) :rv.v1/m :v))))))

;; --- bounds as tables (review 0698bdd6, section Q1) --------------------------

(defn- inline-schema
  "Generate one message `M` whose field `v` is `field-decl` (Proto text) in
   package rv.v1, from a temporary proto; answer the schema of `v` or the
   refusal's ex-data."
  [field-decl]
  (let [root (temp-project)
        dir (io/file root "rv" "v1")
        _ (.mkdirs dir)
        _ (spit (io/file dir "m.proto")
                (str "syntax = \"proto3\";\npackage rv.v1;\n"
                     "import \"buf/validate/validate.proto\";\n"
                     "message M { " field-decl " }\n"))]
    (try (field (get-in (:domain (proto/transpile!
                                  (assoc (config "rv/v1/m.proto")
                                         :proto-paths [(.getCanonicalPath root)
                                                       (.getCanonicalPath (io/file "proto"))])))
                        [:types :rv.v1/m :schema])
                :v)
         (catch clojure.lang.ExceptionInfo error
           (select-keys (ex-data error) [:error :message :field :rule])))))

(def bound-pairs
  "Lower bound 5 against each upper bound, written out from the review's
   table (not computed): the bounds, then the form or the refusal id suffix."
  [["gt" "lt" 3 :gt_lt_exclusive] ["gt" "lt" 4 :gt_lt_exclusive]
   ["gt" "lt" 5 {:min 6 :max 4}] ["gt" "lt" 6 {:min 6 :max 5}] ["gt" "lt" 9 {:min 6 :max 8}]
   ["gt" "lte" 3 :gt_lte_exclusive] ["gt" "lte" 4 :gt_lte_exclusive]
   ["gt" "lte" 5 {:min 6 :max 5}] ["gt" "lte" 6 {:min 6 :max 6}] ["gt" "lte" 9 {:min 6 :max 9}]
   ["gte" "lt" 3 :gte_lt_exclusive] ["gte" "lt" 4 :gte_lt_exclusive]
   ["gte" "lt" 5 {:min 5 :max 4}] ["gte" "lt" 6 {:min 5 :max 5}] ["gte" "lt" 9 {:min 5 :max 8}]
   ["gte" "lte" 3 :gte_lte_exclusive] ["gte" "lte" 4 :gte_lte_exclusive]
   ["gte" "lte" 5 {:min 5 :max 5}] ["gte" "lte" 6 {:min 5 :max 6}] ["gte" "lte" 9 {:min 5 :max 9}]])

(deftest every-bound-pair-lowers-or-refuses-as-the-table-says
  (doseq [family ["int32" "int64"]
          [lower upper high expected] bound-pairs
          :let [decl (str family " v = 1 [(buf.validate.field)." family " = {"
                          lower ": 5, " upper ": " high "}];")
                got (inline-schema decl)
                label (str family " " lower " 5 " upper " " high)]]
    (if (keyword? expected)
      (is (= {:error :hive-domain.proto/unsupported-rule :message :rv.v1/m :field :v
              :rule (str family "." (name expected))}
             got)
          label)
      (let [{:keys [min max]} expected
            valid? #(m/validate got %)]
        (is (= [:int expected] got) label)
        (if (<= min max)
          (do (is (not (valid? (dec min))) label) (is (valid? min) label)
              (is (valid? max) label) (is (not (valid? (inc max))) label))
          (is (not-any? valid? [max min 0]) (str label " is empty")))))))

(deftest a-bound-at-the-edge-of-a-long
  (testing "gte MAX and lte MIN are single points"
    (is (= [:int {:min Long/MAX_VALUE}]
           (inline-schema "int64 v = 1 [(buf.validate.field).int64.gte = 9223372036854775807];")))
    (is (m/validate [:int {:min Long/MAX_VALUE}] Long/MAX_VALUE))
    (is (= [:int {:max Long/MIN_VALUE}]
           (inline-schema "int64 v = 1 [(buf.validate.field).int64.lte = -9223372036854775808];"))))
  (testing "gt MAX and lt MIN leave no long, refused by name"
    (is (= {:error :hive-domain.proto/unsupported-rule :message :rv.v1/m :field :v
            :rule "int64.gt"}
           (inline-schema "int64 v = 1 [(buf.validate.field).int64.gt = 9223372036854775807];")))
    (is (= {:error :hive-domain.proto/unsupported-rule :message :rv.v1/m :field :v
            :rule "int64.lt"}
           (inline-schema "int64 v = 1 [(buf.validate.field).int64.lt = -9223372036854775808];")))))

(deftest every-fixed-width-rule-is-refused-by-name
  (doseq [family ["fixed32" "fixed64" "sfixed32" "sfixed64"]
          [rule value] [["const" "1"] ["in" "[1, 2]"] ["not_in" "[1]"] ["example" "[1]"]]]
    (is (= {:error :hive-domain.proto/unsupported-rule :message :rv.v1/m :field :v
            :rule (str family "." rule)}
           (inline-schema (str family " v = 1 [(buf.validate.field)." family " = {"
                               rule ": " value "}];")))
        (str family "." rule))))

(deftest zigzag-and-unsigned-rule-values-are-read-as-their-numbers
  (let [set (#'proto/protoc-descriptor!
             {:proto-paths [(.getCanonicalPath (io/file fixture-root))
                            (.getCanonicalPath (io/file "proto"))]
              :files ["refused/pv_r2_wire_values.proto"]})
        file (some #(when (= "refused/pv_r2_wire_values.proto" (.getName %)) %)
                   (.getFileList set))
        fields (into {} (map (juxt #(.getName %) identity))
                     (.getFieldList (first (.getMessageTypeList file))))
        rules-of-field #(:rules (hive-domain.proto.validate/declared (get fields %)))]
    (is (= [["sint32.gt" -7]] (rules-of-field "a")))
    (is (= [["sint64.const" -9]] (rules-of-field "b")))
    (is (= [["sint64.gte" Long/MIN_VALUE]] (rules-of-field "c")))
    (is (= [["uint64.gt" 18446744073709551615N]] (rules-of-field "d")))
    (testing "the families stay refused by name"
      (is (= {:error :hive-domain.proto/unsupported-rule
              :message :hive.domain.test.v1/pv-r2-wire-values
              :field :a
              :rule "sint32.gt"}
             (refused-as "pv_r2_wire_values"))))))

;; --- round 3 ------------------------------------------------------------------

(defn- declared-rules
  "The `:rules` `declared` reads off field `field-name` of the first message
   of `refused/<file>.proto`."
  [file field-name]
  (let [path (str "refused/" file ".proto")
        set (#'proto/protoc-descriptor!
             {:proto-paths [(.getCanonicalPath (io/file fixture-root))
                            (.getCanonicalPath (io/file "proto"))]
              :files [path]})
        proto-file (some #(when (= path (.getName %)) %) (.getFileList set))
        fields (into {} (map (juxt #(.getName %) identity))
                     (.getFieldList (first (.getMessageTypeList proto-file))))]
    (:rules (hive-domain.proto.validate/declared (get fields field-name)))))

(deftest sint32-rule-values-at-the-int32-edges
  (testing "declared reads the int32 edges and both sides of 2^30 exactly"
    (is (= [["sint32.lt" 2147483647]
            ["sint32.gt" -2147483648]
            ["sint32.in" [-1 1073741824 -1073741825 0]]]
           (declared-rules "pv_r3_sint32_values" "v"))))
  (testing "generation refuses them by name, as before the zigzag reader"
    (doseq [[file message error rule]
            [["pv_r3_sint32_gt_high" :pv-r3-sint32-gt-high :hive-domain.proto/unsupported-rule "sint32.gt"]
             ["pv_r3_sint32_gt_low" :pv-r3-sint32-gt-low :hive-domain.proto/unsupported-rule "sint32.gt"]
             ["pv_r3_sint32_in_min" :pv-r3-sint32-in-min :hive-domain.proto/unsupported-rule "sint32.in"]]]
      (is (= {:error error
              :message (keyword "hive.domain.test.v1" (name message))
              :field :h
              :rule rule}
             (refused-as file))
          file))
    (doseq [[file message rule field-type]
            [["pv_r3_sint32_on_int32" :pv-r3-sint32-on-int32 "sint32.gt" "int32"]
             ["pv_r3_sint32_on_wrapper" :pv-r3-sint32-on-wrapper "sint32.lt" "int32"]]]
      (is (= {:error :hive-domain.proto/rule-type-mismatch
              :message (keyword "hive.domain.test.v1" (name message))
              :field :h
              :rule rule
              :field-type field-type}
             (refused-as file))
          file))))

(deftest required-on-a-lone-arm-is-refused-only-where-it-makes-a-sum
  (let [file "refused/pv_r3_lone_arm.proto"
        type-key :hive.domain.test.v1/pv-r3-lone-arm
        under (fn [policy]
                (try (get-in (:domain (proto/transpile!
                                       (assoc (config file) :oneof-policy policy)))
                             [:types type-key :schema])
                     (catch clojure.lang.ExceptionInfo error
                       (select-keys (ex-data error) [:error :message :field :oneof :rule]))))]
    (testing "under :at-most-one a lone arm makes no sum: the arm is a required key"
      (is (= [:map {:closed true} [:v :string] [:z :int]] (under :at-most-one))))
    (testing "under :exactly-one it would be a sum: refused by name"
      (is (= {:error :hive-domain.proto/unsupported-rule
              :message type-key
              :field :v
              :oneof :o
              :rule "required"}
             (under :exactly-one))))))

(deftest the-rows-round-2-missed
  (testing "E2 under a per-group policy map"
    (let [file "refused/pv_r2_required_oneof_arm.proto"
          type-key :hive.domain.test.v1/pv-r2-required-oneof-arm
          under (fn [policy]
                  (try (get-in (:domain (proto/transpile!
                                         (assoc (config file) :oneof-policy policy)))
                               [:types type-key :schema])
                       (catch clojure.lang.ExceptionInfo error
                         (select-keys (ex-data error) [:error :message :field :oneof :rule]))))]
      (is (= {:error :hive-domain.proto/unsupported-rule :message type-key
              :field :v :oneof :o :rule "required"}
             (under {:groups {type-key {:o :exactly-one}}})))
      (is (= [:map {:closed true} [:v :string] [:w {:optional true} :int] [:s :string]]
             (under {:default :exactly-one :groups {type-key {:o :flatten}}})))))
  (testing "E1 with an override of a nil schema and :optional properties"
    (is (= {:error :hive-domain.proto/conflicting-constraint
            :message :hive.domain.test.v1/pv-r2-required-override
            :field :v}
           (with-overrides "refused/pv_r2_required_override.proto"
             :hive.domain.test.v1/pv-r2-required-override
             {:v {:schema nil :properties {:optional true}}}))))
  (testing "an empty rule message of a wrapper's own family renders as no rule"
    (let [schema (get-in (generated "refused/pv_r3_wrapper_empty.proto")
                         [:types :hive.domain.test.v1/pv-r3-wrapper-empty :schema])]
      (is (= (field schema :w) (field schema :v)))
      (is (= :int (field schema :v))))))

(deftest the-varint-readers-at-their-edges
  (is (= [["sint64.lt" Long/MAX_VALUE] ["sint64.gt" Long/MIN_VALUE]]
         (declared-rules "pv_r3_reader_edges" "a")))
  (is (= [["sint64.lt" Long/MIN_VALUE] ["sint64.gt" Long/MAX_VALUE]]
         (declared-rules "pv_r3_reader_edges" "b")))
  (is (= [["uint64.lt" 18446744073709551615N] ["uint64.gt" 0]]
         (declared-rules "pv_r3_reader_edges" "c")))
  (is (= [["uint32.lte" 4294967295]]
         (declared-rules "pv_r3_reader_edges" "d"))))

;; --- round 4 ------------------------------------------------------------------

(deftest string-length-rules-at-the-uint64-edges
  (testing "a length past the largest long is refused by name"
    (doseq [[file message rule]
            [["pv_r4_max_len_max" :pv-r4-max-len-max "string.max_len"]
             ["pv_r4_min_len_high" :pv-r4-min-len-high "string.min_len"]
             ["pv_r4_wrapper_max_len" :pv-r4-wrapper-max-len "string.max_len"]]]
      (is (= {:error :hive-domain.proto/unsupported-rule
              :message (keyword "hive.domain.test.v1" (name message))
              :field :s
              :location {:proto-field "s" :number 1}
              :rule rule}
             (generation-error (str "refused/" file ".proto")))
          file)))
  (testing "lengths a long holds still lower"
    (let [schema (get-in (generated "refused/pv_r4_lengths_kept.proto")
                         [:types :hive.domain.test.v1/pv-r4-lengths-kept :schema])]
      (is (= [:string {:max 9223372036854775807}] (field schema :top)))
      (is (= [:string {:min 2 :max 8}] (field schema :pair)))))
  (testing "declared reads the uint64 value as the number it is"
    (is (= [["string.max_len" 18446744073709551615N]]
           (declared-rules "pv_r4_max_len_max" "s")))))

(deftest the-generated-constraints-validate-what-they-say
  (let [schema (schema-of validated-file "Validated")
        valid? (fn [key value] (m/validate (one-field-schema schema key) {key value}))]
    (testing "inside an inclusive lower bound"
      (is (valid? :int32-gte 3))
      (is (not (valid? :int32-gte 2))))
    (testing "inside an inclusive upper bound"
      (is (valid? :int32-lte 9))
      (is (not (valid? :int32-lte 10))))
    (testing "inside an exclusive lower bound"
      (is (valid? :int32-gt 4))
      (is (not (valid? :int32-gt 3))))
    (testing "inside an exclusive upper bound"
      (is (valid? :int32-lt 8))
      (is (not (valid? :int32-lt 9))))
    (testing "the const point"
      (is (valid? :int32-const 7))
      (is (not (valid? :int32-const 6)))
      (is (not (valid? :int32-const 8))))
    (testing "inside the string length bounds"
      (is (valid? :string-min-len "ab"))
      (is (not (valid? :string-min-len "a")))
      (is (valid? :string-max-len "abcdefgh"))
      (is (not (valid? :string-max-len "abcdefghi"))))
    (testing "the twin refuses exactly the values the protovalidate field refuses"
      (let [twin (schema-of validated-file "Twin")
            twin-valid? (fn [key value]
                          (m/validate (one-field-schema twin key) {key value}))]
        (doseq [[key value] [[:int32-gte 2] [:int32-gte 3] [:int32-lte 10]
                             [:int32-gt 3] [:int32-lt 9] [:int32-const 6]
                             [:int32-const 7] [:string-min-len "a"]
                             [:string-max-len "abcdefghi"]]]
          (is (= (twin-valid? key value) (valid? key value))
              (str key " " (pr-str value))))))))
