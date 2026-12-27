(ns hive-domain.proto-validate-lowering-test
  "The protovalidate rule families that lower: enum `defined_only`
   / `in` / `not_in` / `const`, repeated `min_items` / `max_items`, map
   `min_pairs` / `max_pairs`, and an element rule (`repeated.items`,
   `map.keys`, `map.values`) whose inner rule is lowered through the same
   table. Each is lowered to exactly the set protovalidate accepts, or refused
   by name; an inner rule is named under its outer one
   (`repeated.items.string.pattern`).

   Every fixture is Proto text compiled by the protoc on the PATH."
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.adapter.malli :as malli]
            [hive-domain.core.type :as t]
            [hive-domain.proto :as proto]
            [malli.core :as m])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private op-enum
  "enum Op { OP_UNSPECIFIED = 0; OP_PUT = 1; OP_DEL = 2; OP_GET = 3; }")

(defn- generated
  "Generate rv/v1/m.proto holding `body` (Proto text after the imports):
   the spec, or the refusal's ex-data cut to what names it."
  [body]
  (let [root (.toFile (Files/createTempDirectory "hive-domain-pv-lowering"
                                                 (make-array FileAttribute 0)))
        dir (io/file root "rv" "v1")]
    (.mkdirs dir)
    (spit (io/file dir "m.proto")
          (str "syntax = \"proto3\";\npackage rv.v1;\n"
               "import \"buf/validate/validate.proto\";\n" body "\n"))
    (try (:domain (proto/transpile!
                   {:project-dir (.getAbsolutePath root)
                    :proto-paths [(.getCanonicalPath root)
                                  (.getCanonicalPath (io/file "proto"))]
                    :files ["rv/v1/m.proto"]
                    :namespace 'rv.generated
                    :tooling? false
                    :domain-id :rv/v1
                    :domain-version "1.0.0"}))
         (catch clojure.lang.ExceptionInfo error
           (select-keys (ex-data error) [:error :message :field :rule :field-type])))))

(defn- field-form
  "The Malli form of field `v` of message M declared by `field-decl`, beside
   `extra` declarations, or the refusal."
  ([field-decl] (field-form field-decl ""))
  ([field-decl extra]
   (let [spec (generated (str extra "\nmessage M { " field-decl " }"))]
     (if (:error spec)
       spec
       (some #(when (= :v (first %)) (last %))
             (drop 2 (get-in spec [:types :rv.v1/m :schema])))))))

(defn- refused [rule]
  {:error :hive-domain.proto/unsupported-rule :message :rv.v1/m :field :v :rule rule})

;; --- the neutral type forms --------------------------------------------------

(deftest a-list-and-a-map-carry-a-size-bound
  (testing "the algebra admits :min / :max on a list and on a map"
    (is (t/type? (assoc (t/list (t/string)) :min 1 :max 6)))
    (is (t/type? (assoc (t/map (t/string) (t/int)) :min 0 :max 3)))
    (is (= :not-a-length (:reason (t/explain (assoc (t/list (t/string)) :min -1))))))
  (testing "Malli lowers them as :vector / :map-of properties and raises them back"
    (doseq [type [(assoc (t/list (t/string)) :max 6)
                  (assoc (t/list (t/string)) :min 1 :max 6)
                  (assoc (t/map (t/string) (t/int)) :min 1)]]
      (is (= type (malli/raise (malli/lower type))) (pr-str type)))
    (is (= [:vector {:min 1 :max 6} :string]
           (malli/lower (assoc (t/list (t/string)) :min 1 :max 6))))
    (is (= [:map-of {:max 3} :string :int]
           (malli/lower (assoc (t/map (t/string) (t/int)) :max 3))))))

;; --- repeated ----------------------------------------------------------------

(deftest repeated-item-counts-lower-to-a-list-size-bound
  (is (= [:vector {:max 6} :string]
         (field-form "repeated string v = 1 [(buf.validate.field).repeated.max_items = 6];")))
  (is (= [:vector {:min 1 :max 6} :string]
         (field-form "repeated string v = 1 [(buf.validate.field).repeated = {min_items: 1, max_items: 6}];")))
  (testing "the bound holds as protovalidate's does"
    (let [form (field-form "repeated string v = 1 [(buf.validate.field).repeated = {min_items: 1, max_items: 2}];")]
      (is (not (m/validate form [])))
      (is (m/validate form ["a" "b"]))
      (is (not (m/validate form ["a" "b" "c"])))))
  (testing "a count past the largest long has no neutral form: refused by name"
    (is (= (refused "repeated.max_items")
           (field-form "repeated string v = 1 [(buf.validate.field).repeated.max_items = 18446744073709551615];"))))
  (testing "unique stays refused: the list has no distinct-elements form"
    (is (= (refused "repeated.unique")
           (field-form "repeated string v = 1 [(buf.validate.field).repeated.unique = true];")))))

(deftest an-item-rule-lowers-through-the-same-table
  (testing "JournalEntry.keys: at most 6 parts, each at most 50 characters"
    (is (= [:vector {:max 6} [:string {:max 50}]]
           (field-form (str "repeated string v = 1 [(buf.validate.field).repeated = "
                            "{max_items: 6, items: {string: {max_len: 50}}}];")))))
  (testing "an integer item rule intersects as a field rule does"
    (is (= [:vector [:int {:min 2 :max 9}]]
           (field-form (str "repeated int32 v = 1 [(buf.validate.field).repeated.items"
                            ".int32 = {gt: 1, lte: 9}];")))))
  (testing "an inner rule with no row is refused under its outer name"
    (is (= (refused "repeated.items.string.pattern")
           (field-form "repeated string v = 1 [(buf.validate.field).repeated.items.string.pattern = \"^a$\"];"))))
  (testing "an inner inverted range is refused by its upstream id, under the outer name"
    (is (= (refused "repeated.items.int32.gt_lt_exclusive")
           (field-form "repeated int32 v = 1 [(buf.validate.field).repeated.items.int32 = {gt: 9, lt: 1}];"))))
  (testing "an inner rule of another family is a type mismatch, named in full"
    (is (= {:error :hive-domain.proto/rule-type-mismatch :message :rv.v1/m :field :v
            :rule "repeated.items.int32.gte" :field-type "string"}
           (field-form "repeated string v = 1 [(buf.validate.field).repeated.items.int32.gte = 1];"))))
  (testing "required and cel inside items are refused by name"
    (is (= (refused "repeated.items.required")
           (field-form "repeated string v = 1 [(buf.validate.field).repeated.items.required = true];")))
    (is (= (refused "repeated.items.cel")
           (field-form (str "repeated string v = 1 [(buf.validate.field).repeated.items.cel = "
                            "{id: \"x\", expression: \"true\"}];"))))))

;; --- map ---------------------------------------------------------------------

(deftest map-pairs-keys-and-values-lower
  (is (= [:map-of {:min 1 :max 3} [:string {:min 1}] [:int {:min 1}]]
         (field-form (str "map<string, int32> v = 1 [(buf.validate.field).map = "
                          "{min_pairs: 1, max_pairs: 3, keys: {string: {min_len: 1}}, "
                          "values: {int32: {gte: 1}}}];"))))
  (testing "a refused key or value rule is named under map.keys / map.values"
    (is (= (refused "map.keys.string.pattern")
           (field-form "map<string, int32> v = 1 [(buf.validate.field).map.keys.string.pattern = \"^a$\"];")))
    (is (= (refused "map.values.int32.in")
           (field-form "map<string, int32> v = 1 [(buf.validate.field).map.values.int32.in = 1];"))))
  (testing "a value rule of the key's family is a mismatch"
    (is (= {:error :hive-domain.proto/rule-type-mismatch :message :rv.v1/m :field :v
            :rule "map.values.string.min_len" :field-type "int32"}
           (field-form "map<string, int32> v = 1 [(buf.validate.field).map.values.string.min_len = 1];")))))

;; --- enum --------------------------------------------------------------------

(deftest enum-rules-restrict-the-declared-members
  (testing "defined_only, and not_in the sentinel, is the declared enum itself"
    (is (= :rv.v1/op
           (field-form "Op v = 1 [(buf.validate.field).enum.defined_only = true];" op-enum)))
    (is (= :rv.v1/op
           (field-form "Op v = 1 [(buf.validate.field).enum = {defined_only: true, not_in: [0]}];"
                       op-enum))))
  (testing "in, not_in and const keep the members whose numbers they admit"
    (is (= [:enum :put :get]
           (field-form "Op v = 1 [(buf.validate.field).enum = {in: [1, 3, 9]}];" op-enum)))
    (is (= [:enum :put :get]
           (field-form "Op v = 1 [(buf.validate.field).enum.not_in = 2];" op-enum)))
    (is (= [:enum :del]
           (field-form "Op v = 1 [(buf.validate.field).enum.const = 2];" op-enum)))
    (is (= [:enum :get]
           (field-form "Op v = 1 [(buf.validate.field).enum = {in: [1, 3], not_in: [1]}];" op-enum))))
  (testing "a rule that admits no declared member is refused by name"
    (is (= (refused "enum.in")
           (field-form "Op v = 1 [(buf.validate.field).enum = {in: [0, 9]}];" op-enum)))
    (is (= (refused "enum.not_in")
           (field-form "Op v = 1 [(buf.validate.field).enum = {const: 2, not_in: [2]}];" op-enum))))
  (testing "example stays refused"
    (is (= (refused "enum.example")
           (field-form "Op v = 1 [(buf.validate.field).enum.example = 1];" op-enum))))
  (testing "an enum item rule lowers inside the list"
    (is (= [:vector [:enum :put :del]]
           (field-form "repeated Op v = 1 [(buf.validate.field).repeated.items.enum.not_in = 3];"
                       op-enum)))))
