(ns hive-domain.adapter.malli-corpus-test
  "The adapter's first law on every Malli form this repository holds, and what
   the Proto front end builds on the way to those forms.

   The corpus is every type of every example spec and of every Proto fixture
   that transpiles, each fixture under each oneof policy. On all of it a form
   comes back from `raise` then `lower` equal and printing alike, which is what
   lets the front end build a neutral type first and emit the same bytes.

   What stays opaque is pinned, form by form: every such form was written by
   hand, in a spec or in a Proto option. The descriptor path alone leaves
   nothing opaque."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.adapter.malli :as malli]
            [hive-domain.core :as domain]
            [hive-domain.core.type :as t]
            [hive-domain.examples.bazaar :as bazaar]
            [hive-domain.examples.caixa :as caixa]
            [hive-domain.examples.outbound :as outbound]
            [hive-domain.examples.parcela :as parcela]
            [hive-domain.examples.todo :as todo]
            [hive-domain.proto :as proto]
            [hive-domain.proto.oneof :as oneof])
  (:import [java.io File]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; --- the corpus -------------------------------------------------------------------

(defn- spec-value [spec] (if (fn? spec) (spec) spec))

(def ^:private examples
  "Label -> normalized example spec."
  (delay
    (into (sorted-map)
          (map (fn [[label spec]] [label (domain/normalize (spec-value spec))]))
          {:bazaar bazaar/spec
           :caixa caixa/spec
           :caixa-defective caixa/defective-spec
           :outbound outbound/spec
           :outbound-defective outbound/defective-spec
           :parcela parcela/spec
           :parcela-defective parcela/defective-spec
           :parcela-stale-row parcela/stale-row-spec
           :todo todo/spec})))

(def ^:private fixture-root (io/file "test/fixtures/proto"))

(def ^:private fixtures
  "Every Proto fixture that transpiles, by its path under the fixture root.
   The ones under `refused/` exist to be refused."
  (->> (file-seq fixture-root)
       (filter #(str/ends-with? (.getName ^File %) ".proto"))
       (map #(str (.relativize (.toPath ^File fixture-root) (.toPath ^File %))))
       (remove #(str/starts-with? % "refused/"))
       sort
       vec))

(def ^:private policies [:flatten :at-most-one :exactly-one])

(def ^:private fixture-spec
  "The DomainSpec of one fixture under one oneof policy, or under `extra`
   transpile options."
  (memoize
   (fn [file extra]
     (:domain
      (proto/transpile!
       (merge {:project-dir (.getAbsolutePath
                             (.toFile (Files/createTempDirectory
                                       "hive-domain-malli-corpus-test"
                                       (make-array FileAttribute 0))))
               :proto-paths [(.getCanonicalPath ^File fixture-root)
                             (.getCanonicalPath (io/file "proto"))]
               :files [file]
               :namespace 'hive-domain.generated.corpus
               :output-dir "generated"
               :tooling? false
               :overrides {:aliases {:domain/cents [:int {:min 0}]}}}
              extra))))))

(defn- under
  "The DomainSpec of fixture `file` under oneof `policy`."
  [file policy]
  (fixture-spec file {:oneof-policy policy}))

(def ^:private corpus
  "`[label spec]` for every spec of the corpus."
  (delay
    (concat (map (fn [[label spec]] [[:example label] spec]) @examples)
            (for [file fixtures policy policies]
              [[:fixture file policy] (under file policy)]))))

(defn- schemas
  "`[[label type-id] schema]` for every type of every spec of the corpus."
  []
  (for [[label spec] @corpus
        [type-id definition] (:types spec)]
    [[label type-id] (:schema definition)]))

;; --- law (a) ------------------------------------------------------------------------

(deftest the-corpus-is-the-whole-repository
  (is (= 9 (count @examples)))
  (is (<= 14 (count fixtures)))
  (testing "behaviour fixtures, the wire fixtures and a consumer's contract"
    (is (every? (set fixtures)
                ["behaviour/caixa.proto" "behaviour/parcela.proto"
                 "behaviour/outbound.proto" "hive/domain/test/v1/wire.proto"
                 "hive/domain/test/v1/annotated.proto"
                 "kiosk/market/v1/market.proto"])))
  (testing "48 types of the examples, the rest from the fixtures"
    (is (<= 210 (count (schemas))))))

(deftest every-form-of-the-repository-survives-the-algebra
  (let [broken (for [[where form] (schemas)
                     :let [type (malli/raise form)
                           back (malli/lower type)]
                     :when (not (and (t/type? type)
                                     (= form back)
                                     (= (pr-str form) (pr-str back))))]
                 where)]
    (is (= [] (vec broken))
        "raise answers a neutral type whose lowering is the form, as it prints")))

;; --- what stays opaque ----------------------------------------------------------------

(defn- kept-forms
  "The distinct forms the types of `spec` keep opaque."
  [spec]
  (into #{}
        (comp (mapcat t/opaque-parts) (map :form))
        (vals (malli/types-of spec))))

(deftest what-stays-opaque-was-written-by-hand
  (testing "in the examples: a constant and an enum of integers"
    (is (= {:bazaar #{[:= "BRL"]}
            :outbound #{[:enum 0 1]}
            :outbound-defective #{[:enum 0 1]}}
           (into {}
                 (keep (fn [[label spec]]
                         (when-let [kept (not-empty (kept-forms spec))]
                           [label kept])))
                 @examples))))
  (testing "in the fixtures: what a Proto option carried in as Malli text"
    (is (= {"behaviour/outbound.proto" #{[:enum 0 1]}
            "hive/domain/test/v1/annotated.proto"
            #{:uuid {:doc "centavos"} {:doc "free text" :optional true}}
            "hive/domain/test/v1/validated.proto" #{{:doc "kept"}}}
           (into {}
                 (keep (fn [file]
                         (when-let [kept (not-empty (kept-forms (under file :flatten)))]
                           [file kept])))
                 fixtures))))
  (testing "a held oneof adds nothing opaque, but for the one group no sum carries"
    (doseq [file fixtures
            policy [:at-most-one :exactly-one]
            :when (not= ["hive/domain/test/v1/lone_arm.proto" :at-most-one]
                        [file policy])]
      (is (= (kept-forms (under file :flatten)) (kept-forms (under file policy)))
          (str file " " policy)))))

;; --- the front end: oneofs --------------------------------------------------------------

(def ^:private lone-arm-file "hive/domain/test/v1/lone_arm.proto")
(def ^:private scattered :hive.domain.test.v1/scattered-arms)
(def ^:private lone-arm :hive.domain.test.v1/lone-arm)

(defn- neutral
  "The neutral type of `type-id` in `spec`."
  [spec type-id]
  (malli/of-typedef (get-in spec [:types type-id])))

(deftest a-flattened-oneof-is-optional-fields-and-a-held-one-is-a-sum
  (let [fields [(t/field :early (t/string) :optional)
                (t/field :between (t/string))
                (t/field :late (t/string) :optional)]]
    (testing "flattened, as the Malli form has no trace of the group"
      (is (= (t/record fields) (neutral (under lone-arm-file :flatten) scattered))))
    (testing "held: fields in number order, variants in declaration order"
      (is (= (t/record fields {:sums [(t/sum [:late :early] :optional)]})
             (neutral (under lone-arm-file :at-most-one) scattered)))
      (is (= (t/record fields {:sums [(t/sum [:late :early] :required)]})
             (neutral (under lone-arm-file :exactly-one) scattered))))))

(deftest a-policy-writes-what-oneof-constrain-writes
  (doseq [file fixtures
          policy [:at-most-one :exactly-one]
          [type-id {:keys [schema wire]}] (:types (under file policy))
          :when (= :message (get-in wire [:proto :kind]))]
    (is (= (pr-str (oneof/constrain
                    (get-in (under file :flatten) [:types type-id :schema])
                    (oneof/normalize policy)
                    type-id
                    (get-in wire [:proto :oneofs])))
           (pr-str schema))
        (str file " " policy " " type-id))))

(deftest a-group-that-is-no-sum-keeps-the-form-it-always-had
  (testing "one arm held to at most one, beside a wide group: the sampling
            cases count it, so the form is kept whole"
    (let [schema (get-in (under lone-arm-file :at-most-one) [:types lone-arm :schema])
          [head lead] schema]
      (is (= [:and :or] [head (first lead)]))
      (is (= 11 (count (drop 2 lead))) "ten arms, or none")
      (is (= (t/opaque :malli schema)
             (neutral (under lone-arm-file :at-most-one) lone-arm)))))
  (testing "held to exactly one, both groups are sums"
    (is (= [(t/sum [:only] :required)
            (t/sum (mapv #(keyword (str "w" %)) (range 10)) :required)]
           (:sums (neutral (under lone-arm-file :exactly-one) lone-arm)))))
  (testing "alone, it leaves the record as flattening does"
    (let [alone (fixture-spec lone-arm-file
                              {:oneof-policy {:default :flatten
                                              :groups {lone-arm {:lone :at-most-one}}}})]
      (is (= (neutral (under lone-arm-file :flatten) lone-arm)
             (neutral alone lone-arm)))
      (is (empty? (:sums (neutral alone lone-arm)))))))

;; --- the front end: overrides ------------------------------------------------------------

(deftest an-override-reaches-the-schema-as-it-was-written
  (let [item :hive.domain.test.v1/allocation-item
        spec (fixture-spec
              "hive/domain/test/v1/payment.proto"
              {:overrides
               {:aliases {:domain/cents [:int {:min 0}]}
                :fields
                {item {:parcela-id [:re {:gen/elements ["a"]} "^a$"]
                       :amount {:schema [:int {:max 10 :min 0}]
                                :properties {:optional true :doc "x"}}
                       :note {:schema :domain/cents
                              :properties {:optional false :title "t"}}
                       :labels {:properties {:doc "labels"}}}}}})
        schema (get-in spec [:types item :schema])]
    (testing "key order and properties included, since the form is emitted"
      (is (= (str "[:map {:closed true}"
                  " [:parcela-id [:re #:gen{:elements [\"a\"]} \"^a$\"]]"
                  " [:amount {:optional true, :doc \"x\"} [:int {:max 10, :min 0}]]"
                  " [:note {:optional true, :title \"t\"} [:int {:min 0}]]"
                  " [:labels {:doc \"labels\", :optional true}"
                  " [:map-of :string :string]]]")
             (pr-str schema))))
    (testing "what the algebra reads of it is neutral, the rest is kept"
      (is (= (t/record
              [(t/field :parcela-id (t/opaque :malli [:re {:gen/elements ["a"]} "^a$"]))
               (t/field :amount (t/opaque :malli [:int {:max 10 :min 0}]) :optional
                        (t/opaque :malli {:optional true :doc "x"}))
               (t/field :note (t/int {:min 0}) :optional
                        (t/opaque :malli {:optional true :title "t"}))
               (t/field :labels (t/map (t/string) (t/string)) :optional
                        (t/opaque :malli {:doc "labels" :optional true}))])
             (neutral spec item))))))
