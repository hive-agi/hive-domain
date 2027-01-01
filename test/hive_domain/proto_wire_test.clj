(ns hive-domain.proto-wire-test
  "PROTO-ADT-1-IR: the lossless wire facts `descriptor->domain` records under
   `:wire :proto`, ADDITIVELY, without moving anything a consumer already reads.

   The product view (field key -> field number, enum keyword -> number) stays
   exactly as it was. These tests pin the supplement beside it: the effective
   json_name, the scalar kind and referenced type, the real oneof a field is an
   arm of, and the reserved numbers and names."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.set :as set]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.fs :as fs]
            [hive-domain.proto :as proto]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def fixture-root "test/fixtures/proto")
(def wire-file "hive/domain/test/v1/wire.proto")
(def payment-file "hive/domain/test/v1/payment.proto")

(def ^:private added-keys
  "The keys this change adds under `:wire :proto`. Everything else is frozen."
  #{:fields-by-number :oneofs :oneof-names :reserved :reserved-ranges
    :reserved-names :values-by-number :aliases})

(def ^:private added-metadata-keys
  "The keys HD-EMIT-PROTOCOLS adds under `:metadata`, additively. Everything
   else is frozen: the product view already flattens every RPC into
   `:operations`, so the per-service identity survives here beside it."
  #{:proto/services})

(def ^:private golden
  "The full domain the payment fixture produced BEFORE this change."
  (delay (edn/read-string
          (slurp "test/fixtures/golden/payment-domain-pre-additive.edn"))))

(def ^:private caixa-golden
  "The full machine-only caixa domain as it was BEFORE :proto/services."
  (delay (edn/read-string
          (slurp "test/fixtures/golden/caixa-domain-pre-additive.edn"))))

(defn- temp-project []
  (.toFile (java.nio.file.Files/createTempDirectory
            "hive-domain-proto-wire-test"
            (make-array java.nio.file.attribute.FileAttribute 0))))

(defn- wire-config [project]
  {:project-dir (.getAbsolutePath project)
   :proto-paths [(.getCanonicalPath (io/file fixture-root))]
   :files [wire-file]
   :namespace 'hive-domain.generated.wire
   :output-dir "generated"
   :domain-id :hive.domain.test/wire
   :domain-version "1.0.0"})

(defn- payment-config [project]
  {:project-dir (.getAbsolutePath project)
   :proto-paths [(.getCanonicalPath (io/file fixture-root))]
   :files [payment-file]
   :namespace 'hive-domain.generated.payment
   :output-dir "generated"
   :domain-id :hive.domain.test/payment
   :domain-version "1.0.0"})

(defn- wire-domain []
  (:domain (proto/transpile! (wire-config (temp-project)))))

(defn- legacy-domain []
  (:domain (proto/transpile!
            (assoc (wire-config (temp-project))
                   :files ["hive/domain/test/v1/legacy.proto"]
                   :namespace 'hive-domain.generated.legacy
                   :domain-id :hive.domain.test/legacy))))

(defn- proto-wire [domain type-id]
  (get-in domain [:types type-id :wire :proto]))

(defn- map-entry [schema field]
  (some #(when (= field (first %)) %) (drop 2 schema)))

(deftest real-oneofs-are-recorded-in-declaration-order
  (let [w (proto-wire (wire-domain) :hive.domain.test.v1/wire-envelope)]
    (testing "each real group is a vector of its arm keys, in declaration order"
      (is (= {:target [:chat-id :seq :body]
              :delivery [:immediate :delay-seconds]
              :when [:scheduled-at :epoch-millis]}
             (:oneofs w))))
    (testing "a field names the group it is an arm of, or nil"
      (is (= :target (get-in w [:fields-by-number 6 :group])))
      (is (= :delivery (get-in w [:fields-by-number 13 :group])))
      (is (= :when (get-in w [:fields-by-number 18 :group])))
      (is (nil? (get-in w [:fields-by-number 1 :group]))))
    (testing "the groups are independent, not one flattened set"
      (is (= [:chat-id :seq :body :immediate :delay-seconds :scheduled-at :epoch-millis]
             (into (get-in w [:oneofs :target])
                   (into (get-in w [:oneofs :delivery])
                         (get-in w [:oneofs :when]))))))))

(deftest a-proto3-optional-is-not-a-sum
  (let [domain (wire-domain)
        w (proto-wire domain :hive.domain.test.v1/wire-envelope)]
    (testing "the optional field has explicit presence and belongs to no group"
      (is (= :explicit (get-in w [:fields-by-number 3 :presence])))
      (is (nil? (get-in w [:fields-by-number 3 :group]))))
    (testing "its synthetic oneof never reaches the table"
      (is (= #{:target :delivery :when} (set (keys (:oneofs w)))))
      (is (not (contains? (:oneofs w) :_note))))
    (testing "and it keeps the product view's optionality untouched"
      (is (= [:note {:optional true} :string]
             (map-entry (get-in domain [:types :hive.domain.test.v1/wire-envelope
                                        :schema])
                        :note))))))

(deftest json-name-is-the-effective-one
  (let [w (proto-wire (wire-domain) :hive.domain.test.v1/wire-envelope)]
    (testing "an explicit json_name option wins"
      (is (= "customLabel" (get-in w [:fields-by-number 4 :json-name]))))
    (testing "a field without the option derives lowerCamelCase"
      (is (= "chatId" (get-in w [:fields-by-number 6 :json-name])))
      (is (= "delaySeconds" (get-in w [:fields-by-number 13 :json-name]))))
    (testing "the source name and the domain key are kept beside it"
      (is (= "display_name" (get-in w [:fields-by-number 4 :name])))
      (is (= :display-name (get-in w [:fields-by-number 4 :key]))))))

(deftest the-json-schema-names-the-clojure-keys-not-the-wire-names
  ;; doc/first-use.md says so.
  (let [domain (:domain (proto/transpile! (payment-config (temp-project))))
        item :hive.domain.test.v1/allocation-item
        schema (get-in (domain/compile-domain domain) [:types item :malli :json-schema])]
    (is (= #{:parcela-id :amount :note :labels} (set (keys (:properties schema)))))
    (is (= "parcelaId" (get-in (proto-wire domain item) [:fields-by-number 1 :json-name])))))

(deftest field-numbers-carry-kind-label-and-reference
  (let [w (proto-wire (wire-domain) :hive.domain.test.v1/wire-envelope)]
    (testing "a scalar arm, in full"
      (is (= {:name "seq" :json-name "seq" :key :seq :kind :int64 :type-name nil
              :ref nil :label :optional :presence :oneof :group :target}
             (get-in w [:fields-by-number 7]))))
    (testing "a message arm resolves to the domain type id"
      (is (= :message (get-in w [:fields-by-number 8 :kind])))
      (is (= :hive.domain.test.v1/wire-body
             (get-in w [:fields-by-number 8 :ref]))))
    (testing "a repeated scalar is :repeated on both label and presence"
      (is (= :repeated (get-in w [:fields-by-number 5 :label])))
      (is (= :repeated (get-in w [:fields-by-number 5 :presence]))))
    (testing "a map field is :map"
      (is (= :map (get-in w [:fields-by-number 14 :kind]))))))

(deftest type-name-is-recorded-even-when-the-type-is-not-indexed
  (let [w (proto-wire (wire-domain) :hive.domain.test.v1/wire-envelope)]
    (testing "an indexed message records both its type name and its ref"
      (is (= "hive.domain.test.v1.WireBody"
             (get-in w [:fields-by-number 15 :type-name])))
      (is (= :hive.domain.test.v1/wire-body
             (get-in w [:fields-by-number 15 :ref]))))
    (testing "a well-known type is dropped from the index, so only :type-name survives"
      (is (= "google.protobuf.Timestamp"
             (get-in w [:fields-by-number 17 :type-name])))
      (is (nil? (get-in w [:fields-by-number 17 :ref]))))
    (testing "and the same holds for a WKT oneof arm"
      (is (= "google.protobuf.Timestamp"
             (get-in w [:fields-by-number 18 :type-name])))
      (is (nil? (get-in w [:fields-by-number 18 :ref])))
      (is (= :when (get-in w [:fields-by-number 18 :group]))))
    (testing "a scalar records no type name"
      (is (nil? (get-in w [:fields-by-number 1 :type-name]))))))

(deftest presence-follows-the-field-shape-and-the-syntax
  (let [w (proto-wire (wire-domain) :hive.domain.test.v1/wire-envelope)]
    (testing "a proto3 plain scalar or enum is :implicit"
      (is (= :implicit (get-in w [:fields-by-number 1 :presence])))
      (is (= :implicit (get-in w [:fields-by-number 4 :presence]))))
    (testing "a proto3 optional is :explicit"
      (is (= :explicit (get-in w [:fields-by-number 3 :presence]))))
    (testing "a proto3 singular message field is :explicit, whether or not it is a oneof arm"
      (is (= :explicit (get-in w [:fields-by-number 15 :presence])))
      (is (= :explicit (get-in w [:fields-by-number 16 :presence])))
      (is (= :explicit (get-in w [:fields-by-number 17 :presence]))))
    (testing "repeated and map fields are :repeated"
      (is (= :repeated (get-in w [:fields-by-number 5 :presence])))
      (is (= :repeated (get-in w [:fields-by-number 14 :presence]))))
    (testing "a real oneof arm is :oneof"
      (is (= :oneof (get-in w [:fields-by-number 6 :presence]))))))

(deftest map-fields-record-their-key-and-value-kinds
  (let [w (proto-wire (wire-domain) :hive.domain.test.v1/wire-envelope)]
    (testing "a map field carries the kinds of both sides"
      (is (= {:key {:kind :string :type-name nil :ref nil}
              :value {:kind :string :type-name nil :ref nil}}
             (get-in w [:fields-by-number 14 :map]))))
    (testing "a non-map field has no :map key at all"
      (is (not (contains? (get-in w [:fields-by-number 1]) :map))))))

(deftest nested-and-imported-types-resolve-and-map-entries-stay-out
  (let [domain (wire-domain)]
    (testing "a nested message and a nested enum are indexed by their full name"
      (is (contains? (:types domain) :hive.domain.test.v1/wire-body-part))
      (is (contains? (:types domain) :hive.domain.test.v1/wire-body-flavor))
      (is (= :hive.domain.test.v1/wire-body-part
             (get-in domain [:types :hive.domain.test.v1/wire-body
                             :wire :proto :fields-by-number 2 :ref]))))
    (testing "an imported ref resolves to a type defined in another file"
      (is (contains? (:types domain) :hive.domain.test.v1/wire-stamp))
      (is (= :hive.domain.test.v1/wire-stamp
             (get-in domain [:types :hive.domain.test.v1/wire-envelope
                             :wire :proto :fields-by-number 16 :ref]))))
    (testing "the map-entry message is never a domain type"
      (is (not-any? #(re-find #"[Hh]eaders" (name %)) (keys (:types domain)))))))

(deftest oneof-keys-are-traced-to-their-source-names
  (let [w (proto-wire (wire-domain) :hive.domain.test.v1/wire-envelope)]
    (is (= {:target "target" :delivery "delivery" :when "when"}
           (:oneof-names w)))))

(deftest a-proto2-optional-scalar-is-explicit
  (let [domain (legacy-domain)
        w (proto-wire domain :hive.domain.test.v1/wire-legacy)]
    (testing "proto2 LABEL_OPTIONAL tracks absence, unlike a proto3 plain scalar"
      (is (= :explicit (get-in w [:fields-by-number 1 :presence]))))
    (testing "proto2 LABEL_REQUIRED is :explicit too"
      (is (= :explicit (get-in w [:fields-by-number 2 :presence]))))))

(deftest reserved-numbers-and-ranges-are-kept
  (let [domain (wire-domain)
        w (proto-wire domain :hive.domain.test.v1/wire-envelope)
        e (proto-wire domain :hive.domain.test.v1/wire-status)]
    (testing "message ranges keep the INCLUSIVE-end convention, a single number and a span"
      (is (= [{:start 2 :end 2} {:start 9 :end 11} {:start 1000 :end 536870911}]
             (:reserved-ranges w))))
    (testing ":reserved stays a small number set: only single numbers, no span is expanded"
      (is (= #{2} (:reserved w)))
      (is (not (contains? (:reserved w) 1000)))
      (is (not (contains? (:reserved w) 9))))
    (testing "message reserved names"
      (is (= ["legacy_field"] (:reserved-names w))))
    (testing "enum ranges are already inclusive, and a wide one is kept whole"
      (is (= [{:start 3 :end 3} {:start 5 :end 7} {:start 100 :end 2147483647}]
             (:reserved-ranges e)))
      (is (= #{3} (:reserved e)))
      (is (= ["WIRE_STATUS_LEGACY" "WIRE_STATUS_OLD"] (:reserved-names e))))))

(deftest a-wide-reserved-range-does-not-explode-transpile
  (let [started (System/nanoTime)
        domain (wire-domain)
        elapsed-ms (quot (- (System/nanoTime) started) 1000000)]
    (testing "transpile! finishes on a fixture with `reserved 1000 to max` (and enum `100 to max`)"
      (is (pos? (count (:types domain))))
      (is (< elapsed-ms 60000)))
    (testing "and it records the wide ranges as bounded pairs, one per declaration"
      (is (= {:start 1000 :end 536870911}
             (last (get-in domain [:types :hive.domain.test.v1/wire-envelope
                                   :wire :proto :reserved-ranges]))))
      (is (= {:start 100 :end 2147483647}
             (last (get-in domain [:types :hive.domain.test.v1/wire-status
                                   :wire :proto :reserved-ranges])))))))

(deftest a-field-inside-a-wide-reserved-range-fails-validation
  (let [domain (wire-domain)
        bad (assoc-in domain [:types :hive.domain.test.v1/wire-envelope
                              :wire :proto :fields :too-big] 5000)]
    (testing "5000 falls inside `reserved 1000 to max`, so wire-errors reports it"
      (is (= [{:kind :reserved-proto-field-number
               :path [:types :hive.domain.test.v1/wire-envelope
                      :wire :proto :fields :too-big]
               :value 5000}]
             (filter #(= :reserved-proto-field-number (:kind %))
                     (:errors (domain/check bad))))))))

(deftest reserved-field-numbers-fail-validation-on-proto-output
  (let [domain (wire-domain)
        reserved (get-in domain [:types :hive.domain.test.v1/wire-envelope
                                 :wire :proto :reserved])]
    (testing "a field numbered into a reserved range is reported by wire-errors"
      (is (contains? reserved 2))
      (let [bad (assoc-in domain [:types :hive.domain.test.v1/wire-envelope
                                  :wire :proto :fields :sneaky] 2)
            errors (filter #(= :reserved-proto-field-number (:kind %))
                           (:errors (domain/check bad)))]
        (is (= [{:kind :reserved-proto-field-number
                 :path [:types :hive.domain.test.v1/wire-envelope
                        :wire :proto :fields :sneaky]
                 :value 2}]
               errors))))))

(deftest enum-numeric-aliases-keep-every-spelling
  (let [e (proto-wire (wire-domain) :hive.domain.test.v1/wire-status)]
    (testing "values-by-number keeps the first declared (canonical) spelling"
      (is (= {0 "WIRE_STATUS_UNSPECIFIED"
              1 "WIRE_STATUS_READY"
              2 "WIRE_STATUS_DONE"}
             (:values-by-number e))))
    (testing "aliases name the canonical first spelling and the rest"
      (is (= {:ready {:number 1
                      :canonical "WIRE_STATUS_READY"
                      :aliases ["WIRE_STATUS_PREPARED"]
                      :keys [:prepared]}}
             (:aliases e))))
    (testing "the product view still keeps one keyword per number"
      (is (= {:ready 1 :prepared 1 :done 2} (:values e))))))

(deftest the-new-wire-facts-are-deterministic
  (let [a (proto/transpile! (wire-config (temp-project)))
        b (proto/transpile! (wire-config (temp-project)))]
    (testing "the rendered source is byte-identical across runs, key order included"
      (is (= (slurp (:output-file a)) (slurp (:output-file b)))))
    (testing "and the value agrees"
      (is (= (:domain a) (:domain b))))))

(deftest additive-only-existing-output-is-unchanged
  (let [project (temp-project)
        {:keys [domain]} (proto/transpile! (payment-config project))
        pruned (-> domain
                   (update :types
                           (fn [types]
                             (into (empty types)
                                   (map (fn [[id definition]]
                                          [id (update definition :wire
                                                      (fn [w]
                                                        (update w :proto
                                                                #(apply dissoc % added-keys))))]))
                                   types)))
                   (update :metadata #(apply dissoc % added-metadata-keys)))]
    (testing "dropping only the new keys reproduces the pre-change domain exactly,
              and renders to the same bytes"
      (is (= @golden pruned))
      (is (= (fs/pprint-str @golden) (fs/pprint-str pruned))))
    (testing "every pre-change key is still present, and only the new ones appeared"
      (doseq [[id definition] (:types @golden)]
        (let [before (set (keys (get-in definition [:wire :proto])))
              after  (set (keys (get-in domain [:types id :wire :proto])))]
          (is (set/subset? before after) (str id " lost a key"))
          (is (set/subset? after (into before added-keys))
              (str id " gained an unexpected key")))))
    (testing "the metadata gains only :proto/services, additively"
      (let [before (set (keys (:metadata @golden)))
            after (set (keys (:metadata domain)))]
        (is (set/subset? before after) "a pre-change metadata key was lost")
        (is (set/subset? after (into before added-metadata-keys))
            "metadata gained an unexpected key")
        (is (= ["PaymentApplications"]
               (mapv :service (:proto/services (:metadata domain)))))))))

(deftest a-domain-with-no-port-carries-no-services-key
  (testing "a machine-only proto keeps the pre-change metadata, key included"
    (let [project (temp-project)
          {:keys [domain]} (proto/transpile!
                            {:project-dir (.getAbsolutePath project)
                             :proto-paths [(.getCanonicalPath (io/file fixture-root))
                                           (.getCanonicalPath (io/file "proto"))]
                             :files ["behaviour/caixa.proto"]
                             :namespace 'probe.caixa :output-dir "gen"
                             :domain-id :probe/caixa :domain-version "1.0.0"
                             :tooling? false})]
      (is (empty? (get-in domain [:metadata :proto/services])))
      (is (not (contains? (:metadata domain) :proto/services))
          "an empty :proto/services would drift every no-port spec")
      (testing "and the whole domain equals the pre-change golden, with nothing pruned"
        (is (= @caixa-golden domain))))))
