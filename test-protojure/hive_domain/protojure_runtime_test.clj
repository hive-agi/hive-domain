(ns hive-domain.protojure-runtime-test
  "`hive-domain.protojure` against a real Protojure runtime: values of the
   DomainSpec go out as protobuf bytes and come back.

   The hand-written spec of `hive-domain.protojure-test` pins what the bridge
   does; this namespace pins that Protojure really spells values that way. Run
   with `clojure -M:test:test-protojure -d test-protojure`."
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [clojure.walk :as walk]
            [hive-domain.contract :as contract]
            [hive-domain.proto :as proto]
            [hive-domain.protojure :as protojure]
            [hive.domain.wiretest.v1 :as wire]
            [protojure.protobuf :as protobuf]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- temp-project []
  (str (java.nio.file.Files/createTempDirectory
        "hive-domain-protojure-runtime-test"
        (make-array java.nio.file.attribute.FileAttribute 0))))

(def ^:private spec
  (delay
    (:domain
     (proto/transpile!
      {:project-dir (temp-project)
       :proto-paths [(.getCanonicalPath (io/file "test-protojure/proto"))]
       :files ["hive/domain/wiretest/v1/parcel.proto"]
       :namespace 'hive-domain.generated.wiretest
       :output-dir "generated"
       :domain-id :hive.domain/wiretest
       :domain-version "1.0.0"
       :oneof-policy :at-most-one}))))

(def ^:private parcel :hive.domain.wiretest.v1/parcel)

(defn- decoded
  "`value` as Protojure decodes it from the bytes it was written as."
  [value]
  (-> ((protojure/writer @spec) parcel value)
      wire/new-Parcel
      protobuf/->pb
      wire/pb->Parcel))

(defn- round-trip [value]
  ((protojure/reader @spec) parcel (decoded value)))

(defn- problem [value]
  ((contract/validator @spec) parcel value))

(defn- as-decoded
  "What the wire can still tell of `value`: an alias is its number's first
   name, an absent list or map is an empty one, and Protojure writes no zero of
   a repeated scalar."
  [value]
  (-> (merge {:legs [] :stops [] :by-hub {} :scan-codes [] :weights []}
             (walk/postwalk-replace {:truck :road} value))
      (update :scan-codes #(filterv seq %))
      (update :weights #(filterv (complement zero?) %))))

(defn- instant
  "The generator knows a Timestamp only as a string, so its samples are no
   instants."
  [index]
  (str (java.time.Instant/ofEpochSecond (* 86399 index) (* 1000 index))))

(def ^:private samples
  (delay
    (let [generate (contract/generator @spec {:size 12})]
      (mapv (fn [index]
              (let [value (generate parcel index)]
                (cond-> value
                  (contains? value :pickup-at) (assoc :pickup-at (instant index)))))
            (range 300)))))

(def ^:private members
  {:destination [:locker :counter :address :transit :pickup-at :returned]
   :payer [:sender-tax-id :invoice-to]
   :handed-to [:neighbour-name :pickup-point]})

(deftest a-value-survives-the-wire
  (testing "the samples reach every member of every oneof, and both alias names"
    (is (= (set (mapcat val members))
           (into #{} (comp (mapcat keys) (filter (set (mapcat val members)))) @samples)))
    (is (= #{:road :truck :air} (set (map :route @samples)))))
  (doseq [value @samples]
    (is (nil? (problem value)))
    (let [back (round-trip value)]
      (is (= (as-decoded value) back))
      (is (nil? (problem back))))))

(deftest protojure-spells-values-the-way-the-bridge-reads-them
  (let [value {:id "p" :route :road :urgency :normal :grade :plain
               :origin {:street "s" :via :air}}]
    (testing "the last declared name of an aliased number, sentinel or not"
      (is (= {:route :route-truck :urgency :urgency-normal :grade :grade-unspecified}
             (select-keys (decoded value) [:route :urgency :grade]))))
    (testing "Protojure refuses to write the other names of the number"
      (is (thrown? AssertionError
                   (protobuf/->pb (wire/new-Parcel {:route :route-road})))))
    (testing "an unset oneof is nil, and a set one holds its member"
      (is (= [nil nil] ((juxt :destination :payer) (decoded value))))
      (is (= {:returned false} (:destination (decoded (assoc value :returned false))))))
    (testing "a map field without entries is a vector"
      (is (= [] (:by-hub (decoded value)))))
    (testing "a zero of a repeated scalar is lost on write, and only there"
      (is (= ["a" "b"] (:scanCodes (decoded (assoc value :scan-codes ["a" "" "b"])))))
      (is (= [1000 500] (:weights (decoded (assoc value :weights [1000 0 500])))))
      (is (= [1000 0 500]
             (:weights (wire/pb->Parcel (byte-array [-86 1 5 -24 7 0 -12 3]))))))
    (testing "a name keeps its case and every underscore"
      (is (= {:plannedRoute :route-air
              :scanCodes ["c"]
              :handedTo {:pickup--point {:street "s"}}}
             (-> (assoc value :planned-route :air :scan-codes ["c"]
                        :pickup-point {:street "s"})
                 decoded
                 (select-keys [:plannedRoute :scanCodes :handedTo])
                 (update-in [:handedTo :pickup--point] select-keys [:street])))))))
