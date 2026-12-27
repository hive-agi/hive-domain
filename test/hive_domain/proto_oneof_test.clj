(ns hive-domain.proto-oneof-test
  "PROTO-ADT-2-MALLI: the opt-in `:oneof-policy` of `descriptor->domain`.

   The default keeps a real oneof flattened into optional keys. `:at-most-one`
   and `:exactly-one` constrain the emitted Malli so a map with two arms of one
   group is rejected. The central test is exhaustive: for every subset of the
   fixture's arms, the emitted validator agrees with the policy stated as a
   plain count."
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.proto :as proto]
            [hive-domain.proto.oneof :as oneof]
            [hive-domain.verify :as verify]
            [malli.core :as m]
            [malli.generator :as mg]
            [malli.registry :as mr]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private fixture-root "test/fixtures/proto")
(def ^:private envelope :hive.domain.test.v1/wire-envelope)
(def ^:private body :hive.domain.test.v1/wire-body)

(def ^:private groups
  "The fixture's real oneofs, as `wire.proto` declares them."
  {:target [:chat-id :seq :body]
   :delivery [:immediate :delay-seconds]
   :when [:scheduled-at :epoch-millis]})

(def ^:private arms (into [] cat (vals groups)))

(defn- temp-project []
  (.toFile (java.nio.file.Files/createTempDirectory
            "hive-domain-proto-oneof-test"
            (make-array java.nio.file.attribute.FileAttribute 0))))

(defn- transpile
  "Transpile the wire fixture; `policy` nil leaves `:oneof-policy` out."
  [policy]
  (proto/transpile!
   (cond-> {:project-dir (.getAbsolutePath (temp-project))
            :proto-paths [(.getCanonicalPath (io/file fixture-root))]
            :files ["hive/domain/test/v1/wire.proto"]
            :namespace 'hive-domain.generated.wire
            :output-dir "generated"
            :domain-id :hive.domain.test/wire
            :domain-version "1.0.0"}
     (some? policy) (assoc :oneof-policy policy))))

(def ^:private domain (memoize (fn [policy] (:domain (transpile policy)))))

(defn- schema-of [policy type-id]
  (get-in (domain policy) [:types type-id :schema]))

(defn- options [policy]
  {:registry (mr/composite-registry
              (m/default-schemas)
              (update-vals (:types (domain policy)) :schema))})

(defn- validator [policy]
  (m/validator (schema-of policy envelope) (options policy)))

(def ^:private arm-values
  "One generated value per arm, collected from valid `:exactly-one` samples
   over fixed seeds, so each arm value satisfies its own field schema."
  (delay
    (let [schema (m/schema (schema-of :exactly-one envelope)
                           (options :exactly-one))]
      (reduce (fn [found seed]
                (if (= (count arms) (count found))
                  (reduced found)
                  (merge (select-keys (mg/generate schema {:size 3 :seed seed})
                                      arms)
                         found)))
              {}
              (range 400)))))

(def ^:private base
  "A valid envelope with every arm removed."
  (delay
    (apply dissoc
           (mg/generate (m/schema (schema-of nil envelope) (options nil))
                        {:size 3 :seed 7})
           arms)))

(defn- with-arms [selected]
  (merge @base (select-keys @arm-values selected)))

(defn- subsets [items]
  (reduce (fn [acc item] (into acc (map #(conj % item)) acc)) [[]] items))

(defn- present-per-group [selected]
  (let [chosen (set selected)]
    (map (fn [[_ group-arms]] (count (filter chosen group-arms))) groups)))

(deftest the-default-is-the-flattened-product-view
  (testing "leaving the option out and saying :flatten give the same domain"
    (is (= (domain nil) (domain :flatten))))
  (testing "the message schema is still the closed map, not a conjunction"
    (is (= [:map {:closed true}] (vec (take 2 (schema-of nil envelope))))))
  (testing "the rendered source is byte-identical"
    (is (= (slurp (:output-file (transpile nil)))
           (slurp (:output-file (transpile :flatten))))))
  (testing "a flattened oneof accepts two arms of one group"
    (is (true? ((validator nil) (with-arms [:chat-id :seq]))))))

(deftest every-arm-has-a-fixture-value
  (is (= (set arms) (set (keys @arm-values))))
  (is (true? ((validator nil) @base))))

(deftest two-arms-are-rejected-one-is-accepted-and-unset-follows-the-policy
  (doseq [[policy unset-ok?] [[:at-most-one true] [:exactly-one false]]]
    (testing (name policy)
      (let [valid? (validator policy)]
        (is (false? (valid? (with-arms [:chat-id :seq :immediate :scheduled-at])))
            "two arms of :target")
        (is (true? (valid? (with-arms [:chat-id :immediate :scheduled-at])))
            "one arm of every group")
        (is (= unset-ok? (valid? @base)) "no arm at all")
        (is (= unset-ok? (valid? (with-arms [:chat-id :immediate])))
            "one group unset")))))

(deftest the-validator-agrees-with-the-policy-on-every-arm-subset
  (doseq [[policy holds?] [[:flatten (constantly true)]
                           [:at-most-one #(<= % 1)]
                           [:exactly-one #(= % 1)]]]
    (testing (name policy)
      (let [valid? (validator policy)
            disagreements (remove (fn [selected]
                                    (= (every? holds? (present-per-group selected))
                                       (valid? (with-arms selected))))
                                  (subsets arms))]
        (is (= 128 (count (subsets arms))))
        (is (empty? disagreements))))))

(deftest presence-is-key-presence
  (testing "a nil-valued arm key still counts as that arm being set"
    (let [value (assoc (with-arms [:chat-id :immediate :scheduled-at]) :seq nil)]
      (is (false? ((validator :at-most-one) value))))))

(deftest only-real-oneofs-are-constrained
  (testing "a proto3 optional is no group: it combines freely with an arm"
    (let [value (assoc (with-arms [:chat-id :immediate :scheduled-at])
                       :note "kept")]
      (is (true? ((validator :exactly-one) value)))
      (is (true? ((validator :exactly-one) (dissoc value :note))))))
  (testing "a message without a real oneof keeps its schema under any policy"
    (is (= (schema-of nil body) (schema-of :exactly-one body))))
  (testing "the wire facts do not depend on the policy"
    (is (= (get-in (domain nil) [:types envelope :wire])
           (get-in (domain :exactly-one) [:types envelope :wire])))))

(deftest the-constraints-are-plain-deterministic-data
  (testing "pairs in declaration order, then the presence disjunction"
    (is (= [[:not [:map [:a :any] [:b :any]]]
            [:not [:map [:a :any] [:c :any]]]
            [:not [:map [:b :any] [:c :any]]]]
           (oneof/constraints :at-most-one [:a :b :c])))
    (is (= [[:not [:map [:a :any] [:b :any]]]
            [:or [:map [:a :any]] [:map [:b :any]]]]
           (oneof/constraints :exactly-one [:a :b])))
    (is (= [] (oneof/constraints :flatten [:a :b]))))
  (testing "groups are constrained independently, in key order"
    (is (= [:and [:map]
            [:not [:map [:c :any] [:d :any]]]
            [:not [:map [:a :any] [:b :any]]]]
           (oneof/constrain [:map] (oneof/normalize :at-most-one) :t
                            {:z [:a :b] :m [:c :d]}))))
  (testing "two runs render the same bytes"
    (is (= (slurp (:output-file (transpile :exactly-one)))
           (slurp (:output-file (transpile :exactly-one)))))))

(deftest a-group-can-override-the-default
  (let [policy {:default :at-most-one
                :groups {envelope {:target :exactly-one :when :flatten}}}
        valid? (validator policy)]
    (is (false? (valid? @base)) ":target must be set")
    (is (true? (valid? (with-arms [:seq]))) ":delivery may stay unset")
    (is (false? (valid? (with-arms [:seq :immediate :delay-seconds])))
        ":delivery still refuses two arms")
    (is (true? (valid? (with-arms [:seq :scheduled-at :epoch-millis])))
        ":when is flattened")))

(deftest a-bad-policy-fails-generation
  (testing "an unknown policy never falls back to :flatten"
    (doseq [policy [:exactly-on "exactly-one" {:default :one}
                    {:groups {envelope {:target :sum}}}
                    {:default :flatten :group {}}]]
      (is (= :hive-domain.proto/oneof-policy
             (try (transpile policy) nil
                  (catch clojure.lang.ExceptionInfo e (:error (ex-data e)))))
          (pr-str policy))))
  (testing "an override must name a real oneof of a message"
    (doseq [[groups expected]
            [[{envelope {:destination :exactly-one}}
              [{:kind :unknown-oneof :type envelope :group :destination}]]
             [{envelope {:note :exactly-one}}
              [{:kind :unknown-oneof :type envelope :group :note}]]
             [{:hive.domain.test.v1/missing {:target :exactly-one}}
              [{:kind :unknown-type :type :hive.domain.test.v1/missing}]]
             [{:hive.domain.test.v1/wire-status {:target :exactly-one}}
              [{:kind :unknown-type :type :hive.domain.test.v1/wire-status}]]]]
      (is (= {:error :hive-domain.proto/unknown-oneof :unknown expected}
             (try (transpile {:groups groups}) nil
                  (catch clojure.lang.ExceptionInfo e (ex-data e))))))))

(deftest a-constrained-domain-passes-the-publish-gate
  (doseq [policy [:at-most-one :exactly-one]]
    (testing (name policy)
      (let [report (verify/check-spec (domain policy))]
        (is (true? (:sampled report)))
        (is (= [] (:bad report)))))))
