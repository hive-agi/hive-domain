(ns hive-domain.core.port-test
  "The two type ports and their conformance suite."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.adapter.malli :as malli]
            [hive-domain.core :as domain]
            [hive-domain.core.port :as port]
            [hive-domain.core.type :as t]
            [hive-domain.proto :as proto]
            [hive-domain.adapter.malli.check])
  (:import [java.io File]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private an-instance
  "A lowering instance, to show that an instance is passed through."
  (reify port/TypeLowering
    (adapter-id [_] :an-instance)
    (lower-type [_ type] type)
    (refusals [_ _] [])))

(deftest a-registered-key-resolves
  (is (identical? malli/lowering (port/resolve-lowering :malli)))
  (is (satisfies? port/TypeChecker (port/resolve-checker :malli))))

(deftest an-instance-passes-through
  (is (identical? an-instance (port/resolve-lowering an-instance)))
  (let [checker (reify port/TypeChecker
                  (checker-id [_] :an-instance)
                  (validator [_ _ _] (constantly true))
                  (explain [_ _ _ _] nil))]
    (is (identical? checker (port/resolve-checker checker)))))

(deftest an-unknown-key-is-refused-and-names-what-there-is
  (testing "both resolvers refuse the same way"
    (doseq [[resolve port-name] [[port/resolve-lowering :lowering]
                                 [port/resolve-checker :checker]]]
      (let [data (try (resolve :no-such-adapter)
                      (catch clojure.lang.ExceptionInfo e (ex-data e)))]
        (is (= :hive-domain.core.port/unknown-adapter (:error data)))
        (is (= port-name (:port data)))
        (is (= :no-such-adapter (:adapter data)))
        (is (= [:malli] (:known data)) "the known keys are listed, sorted")))))

(deftest the-conformance-suite-is-not-vacuous
  (testing "a lowering that refuses and lowers the same type is caught"
    (let [broken (reify port/TypeLowering
                   (adapter-id [_] :broken)
                   (lower-type [_ type] type)
                   (refusals [_ type] [{:path [] :kind (:kind type)
                                        :reason :cannot-lower}]))
          {:keys [checked violations]}
          (port/conformance broken (sorted-map :a (t/int) :b (t/string)))]
      (is (= 2 checked))
      (is (= [:refuses-but-lowers :refuses-but-lowers] (mapv :kind violations)))
      (is (= [:a :b] (mapv :type violations)))))
  (testing "a lowering that refuses the one kind it cannot express agrees"
    (let [partial-lowering (reify port/TypeLowering
                             (adapter-id [_] :partial)
                             (lower-type [_ type]
                               (when (= :bytes (:kind type))
                                 (throw (ex-info "no bytes"
                                                 {:reason :cannot-lower
                                                  :adapter :partial}))))
                             (refusals [_ type]
                               (if (= :bytes (:kind type))
                                 [{:path [] :kind :bytes :reason :cannot-lower}]
                                 [])))]
      (is (= [] (:violations (port/conformance partial-lowering
                                               (sorted-map :a (t/int)
                                                           :b (t/bytes))))))))
  (testing "a throw with another reason is named"
    (let [wrong (reify port/TypeLowering
                  (adapter-id [_] :wrong)
                  (lower-type [_ _] (throw (ex-info "boom" {:reason :boom})))
                  (refusals [_ _] [{:path [] :kind :int :reason :boom}]))]
      (is (= [:wrong-throw-reason]
             (mapv :kind (:violations (port/conformance wrong (sorted-map :a (t/int))))))))))

(deftest conformance-is-clean-on-malli
  (is (= [] (:violations (port/conformance (port/resolve-lowering :malli)
                                           (sorted-map :int (t/int {:min 0 :max 3})
                                                       :text (t/string {:pattern "^a"})
                                                       :any (t/any)))))))

;; --- the Liskov suite over the whole proto corpus ----------------------------

(def ^:private fixture-root (io/file "test/fixtures/proto"))

(def ^:private fixtures
  "Every Proto fixture that transpiles, by path under the fixture root; the
   ones under `refused/` exist to be refused."
  (->> (file-seq fixture-root)
       (filter #(str/ends-with? (.getName ^File %) ".proto"))
       (map #(str (.relativize (.toPath ^File fixture-root) (.toPath ^File %))))
       (remove #(str/starts-with? % "refused/"))
       sort
       vec))

(defn- types-of-fixture
  "`{type-id neutral-type}` for every type of `file`, raised the way
   `hive-domain.adapter.malli-corpus-test` raises a fixture."
  [file]
  (malli/types-of
   (domain/normalize
    (:domain
     (proto/transpile!
      {:project-dir (.getAbsolutePath
                     (.toFile (Files/createTempDirectory
                               "hive-domain-port-test" (make-array FileAttribute 0))))
       :proto-paths [(.getCanonicalPath ^File fixture-root)
                     (.getCanonicalPath (io/file "proto"))]
       :files [file]
       :namespace 'hive-domain.generated.port
       :output-dir "generated"
       :tooling? false})))))

(deftest conformance-holds-over-every-proto-fixture
  (let [lowering (port/resolve-lowering :malli)
        types (reduce (fn [acc file] (into acc (types-of-fixture file)))
                      (sorted-map)
                      fixtures)
        {:keys [checked violations]} (port/conformance lowering types)]
    (is (< 0 checked))
    (is (= [] (vec violations)))
    (testing "the corpus is the repository's fixtures, and it is used"
      (is (<= 14 (count fixtures)))
      (is (<= checked (count types))))))
