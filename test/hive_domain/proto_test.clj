(ns hive-domain.proto-test
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.proto :as proto]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def fixture-root "test/fixtures/proto")
(def fixture-file "hive/domain/test/v1/payment.proto")

(defn- temp-project []
  (.toFile (java.nio.file.Files/createTempDirectory
            "hive-domain-proto-test"
            (make-array java.nio.file.attribute.FileAttribute 0))))

(defn- config [project]
  {:project-dir (.getAbsolutePath project)
   :proto-paths [(.getCanonicalPath (io/file fixture-root))]
   :files [fixture-file]
   :namespace 'hive-domain.generated.payment
   :output-dir "generated"
   :domain-id :hive.domain.test/payment
   :domain-version "1.0.0"
   :kondo-export {:group "hive-domain"
                  :artifact "generated-test"
                  :resources-dir "tooling-resources"}})

(defn- annotated-config [project]
  {:project-dir (.getAbsolutePath project)
   :proto-paths [(.getCanonicalPath (io/file fixture-root))
                 (.getCanonicalPath (io/file "proto"))]
   :files ["hive/domain/test/v1/annotated.proto"]
   :namespace 'hive-domain.generated.annotated
   :output-dir "generated"
   :domain-id :hive.domain.test/annotated
   :domain-version "1.0.0"
   :overrides {:aliases {:domain/cents [:int {:min 0}]}}})

(defn- map-entry [schema field]
  (some #(when (= field (first %)) %) (drop 2 schema)))

(deftest proto3-compiles-to-portable-domain-spec
  (let [project (temp-project)
        {:keys [domain output-file]} (proto/transpile! (config project))
        compiled (domain/compile-domain domain)]
    (testing "enum zero sentinel is excluded from the domain"
      (is (= [:enum :applied :exceeds-limit]
             (get-in domain [:types :hive.domain.test.v1/allocation-outcome-kind
                             :schema]))))
    (testing "messages preserve field shape and presence"
      (let [schema (get-in domain [:types :hive.domain.test.v1/allocation-item
                                   :schema])]
        (is (= [:parcela-id :string] (map-entry schema :parcela-id)))
        (is (= [:amount [:or :int :double]] (map-entry schema :amount)))
        (is (= [:note {:optional true} :string] (map-entry schema :note)))
        (is (= [:labels {:optional true} [:map-of :string :string]]
               (map-entry schema :labels)))))
    (testing "RPCs become typed operation plans"
      (is (= [{:signature [:hive.domain.test.v1/plan-allocation-input]
               :output :hive.domain.test.v1/plan-allocation-output}]
             (mapv #(select-keys % [:signature :output])
                   (get-in domain [:operations :hive.domain.test.v1/plan-allocation
                                   :methods]))))
      (is (seq (get-in compiled
                       [:operations :hive.domain.test.v1/plan-allocation
                        :typed-clojure :type]))))
    (testing "generated source loads as ordinary CLJC"
      (is (.isFile (io/file output-file)))
      (load-file output-file)
      (is (= domain
             (var-get (ns-resolve 'hive-domain.generated.payment 'spec)))))))

(deftest transpilation-is-deterministic-and-syncs-tooling
  (let [project (temp-project)
        cfg (config project)
        first-run (proto/transpile! cfg)
        first-source (slurp (:output-file first-run))
        second-run (proto/transpile! cfg)
        kondo (edn/read-string
               (slurp (io/file project ".clj-kondo/config.edn")))
        lsp (edn/read-string
             (slurp (io/file project ".lsp/config.edn")))
        export (edn/read-string
                (slurp (io/file project
                                "tooling-resources"
                                "clj-kondo.exports"
                                "hive-domain"
                                "generated-test"
                                "config.edn")))]
    (is (= first-source (slurp (:output-file second-run))))
    (is (= :off
           (get-in kondo
                   [:config-in-ns 'hive-domain.generated.payment
                    :linters :missing-docstring :level])))
    (is (contains? (:source-paths lsp) "generated"))
    (is (= kondo export))))

(deftest protoc-failures-are-data-rich
  (let [project (temp-project)]
    (is (= :hive-domain.proto/no-proto-path
           (try
             (proto/transpile! (assoc (config project) :proto-paths []))
             (catch clojure.lang.ExceptionInfo error
               (:error (ex-data error))))))
    (is (= :hive-domain.proto/no-files
           (try
             (proto/transpile! (assoc (config project) :files []))
             (catch clojure.lang.ExceptionInfo error
               (:error (ex-data error))))))
    (is (thrown-with-msg?
         clojure.lang.ExceptionInfo
         #"protoc failed"
         (proto/transpile!
          (assoc (config project)
                 :files ["hive/domain/test/v1/missing.proto"]))))))

(deftest overrides-give-proto-scalars-their-domain-semantics
  (let [project (temp-project)
        {:keys [domain]}
        (proto/transpile!
         (assoc (config project)
                :overrides
                {:aliases {:domain/cents [:int {:min 0}]}
                 :fields
                 {:hive.domain.test.v1/allocation-item
                  {:parcela-id :uuid
                   :amount {:schema :domain/cents
                            :properties {:doc "centavos"}}
                   :note [:string {:max 280}]}
                  :hive.domain.test.v1/plan-allocation-input
                  {:applications :any}}}))
        item (get-in domain [:types :hive.domain.test.v1/allocation-item :schema])
        input (get-in domain [:types :hive.domain.test.v1/plan-allocation-input
                              :schema])]
    (testing "a bare Malli keyword replaces the proto scalar"
      (is (= [:parcela-id :uuid] (map-entry item :parcela-id))))
    (testing "an alias resolves, and per-field properties reach the map entry"
      (is (= [:amount {:doc "centavos"} [:int {:min 0}]]
             (map-entry item :amount))))
    (testing "presence stays Proto's to decide"
      (is (= [:note {:optional true} [:string {:max 280}]]
             (map-entry item :note))))
    (testing "and so does cardinality — an override replaces the element schema,
              not the repetition around it"
      (is (= [:applications {:optional true} [:vector :any]]
             (map-entry input :applications))))
    (testing "an untouched field keeps what Proto said"
      (is (= [:labels {:optional true} [:map-of :string :string]]
             (map-entry item :labels))))
    (testing "wire field numbers are untouched by any of it"
      (is (= {:amount 2 :labels 4 :note 3 :parcela-id 1}
             (get-in domain [:types :hive.domain.test.v1/allocation-item
                             :wire :proto :fields]))))))

(deftest an-override-naming-nothing-fails-the-transpile
  (let [project (temp-project)
        error-of (fn [overrides]
                   (try (proto/transpile! (assoc (config project)
                                                 :overrides overrides))
                        nil
                        (catch clojure.lang.ExceptionInfo error
                          (ex-data error))))]
    (testing "an unknown field would silently drop the constraint it carries"
      (let [data (error-of {:fields {:hive.domain.test.v1/allocation-item
                                     {:no-such-field :uuid}}})]
        (is (= :hive-domain.proto/unknown-override (:error data)))
        (is (= [{:kind :unknown-field
                 :type :hive.domain.test.v1/allocation-item
                 :field :no-such-field}]
               (:unknown data)))))
    (testing "as would an unknown type"
      (is (= :hive-domain.proto/unknown-override
             (:error (error-of {:fields {:no.such/type {:x :uuid}}})))))))

(deftest overrides-declared-on-the-contract-are-read-from-field-options
  (let [project (temp-project)
        {:keys [domain]} (proto/transpile! (annotated-config project))
        schema (get-in domain [:types :hive.domain.test.v1/contract :schema])]
    (testing "a bare Malli keyword on the field replaces the proto scalar"
      (is (= [:id :uuid] (map-entry schema :id))))
    (testing "an option keyword resolves against the config's aliases"
      (is (= [:amount-cents {:doc "centavos"} [:int {:min 0}]]
             (map-entry schema :amount-cents))))
    (testing "properties alone leave the proto schema in place"
      (is (= [:note {:doc "free text" :optional true} :string]
             (map-entry schema :note))))
    (testing "and cardinality still belongs to Proto"
      (is (= [:tags {:optional true} [:vector [:string {:max 16}]]]
             (map-entry schema :tags))))
    (testing "an unannotated field is untouched"
      (is (= [:plain :string] (map-entry schema :plain))))))

(deftest config-wins-over-what-the-contract-declares
  (let [project (temp-project)
        {:keys [domain]}
        (proto/transpile!
         (assoc-in (annotated-config project)
                   [:overrides :fields :hive.domain.test.v1/contract]
                   {:id [:string {:min 1}]}))
        schema (get-in domain [:types :hive.domain.test.v1/contract :schema])]
    (testing "a repository can override a contract it does not own"
      (is (= [:id [:string {:min 1}]] (map-entry schema :id))))
    (testing "while every field it did not name keeps the contract's own say"
      (is (= [:amount-cents {:doc "centavos"} [:int {:min 0}]]
             (map-entry schema :amount-cents))))))

(deftest the-options-proto-declares-its-package-for-go-and-java
  (let [options (slurp "proto/hive/domain/v1/options.proto")
        option-of (fn [name]
                    (some-> (re-find (re-pattern (str "option " name " = \"([^\"]+)\";"))
                                     options)
                            second))]
    (testing "a file that imports the options can be generated for Go"
      (is (= "github.com/hive-agi/hive-domain/proto/hive/domain/v1;domainv1"
             (option-of "go_package"))
          "protoc-gen-go refuses an imported file with no go_package"))
    (testing "and for Java, under the hive package namespace"
      (is (= "com.hive_agi.domain.v1" (option-of "java_package"))))
    (testing "the wire package itself is untouched"
      (is (re-find (re-pattern "(?m)^package hive\\.domain\\.v1;$") options))
      (is (not (re-find (re-pattern "package\\s+com\\.hive_agi") options))
          "the Go/Java packages are options, not the proto package")))
  (testing "the option numbers are unchanged, so existing contracts still load"
    (let [options (slurp "proto/hive/domain/v1/options.proto")]
      (doseq [number ["50001" "50002" "50101" "50106" "50201"]]
        (is (re-find (re-pattern (str "= " number ";")) options))))))
