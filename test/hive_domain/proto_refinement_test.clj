(ns hive-domain.proto-refinement-test
  "The proto contract and protobuf-JSON refinement tree reject malformed,
   escaped and incomplete source rather than silently generating weaker code."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.evidence :as evidence]
            [hive-domain.proto :as proto]
            [hive-domain.proto-chain :as chain]
            [hive-domain.examples.refine :as refine]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- temp-dir []
  (.toFile (java.nio.file.Files/createTempDirectory
            "proto-refinement-source" (make-array java.nio.file.attribute.FileAttribute 0))))

(defn- generated [proto-text tree-text]
  (let [dir (temp-dir)]
    (spit (io/file dir chain/proto-file) proto-text)
    (spit (io/file dir "confirm-tree.json") tree-text)
    (:domain (proto/transpile! (chain/config (.getPath dir))))))

(def proto-text (slurp (io/file chain/proto-root chain/proto-file)))
(def tree-text (slurp (io/file chain/proto-root "confirm-tree.json")))

(defn- refused [proto-text tree-text]
  (try (generated proto-text tree-text)
       nil
       (catch clojure.lang.ExceptionInfo e (ex-data e))))

(deftest a-proto-rpc-transpiles-to-a-typed-tree-and-contract
  (let [spec (generated proto-text tree-text)
        {:keys [contract triple tree-file]}
        (get-in spec [:metadata :proto/refinements :handover/confirm])]
    (is (= "confirm-tree.json" tree-file))
    (is (= {:params [] :pre [:>= [:var :declared] 1]
            :post [:= [:var :confirmed] [:var :declared]]
            :frame #{:confirmed} :effect {:confirmed [:var :declared]}}
           contract))
    (is (refine/hole-free? triple))
    (is (= :seq (first (:stmt triple))))
    (is (= :case (first (nth (:stmt triple) 3))))
    (is (= :protobuf (get-in spec [:metadata :source])))
    (is (not-any? #(= "hive.domain.v1" (namespace %)) (keys (:types spec))))
    (testing "the authored tree is part of the spec hash"
      (is (not= (evidence/spec-hash spec)
                (evidence/spec-hash (generated proto-text
                                               (str/replace tree-text
                                                            "[:> [:var :declared] 0]"
                                                            "[:> [:var :declared] 1]"))))))))

(deftest malformed-sidecars-are-refused-by-method
  (doseq [[label text expected]
          [["unknown JSON field" (str/replace tree-text "\"result\"" "\"unknown\": 42, \"result\"") :invalid-tree-json]
           ["two statement variants" (str/replace tree-text "\"skip\": {}" "\"skip\": {}, \"assign\": {}") :invalid-tree-json]
           ["no statement variant" (str/replace tree-text "\"skip\": {}" "") :statement-variant]
           ["missing midpoint" (str/replace tree-text
                                             "\"midpoint\": \"[:and [:= [:var :confirmed] [:var :declared]] [:>= [:var :declared] 1]]\","
                                             "") :missing-field]
           ["outside Expr" (str/replace tree-text
                                           "[:var :confirmed]" "[:shell :confirmed]") :not-an-expression]
           ["extra form" (str/replace tree-text "[:var :confirmed]" "[:var :confirmed] [:var :declared]") :several-forms]
           ["reserved name" (str/replace tree-text "\":confirmed\": \"[:var :declared]\""
                                         "\":refine/ret\": \"[:var :declared]\"") :invalid-variable]]]
    (testing label
      (let [{:keys [reason service method]} (refused proto-text text)]
        (is (= expected reason))
        (is (= ["Machine" "Confirm"] [service method]))))))

(deftest incomplete-or-unsafe-method-option-is-refused
  (testing "no contract does not become an unverified tree"
    (is (= :incomplete-refinement
           (:reason (refused (str/replace proto-text
                                          #"(?s)    option \(hive[.]domain[.]v1[.]refinement_contract\) = \{.*?    \};\n"
                                          "") tree-text)))))
  (testing "an escaping path is never followed"
    (is (= :unsafe-tree-path
           (:reason (refused (str/replace proto-text "confirm-tree.json" "../escape.json")
                             tree-text))))))
