(ns hive-domain.wire.fixture
  "The DomainSpec of `codec.proto` and its wire plan, for the wire tests."
  (:require [clojure.java.io :as io]
            [hive-domain.proto :as proto]
            [hive-domain.wire.plan :as plan])
  (:import [java.io File]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- in-temp-folder
  "`(f folder)` of a new folder, which is deleted afterwards."
  [f]
  (let [folder (.toFile (Files/createTempDirectory "hive-domain-wire-test"
                                                   (make-array FileAttribute 0)))]
    (try (f folder)
         (finally (run! io/delete-file (reverse (file-seq folder)))))))

(defn transpiled
  "The DomainSpec of the fixture proto `file`, `options` added to the
   transpiler's config."
  ([file] (transpiled file {}))
  ([file options]
   (in-temp-folder
    (fn [^File project]
      (:domain (proto/transpile!
                (merge {:project-dir (.getAbsolutePath project)
                        :proto-paths [(.getCanonicalPath (io/file "test/fixtures/proto"))
                                      (.getCanonicalPath (io/file "proto"))]
                        :files [file]
                        :namespace 'hive-domain.generated.codec
                        :output-dir "generated"
                        :domain-id :hive.domain.test/codec
                        :domain-version "1.0.0"}
                       options)))))))

(defn of-source
  "The DomainSpec of the proto3 `source`, given without its syntax line, with
   `options` added to the transpiler's config."
  ([source] (of-source source {}))
  ([source options]
   (in-temp-folder
    (fn [^File folder]
      (spit (io/file folder "source.proto") (str "syntax = \"proto3\";\n" source))
      (transpiled "source.proto"
                  (merge {:proto-paths [(.getCanonicalPath folder)
                                        (.getCanonicalPath (io/file "proto"))]}
                         options))))))

(def spec
  (delay (transpiled "hive/domain/test/v1/codec.proto")))

(def wire-plan
  (delay (plan/plan @spec)))
