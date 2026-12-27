(ns hive-domain.compiler-property-test
  "Generative proof of the compiler's own laws, via hive-test properties and a
   hive-schemas triad driven by hive-domain's own IR schema.

   The example-based suites pin behaviour on one fixture. These pin the claims
   the design rests on — that normalizing twice changes nothing, that the
   ergonomic flat form and the explicit method set are the same value, and that
   a spec survives the emit/read round trip the workspace tasks depend on."
  (:require [clojure.java.io :as io]
            [clojure.test.check.generators :as gen]
            [hive-domain.core :as domain]
            [hive-domain.module :as module]
            [hive-domain.schema :as schema]
            [hive-schemas.test :as hive-schema-test]
            [hive-test.properties :as properties])
  (:import [java.io File]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; -----------------------------------------------------------------------------
;; Generators
;; -----------------------------------------------------------------------------

(def ^:private types
  "A fixed type vocabulary. Operations are generated against it so every
   signature and output names a declared type — the interesting variation is in
   the operation shapes, not in whether references resolve."
  {:gen/alpha {:schema [:map {:closed true} [:gen.alpha/n [:int {:min 0}]]]}
   :gen/beta  {:schema [:map {:closed true} [:gen.beta/s :string]]}
   :gen/gamma {:schema [:enum :one :two :three]}})

(def ^:private gen-type-id (gen/elements (vec (keys types))))

(def ^:private gen-signature (gen/vector gen-type-id 1 3))

(def ^:private gen-operation
  (gen/one-of
   [;; ergonomic flat form, single argument
    (gen/fmap (fn [[input output]] {:input input :output output})
              (gen/tuple gen-type-id gen-type-id))
    ;; ergonomic flat form, multi-argument
    (gen/fmap (fn [[signature output]] {:input signature :output output})
              (gen/tuple gen-signature gen-type-id))
    ;; explicit method set — distinct signatures, since a repeat is rejected as
    ;; :ambiguous-dispatch and would make the spec invalid by construction
    (gen/fmap (fn [[signatures output]]
                {:methods (mapv (fn [signature]
                                  {:signature signature :output output})
                                signatures)})
              (gen/tuple (gen/vector-distinct gen-signature
                                              {:min-elements 1 :max-elements 3})
                         gen-type-id))]))

(def ^:private gen-operation-id
  (gen/fmap #(keyword "gen" (str "op" %)) (gen/choose 0 9)))

(def ^:private gen-spec
  (gen/fmap (fn [operations]
              {:domain/id :gen/v1
               :domain/version "0.1.0"
               :types types
               :operations operations
               :laws {}
               :machines {}})
            (gen/map gen-operation-id gen-operation {:max-elements 4})))

(def ^:private gen-normalized-spec (gen/fmap domain/normalize gen-spec))

;; -----------------------------------------------------------------------------
;; Compiler laws
;; -----------------------------------------------------------------------------

(properties/defprop-idempotent normalize-is-idempotent
  domain/normalize gen-spec {:num-tests 200})

(properties/defprop-total check-always-answers
  domain/check gen-spec
  {:pred #(and (boolean? (:valid? %)) (schema/valid? (:domain %)))
   :num-tests 200})

(defn- explicit-methods
  "Rewrite every ergonomic flat operation into its explicit method-set form."
  [spec]
  (update spec :operations update-vals
          (fn [operation]
            (if (:methods operation)
              operation
              (let [input (:input operation)]
                {:methods [{:signature (if (vector? input) input [input])
                            :output (:output operation)}]})))))

;; The happy path is a CLAIM: writing an operation flat and writing it as a
;; one-method set are the same domain. Asserted here over generated shapes
;; rather than the single fixture that motivated it.
(properties/defprop-metamorphic flat-form-equals-its-method-set
  domain/normalize explicit-methods = gen-spec {:num-tests 200})

(defn- contract-plans-match-methods?
  [spec]
  (let [artifact (domain/compile-domain spec)
        methods (->> artifact :operations vals (mapcat :methods) count)]
    (and (= methods (get-in artifact [:report :coverage :operations :methods]))
         (= methods (get-in artifact [:report :coverage :operations
                                      :methods-by-facet :hive-schemas]
                            0))
         (every? #(some? (get-in % [:hive-schemas :name]))
                 (mapcat :methods (vals (:operations artifact)))))))

;; One contract plan per method — the cascade rule, over arbitrary method sets.
(properties/defprop-total one-contract-plan-per-method
  contract-plans-match-methods? gen-spec {:pred true? :num-tests 100})

;; -----------------------------------------------------------------------------
;; Emit / read round trip
;; -----------------------------------------------------------------------------

(defn- emit-module!
  "Write `spec` the way hive-domain.proto writes one, and return its module."
  [spec]
  (let [dir (.toFile (Files/createTempDirectory
                      "hive-domain-roundtrip" (make-array FileAttribute 0)))
        module {:name "gen"
                :dir dir
                :config {:namespace 'gen.generated.v1 :output-dir "src-generated"}}
        ^File file (module/spec-file module)]
    (io/make-parents file)
    (spit file (str "(ns gen.generated.v1)\n\n(def spec\n  " (pr-str spec) ")\n"))
    module))

;; Every workspace task reads a module's spec out of its emitted FILE rather
;; than requiring its namespace. That choice is only safe if the file is a
;; faithful carrier, so the round trip is a property, not an example.
(properties/defprop-roundtrip emitted-spec-survives-the-file
  emit-module! module/read-spec gen-normalized-spec {:num-tests 50})

;; -----------------------------------------------------------------------------
;; hive-schemas triad from hive-domain's own IR schema
;; -----------------------------------------------------------------------------

(defn normalize-operation
  "Normalize one operation through the public compiler entry point."
  [operation]
  (get-in (domain/normalize {:domain/id :gen/v1
                             :types {}
                             :operations {:gen/op operation}
                             :laws {}
                             :machines {}})
          [:operations :gen/op]))

;; The IR schema generates the inputs and oracles the outputs: for every shape
;; OperationDef admits, normalizing is a no-op that stays an OperationDef.
#_{:clj-kondo/ignore [:unresolved-symbol]}
(hive-schema-test/deftrifecta-from-schema
  normalize-operation-generated
  hive-domain.compiler-property-test/normalize-operation
  {:in schema/OperationDef
   :out schema/OperationDef
   :rel (fn [_ output] (= output (normalize-operation output)))
   :contract true
   :mutation false
   :num-tests 100})
