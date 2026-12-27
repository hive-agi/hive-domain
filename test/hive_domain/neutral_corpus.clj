(ns hive-domain.neutral-corpus
  "The corpus a reader's equality test runs over: every type of every Proto
   fixture, every type of every example, and the hand-written forms a reader's
   own tests use.

   A fixture that does not transpile is left out with its reason, so the
   corpus never silently shrinks: `total` counts the skipped fixtures."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [hive-domain.core :as domain]
            [hive-domain.examples.bazaar :as bazaar]
            [hive-domain.examples.caixa :as caixa]
            [hive-domain.examples.outbound :as outbound]
            [hive-domain.examples.parcela :as parcela]
            [hive-domain.examples.todo :as todo]
            [hive-domain.proto :as proto])
  (:import [java.io File]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def fixture-root "test/fixtures/proto")

(def ^:private example-specs
  {:bazaar bazaar/spec
   :caixa caixa/spec
   :caixa-defective caixa/defective-spec
   :outbound outbound/spec
   :outbound-defective outbound/defective-spec
   :parcela parcela/spec
   :parcela-defective parcela/defective-spec
   :parcela-stale-row parcela/stale-row-spec
   :todo todo/spec})

(defn- spec-value [spec] (if (fn? spec) (spec) spec))

(def ^:private fixture-files
  "Every Proto fixture file, by its path under the fixture root."
  (delay
    (let [root (io/file fixture-root)]
      (->> (file-seq root)
           (filter #(str/ends-with? (.getName ^File %) ".proto"))
           (map #(str (.relativize (.toPath ^File root) (.toPath ^File %))))
           sort
           vec))))

(def ^:private policies [:flatten :at-most-one :exactly-one])

(defn- transpile-options
  [file policy]
  {:project-dir (.getAbsolutePath
                 (.toFile (Files/createTempDirectory
                           "hive-domain-neutral-corpus"
                           (make-array FileAttribute 0))))
   :proto-paths [(.getCanonicalPath (io/file fixture-root))
                 (.getCanonicalPath (io/file "proto"))]
   :files [file]
   :namespace 'hive-domain.generated.neutral-corpus
   :output-dir "generated"
   :tooling? false
   :overrides {:aliases {:domain/cents [:int {:min 0}]}}
   :oneof-policy policy})

(defn- fixture-spec
  "`{:spec DomainSpec}`, or `{:refused {:file :policy :error}}`."
  [file policy]
  (try
    {:spec (:domain (proto/transpile! (transpile-options file policy)))}
    (catch Throwable error
      {:refused {:file file :policy policy :error (or (ex-message error) "threw")}})))

(def ^:private runs
  "`[label result]` of every fixture under every policy."
  (delay (for [file @fixture-files policy policies]
           [[:fixture file policy] (fixture-spec file policy)])))

(def examples
  "Label -> the example's normalized DomainSpec."
  (delay
    (into (sorted-map)
          (map (fn [[label spec]] [label (domain/normalize (spec-value spec))]))
          example-specs)))

(def corpus
  "`[label DomainSpec]` of every example, then of every fixture that
   transpiles."
  (delay
    (concat (map (fn [[label spec]] [[:example label] spec]) @examples)
            (keep (fn [[label result]] (when-let [spec (:spec result)] [label spec]))
                  @runs))))

(def refused
  "The fixture runs that did not transpile."
  (delay (keep (comp :refused second) @runs)))

(defn defs
  "`[[label type-id] type-definition]` for every type of the corpus."
  []
  (for [[label spec] @corpus [type-id definition] (:types spec)]
    [[label type-id] definition]))

(defn schemas
  "`[[label type-id] malli-form]` for every type of the corpus."
  []
  (map (fn [[label definition]] [label (:schema definition)]) (defs)))

(defn hand-written
  "Label -> the hand-written forms the readers' own tests use, plus the corner
   forms a hand-written spec can take and no fixture writes."
  []
  (sorted-map
   :values-test/ranged [:int {:min 0 :max 10000}]
   :values-test/nested [:map {:closed true}
                        [:outer [:map {:closed true}
                                 [:inner [:enum :a :b]]
                                 [:n [:int {:min 0 :max 2}]]]]
                        [:f :boolean]]
   :values-test/union [:multi {:dispatch :k}
                       [:x [:map {:closed true} [:k [:= :x]] [:v [:int {:min 0 :max 1}]]]]
                       [:y [:map {:closed true} [:k [:= :y]] [:v :boolean]]]]
   :values-test/over-limit-beside-any [:map {:closed true}
                                       [:big [:int {:min 0 :max 20000}]]
                                       [:x :any]]
   :values-test/int [:int]
   :values-test/inverted [:int {:min 5 :max 4}]
   :values-test/enum [:enum :a :b]
   :values-test/boolean :boolean
   :values-test/any :any
   :values-test/string :string
   :values-test/open-map [:map [:a :boolean]]
   :values-test/optional-map [:map {:closed true} [:a {:optional true} :boolean]]
   :values-test/not-a-schema [:not-a-real-schema-type]
   :values-test/empty-map :map
   :values-test/empty-map-vector [:map]
   :values-test/pattern [:re "^a$"]
   :values-test/ref :domain/cents
   :values-test/vector [:vector [:string {:max 16}]]
   :values-test/map-of [:map-of :string :string]
   :values-test/float [:or :int :double]
   :values-test/bytes 'bytes?
   :values-test/constant [:= "BRL"]
   :values-test/integer-enum [:enum 0 1]
   :state-domain-test/state-map [:map {:closed true}
                                 [:kind [:enum :open :closed]]
                                 [:enabled :boolean]
                                 [:count [:int {:min 0 :max 1}]]]
   :state-domain-test/optional-map [:map {:closed true}
                                    [:tag {:optional false} :domain/tag]]
   :lower-bounds-test/parcela [:map {:closed true}
                               [:due [:int {:min 0}]]
                               [:paid {:optional true} [:int {:min 0 :max 500}]]
                               [:delta :int]
                               [:rank [:and [:int {:min 0}] [:int {:max 9}]]]
                               [:count 'nat-int?]
                               [:label :string]
                               [:maybe-paid [:maybe [:int {:min 0}]]]
                               [:inner [:map [:n 'pos-int?]]]]
   :lower-bounds-test/nat-int 'nat-int?
   :lower-bounds-test/pos-int 'pos-int?
   :lower-bounds-test/and [:and [:int {:min 0}] [:int {:max 9}]]))

(defn total
  "How many forms the corpus holds, over how many fixtures, and which fixture
   runs were skipped."
  []
  {:forms (count (schemas))
   :hand-written (count (hand-written))
   :fixtures (count @fixture-files)
   :skipped (vec (distinct (map :file @refused)))})
