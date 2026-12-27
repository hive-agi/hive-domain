(ns hive-domain.emit-adt-test
  "PROTO-ADT-3-EMIT: the opt-in `:adt` emitter turns the lossless wire facts
   under `:wire :proto` into ordinary hive-dsl `defadt` source.

   The product view stays what it was: a message is a closed Malli map, an enum
   is a Malli `:enum`. Beside it this emitter reads the REAL oneofs and the
   non-sentinel enum values and emits a sibling namespace of closed sums, one
   per enum and one per real oneof. Messages are never turned into sums.

   Fixture: `test/fixtures/proto/hive/domain/test/v1/adt.proto`, whose wire
   facts are pinned by `hive-domain.proto-wire-test`."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-dsl.adt]
            [hive-domain.emit.adt :as adt-emit]
            [hive-domain.module :as module]
            [hive-domain.proto :as proto]
            [hive-domain.workspace :as workspace]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def fixture-root "test/fixtures/proto")
(def adt-file "hive/domain/test/v1/adt.proto")

(def ^:private enum-id :hive.domain.test.v1/allocation-outcome-kind)
(def ^:private invariante-id :hive.domain.test.v1/invariante)
(def ^:private anexo-id :hive.domain.test.v1/documento-anexo)

(defn- workspace-run
  "Run one workspace task over a throwaway repository."
  [root arguments]
  (binding [*out* (java.io.StringWriter.)]
    (workspace/run root arguments)))

(defn- temp-project []
  (.toFile (java.nio.file.Files/createTempDirectory
            "hive-domain-emit-adt-test"
            (make-array java.nio.file.attribute.FileAttribute 0))))

(defn- adt-config [project]
  {:project-dir (.getAbsolutePath project)
   :proto-paths [(.getCanonicalPath (io/file fixture-root))]
   :files [adt-file]
   :namespace 'hive-domain.generated.adt
   :output-dir "generated"
   :domain-id :hive.domain.test/adt
   :domain-version "1.0.0"})

(def ^:private domain
  "The compiled fixture domain, built once."
  (delay (:domain (proto/transpile! (adt-config (temp-project))))))

(def ^:private wire-domain
  "The #12 `wire.proto` fixture, so the emitter is also exercised on the fixture
   the upstream test already pinned."
  (delay (:domain (proto/transpile!
                   (assoc (adt-config (temp-project))
                          :files ["hive/domain/test/v1/wire.proto"]
                          :namespace 'hive-domain.generated.wire
                          :domain-id :hive.domain.test/wire)))))

(def ^:private zero-domain
  "The meaningful-zero fixture: `CODE_OK = 0` is a business value, not a
   sentinel, so the sum keeps it exactly as the product `:enum` does."
  (delay (:domain (proto/transpile!
                   (assoc (adt-config (temp-project))
                          :files ["hive/domain/test/v1/zero.proto"]
                          :namespace 'hive-domain.generated.zero
                          :domain-id :hive.domain.test/zero)))))

(def ^:private lone-domain
  "The lone-sentinel fixture: an enum whose only value is a wire-only zero."
  (delay (:domain (proto/transpile!
                   (assoc (adt-config (temp-project))
                          :files ["hive/domain/test/v1/empty_enum.proto"]
                          :namespace 'hive-domain.generated.lone
                          :domain-id :hive.domain.test/lone)))))

(defn- plan-for
  "The emitted plan for a type, and for a oneof also its group."
  ([type-id] (plan-for type-id nil))
  ([type-id group]
   (first (filter #(and (= type-id (:type-id %)) (= group (:group %)))
                  (adt-emit/plan @domain {})))))

;; -----------------------------------------------------------------------------
;; Enums
;; -----------------------------------------------------------------------------

(deftest an-enum-becomes-a-closed-nullary-adt
  (let [p (plan-for enum-id)
        w (get-in @domain [:types enum-id :wire :proto])]
    (testing "the plan is an enum plan named from the package and the type"
      (is (= :enum (:kind p)))
      (is (= "HiveDomainTestV1AllocationOutcomeKind" (:name p)))
      (is (= 'HiveDomainTestV1AllocationOutcomeKind (:adt-symbol p)))
      (is (= :HiveDomainTestV1AllocationOutcomeKind (:type-kw p))))
    (testing "the zero sentinel is wire-only, never a domain variant"
      (is (= {:unspecified 0} (:sentinels w)))
      (is (= 9 (count (:variants p))))
      (is (not (contains? (set (map :arm (:variants p))) :unspecified))))
    (testing "every non-sentinel value is a variant, in number order"
      (is (= [1 2 3 4 5 6 7 8 9] (mapv :number (:variants p))))
      (is (= [:applied :not-found :duplicate :non-positive :exceeds-comprovante
              :exceeds-parcela :batch-applied :repeated-in-batch :empty-batch]
             (mapv :arm (:variants p)))))
    (testing "the numeric alias canonicalizes: it is not a second variant"
      (is (= {:applied 1 :batch-applied 7 :duplicate 3 :empty-batch 9
              :exceeds-comprovante 5 :exceeds-parcela 6 :non-positive 4
              :not-found 2 :prepared 1 :repeated-in-batch 8}
             (:values w))
          "the raw wire table keeps every spelling, alias included")
      (is (= [:prepared] (get-in w [:aliases :applied :keys]))
          "the alias is recorded as wire metadata beside the canonical value")
      (is (not (contains? (set (map :arm (:variants p))) :prepared))
          "and the alias is never a domain variant"))
    (testing "variant keywords are qualified by package and type"
      (is (every? #(= "hive.domain.test.v1.allocation-outcome-kind" (namespace %))
                  (map :variant (:variants p))))
      (is (= :hive.domain.test.v1.allocation-outcome-kind/applied
             (:variant (first (filter #(= 1 (:number %)) (:variants p)))))))))

(deftest a-meaningful-zero-is-a-domain-value-not-a-sentinel
  (let [p (first (filter #(= :hive.domain.test.v1/code (:type-id %))
                         (adt-emit/plan @zero-domain {})))]
    (testing "a zero value whose name is not _UNSPECIFIED stays a variant"
      (is (= [:ok :fail] (mapv :arm (:variants p))))
      (is (= [0 1] (mapv :number (:variants p)))))
    (testing "the sum agrees with the product view, which keeps :ok"
      (is (= [:enum :ok :fail]
             (get-in @zero-domain [:types :hive.domain.test.v1/code :schema]))))
    (testing "zero decodes to the business variant and round-trips"
      (let [adt (adt-emit/wire->adt @zero-domain p 0)]
        (is (= :hive.domain.test.v1.code/ok (:adt/variant adt)))
        (is (= 0 (adt-emit/adt->wire @zero-domain p adt)))))
    (testing "an enum arm takes a keyword predicate, beside a scalar arm"
      (let [pick (first (filter #(and (= :hive.domain.test.v1/zeroed (:type-id %))
                                      (= :pick (:group %)))
                                (adt-emit/plan @zero-domain {})))]
        (is (= [:alt :name] (mapv :arm (:variants pick))))
        (is (= ['keyword? 'string?] (mapv :pred (:variants pick))))))))

(deftest an-enum-that-is-only-a-sentinel-is-refused
  (testing "a lone _UNSPECIFIED enum has no variant, so planning refuses it by name"
    (is (thrown? clojure.lang.ExceptionInfo (adt-emit/plan @lone-domain {}))))
  (testing "and the refusal names the qualified type"
    (is (= {:error :hive-domain.emit.adt/empty-enum
            :type-id :hive.domain.test.v1/lone
            :proto-name "hive.domain.test.v1.Lone"}
           (try (adt-emit/plan @lone-domain {})
                (catch clojure.lang.ExceptionInfo e
                  (select-keys (ex-data e) [:error :type-id :proto-name])))))))

(def ^:private aliased-zero-domain
  "The aliased-zero fixture: number 0 carries BOTH an `_UNSPECIFIED` spelling
   and a business spelling as a numeric alias, in both declaration orders."
  (delay (:domain (proto/transpile!
                   (assoc (adt-config (temp-project))
                          :files ["hive/domain/test/v1/aliased_zero.proto"]
                          :namespace 'hive-domain.generated.aliased-zero
                          :domain-id :hive.domain.test/aliased-zero)))))

(deftest an-aliased-zero-keeps-the-business-value-in-both-declaration-orders
  (let [d @aliased-zero-domain
        plan-of (fn [id] (first (filter #(= id (:type-id %)) (adt-emit/plan d {}))))]
    (doseq [[label id] [["sentinel declared first" :hive.domain.test.v1/salert]
                        ["business value declared first" :hive.domain.test.v1/salert-b]]]
      (testing label
        (let [p (plan-of id)
              product (get-in d [:types id :schema])
              w (get-in d [:types id :wire :proto])]
          (testing "the product view keeps the business zero"
            (is (= [:enum :ok :fail] product))
            (is (= {:ok 0 :fail 1} (:values w))
                ":values keeps EVERY spelling, the sentinel included"))
          (testing "the ADT variant set EQUALS the product :enum, not a subset"
            (is (= (vec (rest product)) (mapv :arm (:variants p))))
            (is (= [0 1] (mapv :number (:variants p))))
            (is (not (contains? (set (map :arm (:variants p))) :unspecified))
                "the sentinel is wire-only and never a variant"))
          (testing "wire 0 round-trips to the BUSINESS value, not to nil"
            (let [adt (adt-emit/wire->adt d p 0)]
              (is (some? adt) "0 must not decode to nil: that is the silent loss")
              (is (= :ok (keyword (name (:adt/variant adt)))))
              (is (= 0 (adt-emit/adt->wire d p adt))))))))
    (testing "the two declaration orders agree with each other"
      (is (= (mapv :number (:variants (plan-of :hive.domain.test.v1/salert)))
             (mapv :number (:variants (plan-of :hive.domain.test.v1/salert-b))))))))

;; -----------------------------------------------------------------------------
;; Real oneofs
;; -----------------------------------------------------------------------------

(deftest a-four-arm-oneof-becomes-a-closed-adt
  (let [p (plan-for invariante-id :corpo)
        w (get-in @domain [:types invariante-id :wire :proto])]
    (testing "the plan is a oneof plan named from package, type and group"
      (is (= :oneof (:kind p)))
      (is (= "HiveDomainTestV1InvarianteCorpo" (:name p)))
      (is (= :corpo (:group p)))
      (is (= :hive.domain.test.v1/invariante (:type-id p))))
    (testing "one arm per field, in DECLARATION order"
      (is (= [:conservada :simetria :vedacao :obrigacao] (get-in w [:oneofs :corpo])))
      (is (= [:conservada :simetria :vedacao :obrigacao] (mapv :arm (:variants p))))
      (is (= [5 6 7 8] (mapv :number (:variants p)))))
    (testing "each arm carries the payload predicate its wire kind implies"
      (is (= ['map? 'map? 'map? 'map?] (mapv :pred (:variants p)))))
    (testing "arm keywords are qualified by package, type and group"
      (is (= [:hive.domain.test.v1.invariante.corpo/conservada
              :hive.domain.test.v1.invariante.corpo/simetria
              :hive.domain.test.v1.invariante.corpo/vedacao
              :hive.domain.test.v1.invariante.corpo/obrigacao]
             (mapv :variant (:variants p)))))
    (testing "a second, independent group is its own sum, never flattened"
      (let [o (plan-for invariante-id :origem)]
        (is (= :oneof (:kind o)))
        (is (= "HiveDomainTestV1InvarianteOrigem" (:name o)))
        (is (= [:norma :citacao] (mapv :arm (:variants o))))
        (is (= ['string? 'int?] (mapv :pred (:variants o))))
        (is (= [:hive.domain.test.v1.invariante.origem/norma
                :hive.domain.test.v1.invariante.origem/citacao]
               (mapv :variant (:variants o))))))))

(deftest messages-stay-products
  (let [plans (adt-emit/plan @domain {})]
    (testing "a message with no real oneof yields no sum"
      (is (not-any? #(= :hive.domain.test.v1/allocation (:type-id %)) plans))
      (is (not-any? #(= :hive.domain.test.v1/documento (:type-id %)) plans))
      (is (not-any? #(= :hive.domain.test.v1/conservada (:type-id %)) plans))
      (is (not-any? #(= :hive.domain.test.v1/simetria (:type-id %)) plans)))
    (testing "a nested oneof carries the OUTER type name as well"
      (let [p (plan-for anexo-id :formato)]
        (is (= "HiveDomainTestV1DocumentoAnexoFormato" (:name p)))
        (is (= [:texto :binario] (mapv :arm (:variants p))))
        (is (= ['string? 'any?] (mapv :pred (:variants p))))))
    (testing "exactly the enums and the real oneofs are emitted, 4 in all"
      (is (= #{:hive.domain.test.v1/allocation-outcome-kind
               :hive.domain.test.v1/invariante
               :hive.domain.test.v1/documento-anexo}
             (set (map :type-id plans))))
      (is (= 4 (count plans))))))

;; -----------------------------------------------------------------------------
;; Determinism
;; -----------------------------------------------------------------------------

(deftest emission-is-deterministic
  (let [a (adt-emit/emit-ns-source @domain {:namespace 'hive-domain.det.a})
        b (adt-emit/emit-ns-source @domain {:namespace 'hive-domain.det.a})]
    (is (= a b) "the same domain renders byte-identical source")
    (is (= (adt-emit/plan @domain {}) (adt-emit/plan @domain {})))
    (is (= (adt-emit/domain->adt-forms @domain {})
           (adt-emit/domain->adt-forms @domain {})))
    (testing "the emitted namespace requires hive-dsl.adt"
      (is (str/includes? a "hive-dsl.adt"))
      (is (str/includes? a "defadt")))))

;; -----------------------------------------------------------------------------
;; wire <-> adt
;; -----------------------------------------------------------------------------

(deftest round-trip-identity-for-every-enum-value
  (let [p (plan-for enum-id)]
    (doseq [v (:variants p)]
      (testing (str "enum " (:arm v))
        (let [adt (adt-emit/wire->adt @domain p (:number v))]
          (is (= (:type-kw p) (:adt/type adt)))
          (is (= (:variant v) (:adt/variant adt)))
          (is (= (:number v) (adt-emit/adt->wire @domain p adt))))))
    (testing "the sentinel decodes to nothing, never a business variant"
      (is (nil? (adt-emit/wire->adt @domain p 0))))))

(deftest round-trip-identity-for-every-oneof-arm
  (doseq [[type-id group] [[invariante-id :corpo] [invariante-id :origem]
                           [anexo-id :formato]]]
    (let [p (plan-for type-id group)]
      (doseq [v (:variants p)]
        (testing (str (name group) " arm " (:arm v))
          (let [payload (if (= 'map? (:pred v)) {:sample "x"} "scalar")
                adt {:adt/type (:type-kw p) :adt/variant (:variant v) :value payload}
                wire (adt-emit/adt->wire @domain p adt)]
            (is (= {(:arm v) payload} wire))
            (is (= adt (adt-emit/wire->adt @domain p wire)))))))))

(deftest a-well-known-type-arm-takes-its-domain-predicate
  (let [p (first (filter #(and (= :hive.domain.test.v1/wire-envelope (:type-id %))
                               (= :when (:group %)))
                         (adt-emit/plan @wire-domain {})))]
    (testing "the Timestamp arm is a string, not a map, matching the product view"
      (is (= [:scheduled-at :epoch-millis] (mapv :arm (:variants p))))
      (is (= ['string? 'int?] (mapv :pred (:variants p)))))
    (testing "the product view maps the same WKT field to :string"
      (let [schema (get-in @wire-domain [:types :hive.domain.test.v1/wire-envelope
                                         :schema])]
        (is (= [:scheduled-at {:optional true} :string]
               (some #(when (= :scheduled-at (first %)) %) (drop 2 schema))))))
    (testing "the emitted predicate ACCEPTS the domain value (apply it, do not
              assert that a string literal is a string -- that tautology passes
              even if the Timestamp arm emitted map?)"
      (let [pred-fn (eval (-> p :variants first :pred))]
        (is (pred-fn "2026-01-01T00:00:00Z"))
        (is (not (pred-fn {:seconds 0}))
            "and rejects the shape a map? arm would have accepted")))))


(defn- single-arm-domain
  "A one-message domain whose oneof `:g` has a single arm `:a`, built from a
   field map so a test can plant an unsupported kind or type name."
  [field]
  {:types (sorted-map
           :pkg/thing
           {:wire {:proto
                   {:kind :message :package "pkg" :name "pkg.Thing"
                    :oneofs {:g [:a]} :oneof-names {:g "g"}
                    :fields-by-number
                    (sorted-map 1 (merge {:key :a :group :g :presence :oneof
                                          :label :optional :ref nil :type-name nil}
                                         field))}}})})

(deftest an-unsupported-oneof-arm-kind-fails-generation
  (testing "an unrecognised scalar kind is named, not silently degraded to any?"
    (is (= :hive-domain.emit.adt/unsupported-arm-kind
           (try (adt-emit/domain->adt-forms
                 (single-arm-domain {:kind :group}) {})
                (catch clojure.lang.ExceptionInfo e (:error (ex-data e)))))))
  (testing "a well-known type outside the table is named too"
    (is (= :hive-domain.emit.adt/unsupported-wkt
           (try (adt-emit/domain->adt-forms
                 (single-arm-domain {:kind :message
                                     :type-name "google.protobuf.Unknown"})
                 {})
                (catch clojure.lang.ExceptionInfo e (:error (ex-data e))))))))

(deftest a-two-arm-wire-map-is-refused
  (let [p (first (filter #(and (= :hive.domain.test.v1/wire-envelope (:type-id %))
                               (= :target (:group %)))
                         (adt-emit/plan @wire-domain {})))]
    (testing "exactly one arm key decodes"
      (is (= {:adt/type :HiveDomainTestV1WireEnvelopeTarget
              :adt/variant :hive.domain.test.v1.wire-envelope.target/chat-id
              :value "a"}
             (adt-emit/wire->adt @wire-domain p {:chat-id "a"}))))
    (testing "two arms are refused rather than decoded by hash order"
      (is (nil? (adt-emit/wire->adt @wire-domain p {:chat-id "a" :seq 3}))))
    (testing "an arm plus an unrelated key is not a wire shape"
      (is (nil? (adt-emit/wire->adt @wire-domain p {:chat-id "a" :other 1}))))
    (testing "a qualified VARIANT keyword is not a wire arm key"
      (is (nil? (adt-emit/wire->adt
                 @wire-domain p
                 {:hive.domain.test.v1.wire-envelope.target/seq 3}))))
    (testing "an empty map or an unknown arm key decodes to nothing"
      (is (nil? (adt-emit/wire->adt @wire-domain p {})))
      (is (nil? (adt-emit/wire->adt @wire-domain p {:nope 1}))))))

(deftest wire-decode-is-total-over-its-input
  (let [enum-p (first (filter #(= :hive.domain.test.v1/salert (:type-id %))
                              (adt-emit/plan @aliased-zero-domain {})))
        oneof-p (first (filter #(and (= :hive.domain.test.v1/wire-envelope (:type-id %))
                                     (= :target (:group %)))
                               (adt-emit/plan @wire-domain {})))]
    (testing "a malformed wire value answers nil on BOTH plan kinds, never throws"
      (doseq [bad ["ab" 42 [:a] #{:a} nil 'sym :kw]]
        (is (nil? (adt-emit/wire->adt @aliased-zero-domain enum-p bad))
            (str "enum plan, input " (pr-str bad)))
        (is (nil? (adt-emit/wire->adt @wire-domain oneof-p bad))
            (str "oneof plan, input " (pr-str bad)))))
    (testing "a plan from ANOTHER domain is refused, not silently decoded"
      (is (= :hive-domain.emit.adt/unknown-type
             (try (adt-emit/wire->adt @wire-domain enum-p 0)
                  (catch clojure.lang.ExceptionInfo e
                    (:error (ex-data e)))))))))

;; -----------------------------------------------------------------------------
;; The generated source actually loads
;; -----------------------------------------------------------------------------

(deftest the-generated-source-evals-with-hive-dsl
  (let [forms (adt-emit/domain->adt-forms @domain {})
        ns (create-ns 'hive-domain.emit-adt-test.eval-target)]
    (is (seq forms))
    (binding [*ns* ns]
      (clojure.core/refer 'clojure.core)
      (require 'hive-dsl.adt)
      (alias 'adt 'hive-dsl.adt)
      (doseq [form forms] (eval form)))
    (testing "the enum constructor, predicate and coercer are live"
      (let [ctor (ns-resolve ns 'hive-domain-test-v1-allocation-outcome-kind)
            pred (ns-resolve ns 'hive-domain-test-v1-allocation-outcome-kind?)
            coerce (ns-resolve ns '->hive-domain-test-v1-allocation-outcome-kind)
            applied :hive.domain.test.v1.allocation-outcome-kind/applied]
        (is (= :HiveDomainTestV1AllocationOutcomeKind (:adt/type (ctor applied))))
        (is (pred (ctor applied)))
        (is (nil? (coerce :hive.domain.test.v1.allocation-outcome-kind/unspecified))
            "the sentinel is not a variant, so coercion refuses it")))
    (testing "a oneof arm constructs with its payload"
      (let [ctor (ns-resolve ns 'hive-domain-test-v1-invariante-corpo)
            v (ctor :hive.domain.test.v1.invariante.corpo/conservada
                    {:value {:quantidade "3"}})]
        (is (= :hive.domain.test.v1.invariante.corpo/conservada (:adt/variant v)))
        (is (= {:quantidade "3"} (:value v)))))
    (testing "the emitted malli multi schema is present and EDN-safe"
      (let [schema (var-get (ns-resolve ns 'HiveDomainTestV1InvarianteCorpoMalli))]
        (is (vector? schema))
        (is (= :adt/variant (get-in schema [1 :dispatch])))
        (is (= 4 (count (drop 2 schema))))))))

(deftest the-rendered-source-loads-as-written
  (let [target 'hive-domain.emit-adt-test.rendered
        source (adt-emit/emit-ns-source @domain {:namespace target})]
    (testing "the emitted namespace's :require names hive-dsl.adt"
      (is (str/includes? source "(:require [hive-dsl.adt :as adt])")))
    (testing "load-string of the RENDERED text exercises the ns header and :require,
              not just the forms"
      (load-string source)
      (is (some? (ns-resolve target 'hive-domain-test-v1-allocation-outcome-kind)))
      (is (some? (ns-resolve target 'HiveDomainTestV1InvarianteCorpoMalli))))))

(deftest the-wire-fixture-from-12-also-emits
  (let [plans (adt-emit/plan @wire-domain {})
        by (fn [id g] (first (filter #(and (= id (:type-id %)) (= g (:group %))) plans)))]
    (testing "the two enums and the three real oneofs are emitted, the optional is not"
      (is (= #{:hive.domain.test.v1/wire-status :hive.domain.test.v1/wire-body-flavor
               :hive.domain.test.v1/wire-envelope}
             (set (map :type-id plans))))
      (is (= 5 (count plans))
          "five sums: two enums and three REAL oneofs -- a sixth would mean the
           synthetic oneof behind `optional string note` became a sum")
      (is (not-any? #(= [:note] (mapv :arm (:variants %))) plans)
          "and no group's arms are exactly [:note], the synthetic oneof's only
           member. Asserting on a KEY that is never constructed (:_note -- the
           synthetic group is keyed :-note) could not fail."))
    (testing "the enum drops its zero sentinel and keeps the canonical alias"
      (let [e (first (filter #(= :hive.domain.test.v1/wire-status (:type-id %)) plans))]
        (is (= [:ready :done] (mapv :arm (:variants e))))
        (is (= [1 2] (mapv :number (:variants e))))))
    (testing "a nested enum is emitted too"
      (let [e (first (filter #(= :hive.domain.test.v1/wire-body-flavor (:type-id %)) plans))]
        (is (= [:salty] (mapv :arm (:variants e))))))
    (testing "the message arms resolve to the referenced product"
      (let [p (by :hive.domain.test.v1/wire-envelope :target)]
        (is (= [:chat-id :seq :body] (mapv :arm (:variants p))))
        (is (= ['string? 'int? 'map?] (mapv :pred (:variants p))))))
    (testing "the :when group's WKT arm takes the product view's predicate"
      (let [p (by :hive.domain.test.v1/wire-envelope :when)]
        (is (= [:scheduled-at :epoch-millis] (mapv :arm (:variants p))))
        (is (= ['string? 'int?] (mapv :pred (:variants p))))))))

;; -----------------------------------------------------------------------------
;; Collision safety
;; -----------------------------------------------------------------------------

(defn- oneof-domain
  "A one-message domain whose message `full` has a oneof `:baz` with one arm."
  [full]
  {:wire {:proto
          {:kind :message :package "pkg" :name full
           :oneofs {:baz [:baz]}
           :oneof-names {:baz "baz"}
           :fields-by-number
           (sorted-map 1 {:key :baz :kind :string :group :baz
                          :presence :oneof :label :optional
                          :ref nil :type-name nil})}}})

(deftest a-derived-name-collision-throws
  (testing "two PascalCase names that collapse to one derived symbol collide"
    (let [collide {:types (sorted-map :pkg/foo-bar (oneof-domain "pkg.Foo.Bar")
                                      :pkg/foobar  (oneof-domain "pkg.FooBar"))}]
      (is (thrown? clojure.lang.ExceptionInfo
                   (adt-emit/domain->adt-forms collide {})))))
  (testing "the derived names differ, but the KEBAB constructor collides (acronym vs word)"
    (let [collide {:types (sorted-map :pkg/http-mode-upper (oneof-domain "pkg.HTTPMode")
                                      :pkg/http-mode-lower (oneof-domain "pkg.HttpMode"))}
          pascal (var-get #'hive-domain.emit.adt/pascal-case)
          names (mapv (fn [g] (pascal (str "pkg." g "Baz")))
                      ["HTTPMode" "HttpMode"])]
      (is (= ["PkgHTTPModeBaz" "PkgHttpModeBaz"] names)
          "the PascalCase names differ, which the old check alone would pass")
      (is (thrown? clojure.lang.ExceptionInfo
                   (adt-emit/domain->adt-forms collide {})))))
  (testing "genuinely distinct names still plan"
    (is (= 2 (count (adt-emit/domain->adt-forms
                     {:types (sorted-map :pkg/http-mode (oneof-domain "pkg.HTTPMode")
                                         :pkg/other (oneof-domain "pkg.Other"))}
                     {}))))))

(deftest the-derived-symbol-set-agrees-with-hive-dsl
  (testing "the kebab rule is hive-dsl.adt/camel->kebab, so the collision check
            compares the symbols defadt really defines"
    (let [hive-kebab (var-get #'hive-dsl.adt/camel->kebab)
          ours (var-get #'hive-domain.emit.adt/kebab-case)]
      (doseq [n ["EventType" "HTTPRequest" "RvV1HTTPMode" "RvV1HttpMode"
                 "Foo2Bar" "ABC" "A1B2" "HiveDomainTestV1Outcome" "PkgLone"]]
        (is (= (hive-kebab n) (ours n)) (str "kebab of " n)))))
  (testing "the check covers every symbol defadt derives, not just the type var"
    (let [derived (var-get #'hive-domain.emit.adt/derived-symbols)
          plan {:name "FooBar"}]
      (is (= '[FooBar foo-bar? ->foo-bar FooBarMalli] (derived plan))))))

;; -----------------------------------------------------------------------------
;; The workspace opt-in
;; -----------------------------------------------------------------------------

(defn- fake-spec [id]
  {:domain/id id :domain/version "0.1.0"
   :types {:pkg/kind {:schema [:enum :pkg/a :pkg/b]
                      :wire {:proto {:kind :enum :package "pkg" :name "pkg.Kind"
                                     :values {:a 1 :b 2}
                                     :sentinels {:unspecified 0}}}}
           :pkg/thing {:schema [:map {:closed true}]
                       :wire {:proto {:kind :message :package "pkg" :name "pkg.Thing"
                                      :oneofs {:g [:a]}
                                      :oneof-names {:g "g"}
                                      :fields-by-number
                                      (sorted-map 1 {:key :a :kind :string :group :g
                                                     :presence :oneof :label :optional
                                                     :ref nil :type-name nil})}}}}
   :operations {} :laws {} :machines {}})

(defn- write-module!
  "A generated module on disk: domain-gen.edn, VERSION, and an emitted spec."
  [root module-name extra-config]
  (let [dir (io/file root "modules" module-name)
        config (io/file dir "domain-gen.edn")
        spec-file (io/file dir "src-generated" "tiny" "generated"
                           (str module-name ".cljc"))]
    (io/make-parents config)
    (spit config (str "{:project-dir \".\"\n"
                      " :namespace tiny.generated." module-name "\n"
                      " :output-dir \"src-generated\"\n"
                      extra-config
                      " :domain-version \"0.0.1\"}\n"))
    (spit (io/file dir "VERSION") "0.0.1\n")
    (io/make-parents spec-file)
    (spit spec-file (str "(ns tiny.generated." module-name ")\n\n"
                         "(def spec\n  " (pr-str (fake-spec (keyword module-name "v1"))) ")\n"))
    dir))

(deftest adt-emission-is-byte-stable-across-two-roots
  (let [root-a (.toFile (java.nio.file.Files/createTempDirectory
                         "hive-domain-adt-root-a"
                         (make-array java.nio.file.attribute.FileAttribute 0)))
        root-b (.toFile (java.nio.file.Files/createTempDirectory
                         "hive-domain-adt-root-b"
                         (make-array java.nio.file.attribute.FileAttribute 0)))]
    (write-module! root-a "beta" " :adt {}\n")
    (write-module! root-b "beta" " :adt {}\n")
    (let [file-a (:output-file (first (:results (workspace-run root-a ["adt"]))))
          file-b (:output-file (first (:results (workspace-run root-b ["adt"]))))]
      (testing "regenerating the same module into two fresh roots is byte-identical"
        (is (str/includes? (slurp file-a) "defadt"))
        (is (= (slurp file-a) (slurp file-b)))))))

(deftest adt-emission-is-opt-in-when-sweeping
  (let [root (.toFile (java.nio.file.Files/createTempDirectory
                       "hive-domain-adt-workspace"
                       (make-array java.nio.file.attribute.FileAttribute 0)))]
    (write-module! root "alpha" "")
    (write-module! root "beta" " :adt {}\n")
    (testing "a sweep skips modules that do not declare :adt"
      (is (= ["beta"] (mapv :module (:results (workspace-run root ["adt"]))))))
    (testing "the emitted namespace is a sibling of the spec, under the output dir"
      (let [{:keys [namespace output-file]} (first (:results (workspace-run root ["adt"])))]
        (is (= 'tiny.generated.beta.adt namespace))
        (is (.isFile (io/file output-file)))
        (is (str/includes? (slurp output-file) "defadt"))))
    (testing "naming a module emits unconditionally, even when it does not declare :adt"
      (is (= 1 (count (:results (workspace-run root ["adt" "alpha"])))))
      (is (= ["alpha"] (mapv :module (:results (workspace-run root ["adt" "alpha"]))))))
    (testing "the emitted file is inside a generated path, so the drift gate covers it"
      (let [modules (module/discover root)
            beta (first (filter #(= "beta" (:name %)) modules))
            paths (mapv str (module/generated-paths beta))
            adt-file (str (io/file "tiny" "generated" "beta" "adt.cljc"))]
        (is (some #(= % (str (module/output-dir beta))) paths)
            "the whole output dir is listed, which is what covers the ADT file")
        (is (not-any? #(str/ends-with? % adt-file) paths)
            "and the ADT file is NOT separately listed: it lives strictly inside
             the output dir, so an explicit entry would be unreachable dead
             weight that no drift check could distinguish")))))
