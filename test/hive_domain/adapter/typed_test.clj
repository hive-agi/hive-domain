(ns hive-domain.adapter.typed-test
  "Typed Clojure is a projection of the neutral type algebra, and gives the
   same form the `:typed-clojure` facet gives today.

   The point of the file is the equivalence: over every type of every Proto
   fixture the front end reads, each under each oneof policy,
   `(lower neutral-type)` is the facet's form for the same type, as it prints.

   Where the two differ, the facet is right and the adapter refuses: an
   `:opaque` type another adapter kept, whose form the algebra has no kind for.
   Those are named row by row, with both forms and the reason.

   Beside the equivalence: the projection row by row, what is refused and how,
   and that `lower` is total where nothing is opaque and `refusals` is empty
   there."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [clojure.test.check.generators :as gen]
            [hive-domain.adapter.malli :as malli]
            [hive-domain.adapter.typed :as typed]
            [hive-domain.core :as domain]
            [hive-domain.core.type :as t]
            [hive-domain.core.type-gen :as type-gen]
            [hive-domain.proto :as proto]
            [hive-test.properties :as properties])
  (:import [java.io File]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; --- the corpus -------------------------------------------------------------------

(def ^:private fixture-root (io/file "test/fixtures/proto"))

(def ^:private fixtures
  "Every Proto fixture that transpiles, by its path under the fixture root: the
   ones under `refused/` exist to be refused by the behaviour front end."
  (->> (file-seq fixture-root)
       (filter #(str/ends-with? (.getName ^File %) ".proto"))
       (map #(str (.relativize (.toPath ^File fixture-root) (.toPath ^File %))))
       (remove #(str/starts-with? % "refused/"))
       sort
       vec))

(def ^:private policies [:flatten :at-most-one :exactly-one])

(def ^:private spec-of
  "The DomainSpec of one fixture under one oneof policy."
  (memoize
   (fn [file policy]
     (:domain
      (proto/transpile!
       {:project-dir (.getAbsolutePath
                      (.toFile (Files/createTempDirectory
                                "hive-domain-adapter-typed-test"
                                (make-array FileAttribute 0))))
        :proto-paths [(.getCanonicalPath ^File fixture-root)
                      (.getCanonicalPath (io/file "proto"))]
        :files [file]
        :namespace 'hive-domain.generated.typed
        :output-dir "generated"
        :tooling? false
        :overrides {:aliases {:domain/cents [:int {:min 0}]}}
        :oneof-policy policy})))))

(def ^:private typed-of
  "`{type-id form}`: the `:typed-clojure` facet's form for every type of the
   fixture under the policy."
  (memoize
   (fn [file policy]
     (into {}
           (map (fn [[id definition]] [id (get-in definition [:typed-clojure :type])]))
           (:types (domain/compile-domain (spec-of file policy)
                                          {:facets [:typed-clojure]}))))))

(def ^:private neutral-of
  "`{type-id neutral-type}`: every type of the fixture raised from its Malli
   form, which is what the adapter must lower."
  (memoize
   (fn [file policy]
     (malli/types-of (spec-of file policy)))))

(defn- printable
  "`x` as it would be written out, so an order of keys counts."
  [x]
  (pr-str x))

;; --- the equivalence ---------------------------------------------------------------

(deftest the-corpus-is-every-fixture-that-transpiles
  (is (<= 14 (count fixtures)))
  (is (every? (set fixtures)
              ["behaviour/caixa.proto" "behaviour/parcela.proto"
               "hive/domain/test/v1/payment.proto"
               "hive/domain/test/v1/lone_arm.proto"
               "kiosk/market/v1/market.proto"])))

(def ^:private differences
  "The named exceptions: the three types the facet gives a form and this
   adapter refuses, each under each oneof policy, with the reason and the form
   the facet answers.

   What every one of them holds is an `:opaque` type tagged `:malli`: a form a
   Proto option or an override carried in as text, which the algebra has no
   kind for. The facet reads such a form through `hive-spi.schema.typed` and
   inlines it; this adapter keeps it verbatim and refuses, rather than answer a
   form it did not derive. The facet is right and is not changed here.

   The three, and why they are opaque rather than neutral:

     :outbound/reject-input  `:slots-released` is `[:enum 0 1]`, an enum of
                             integers, which `hive-domain.adapter.malli` keeps
                             whole rather than raise
     :hive.domain.test.v1/contract  `:id` is `:uuid`, `:amount-cents` carries
                             `{:doc \"centavos\"}` and `:note` `{:doc \"free
                             text\" :optional true}`; all three are proto
                             options, which the kind algebra has no row for
     :hive.domain.test.v1/lone-arm  under `:at-most-one` only, the whole message
                             form is kept: the one-arm group constrains
                             nothing, so the sampling cases a wide group brings
                             into the schema count it, and the conjunction no
                             longer reads back as a record"
  [{:file "behaviour/outbound.proto" :policy :flatten
    :type :outbound/reject-input
    :reason "`:slots-released` is `[:enum 0 1]`, kept whole as an `:opaque :malli`"
    :facet '(typed.clojure/HMap :mandatory
             {:next-status (typed.clojure/U (typed.clojure/Val :queued)
                                            (typed.clojure/Val :failed)),
              :slots-released (typed.clojure/U (typed.clojure/Val 0)
                                               (typed.clojure/Val 1))})}
   {:file "behaviour/outbound.proto" :policy :at-most-one
    :type :outbound/reject-input
    :reason "the same type: the oneof policy adds no syntax to it"
    :facet '(typed.clojure/HMap :mandatory
             {:next-status (typed.clojure/U (typed.clojure/Val :queued)
                                            (typed.clojure/Val :failed)),
              :slots-released (typed.clojure/U (typed.clojure/Val 0)
                                               (typed.clojure/Val 1))})}
   {:file "behaviour/outbound.proto" :policy :exactly-one
    :type :outbound/reject-input
    :reason "the same type again, and the policy still adds no syntax"
    :facet '(typed.clojure/HMap :mandatory
             {:next-status (typed.clojure/U (typed.clojure/Val :queued)
                                            (typed.clojure/Val :failed)),
              :slots-released (typed.clojure/U (typed.clojure/Val 0)
                                               (typed.clojure/Val 1))})}
   {:file "hive/domain/test/v1/annotated.proto" :policy :flatten
    :type :hive.domain.test.v1/contract
    :reason "`:uuid` and two proto option maps, each kept as an `:opaque :malli`"
    :facet '(typed.clojure/HMap :mandatory
             {:id typed.clojure/UUID, :amount-cents typed.clojure/AnyInteger,
              :plain typed.clojure/Str}
             :optional {:note typed.clojure/Str,
                        :tags (typed.clojure/Vec typed.clojure/Str)})}
   {:file "hive/domain/test/v1/annotated.proto" :policy :at-most-one
    :type :hive.domain.test.v1/contract
    :reason "the same type: the policy adds no syntax to it"
    :facet '(typed.clojure/HMap :mandatory
             {:id typed.clojure/UUID, :amount-cents typed.clojure/AnyInteger,
              :plain typed.clojure/Str}
             :optional {:note typed.clojure/Str,
                        :tags (typed.clojure/Vec typed.clojure/Str)})}
   {:file "hive/domain/test/v1/annotated.proto" :policy :exactly-one
    :type :hive.domain.test.v1/contract
    :reason "the same type again, and the policy still adds no syntax"
    :facet '(typed.clojure/HMap :mandatory
             {:id typed.clojure/UUID, :amount-cents typed.clojure/AnyInteger,
              :plain typed.clojure/Str}
             :optional {:note typed.clojure/Str,
                        :tags (typed.clojure/Vec typed.clojure/Str)})}
   {:file "hive/domain/test/v1/lone_arm.proto" :policy :at-most-one
    :type :hive.domain.test.v1/lone-arm
    :reason (str "the whole form is kept: the one-arm group constrains nothing, "
                 "so the wide group's sampling cases count it and the "
                 "conjunction no longer reads back as a record")
    :facet nil}])

(def ^:private exceptions
  "`[file policy type-id]` for each named exception."
  (mapv (juxt :file :policy :type) differences))

(def ^:private exception-set (set exceptions))

(def ^:private lossy
  "The named exceptions of the second kind: a type both sides project, to
   different forms, because the facet widens a shape it does not model.

   `validated.proto` puts `[:re ...]` on the `string_pattern` field of its
   `Twin` (a Proto `string.pattern` rule is refused, so `Validated` carries no
   pattern and agrees). `hive-domain.adapter.malli` raises a pattern
   to `{:kind :string :pattern ...}`, so the adapter lowers it to
   `typed.clojure/Str`, the row this file pins for a string with a pattern. The
   `:typed-clojure` facet reads the underlying `[:re ...]` form instead and has
   no row for it, so it answers `typed.clojure/Any`. The adapter's answer is the
   narrower and correct one; the facet is not changed here, and the divergence
   is named rather than hidden."
  (set (for [policy policies]
         ["hive/domain/test/v1/validated.proto" policy :hive.domain.test.v1/twin])))

(def ^:private named
  "Every row the equivalence does not expect to agree: the refusals and the
   lossy widenings."
  (into exception-set lossy))

(deftest lower-gives-the-facet-form-for-every-fixture-type
  (let [compared (for [file fixtures
                       policy policies
                       type-id (keys (neutral-of file policy))]
                   [file policy type-id])
        wrong (for [[file policy type-id] compared
                    :let [types (neutral-of file policy)
                          ours (try (typed/lower (get types type-id) types)
                                    (catch clojure.lang.ExceptionInfo error
                                      [:refused (:reason (ex-data error))]))
                          theirs (get (typed-of file policy) type-id)]
                    :when (not= (printable theirs) (printable ours))]
                [file policy type-id])
        agrees? (fn [[file policy type-id]]
                  (let [types (neutral-of file policy)]
                    (= (printable (get (typed-of file policy) type-id))
                       (printable (try (typed/lower (get types type-id) types)
                                       (catch clojure.lang.ExceptionInfo _ ::refused))))))]
    (testing "a substantial corpus, and every type of it compared"
      (is (<= 150 (count compared))))
    (testing "nothing is left over but the named exceptions"
      (is (= named (set wrong)) (pr-str (sort wrong))))
    (testing "and everything else agrees"
      (is (= (- (count compared) (count named))
             (count (filter agrees? compared)))))))

(deftest an-exception-is-an-opaque-of-another-adapter
  (doseq [{:keys [file policy type reason facet]} differences]
    (testing (str file " " policy " " type " — " reason)
      (let [neutral (get (neutral-of file policy) type)
            types (neutral-of file policy)]
        (is (seq (t/opaque-parts neutral)) "the type keeps a foreign form")
        (is (thrown? clojure.lang.ExceptionInfo (typed/lower neutral types)))
        (testing "every one of them is reported, with its path, not thrown"
          (is (= (count (t/opaque-parts neutral)) (count (typed/refusals neutral))))
          (is (every? :path (typed/refusals neutral))))
        (when facet
          (testing "and the facet's own form is the one named here"
            (is (= (printable facet) (printable (get (typed-of file policy) type))))))))))

;; --- the projection, row by row ------------------------------------------------------

(def ^:private rows
  "`[neutral-type form]`: the form the facet writes for the type."
  [[(t/any) 'typed.clojure/Any]
   [(t/bool) 'typed.clojure/Bool]
   [(t/float) (list 'typed.clojure/U 'typed.clojure/AnyInteger 'Double)]
   [(t/bytes) 'typed.clojure/Any]
   [(t/int) 'typed.clojure/AnyInteger]
   [(t/int {:min 0 :max 9}) 'typed.clojure/AnyInteger]
   [(t/string) 'typed.clojure/Str]
   [(t/string {:min 1 :max 280 :pattern "^[a-z]+$"}) 'typed.clojure/Str]
   [(t/enum [:pendente :pago])
    (list 'typed.clojure/U (list 'typed.clojure/Val :pendente)
          (list 'typed.clojure/Val :pago))]
   [(t/list (t/string)) (list 'typed.clojure/Vec 'typed.clojure/Str)]
   [(t/map (t/string) (t/int)) (list 'typed.clojure/Map 'typed.clojure/Str
                                     'typed.clojure/AnyInteger)]
   [(t/record []) (list 'typed.clojure/HMap)]
   [(t/record [] {:closed false}) (list 'typed.clojure/HMap)]
   [(t/record [(t/field :id (t/string)) (t/field :note (t/string) :optional)])
    (list 'typed.clojure/HMap :mandatory {:id 'typed.clojure/Str}
          :optional {:note 'typed.clojure/Str})]
   [(t/record [(t/field :amount (t/int) :required (t/opaque :typed {:doc "x"}))])
    (list 'typed.clojure/HMap :mandatory {:amount 'typed.clojure/AnyInteger})]
   [(t/opaque :typed [:maybe :int]) [:maybe :int]]])

(deftest each-kind-has-its-typed-clojure-form
  (doseq [[type form] rows]
    (testing (pr-str type)
      (is (= (printable form) (printable (typed/lower type)))))))

(deftest dropping-what-typed-clojure-cannot-check-is-not-a-refusal
  (doseq [type [(t/int {:min 0 :max 9})
                (t/string {:min 1 :max 4 :pattern "^a$"})
                (t/record [] {:closed false})]]
    (testing (pr-str type)
      (is (= [] (typed/refusals type))))))

(deftest a-ref-becomes-what-it-names
  (testing "the type, inlined, and the alias symbol when no type is given"
    (is (= 'typed.clojure/Str (typed/lower (t/ref :pay.v1/card) {:pay.v1/card (t/string)})))
    (is (= 'pay.v1/Card (typed/lower (t/ref :pay.v1/card))))
    (is (= 'pay.v1/Card (typed/lower (t/ref :pay.v1/card) {}))))
  (testing "nested, and under a field"
    (is (= (list 'typed.clojure/Vec 'typed.clojure/Str)
           (typed/lower (t/list (t/ref :pay.v1/card)) {:pay.v1/card (t/string)})))))

;; --- sums ----------------------------------------------------------------------------

(defn- choice
  "A record of a required `:id` and optional integer `arms`, held to `sums`."
  [arms sums]
  (t/record (into [(t/field :id (t/string))]
                  (map #(t/field % (t/int) :optional))
                  arms)
            {:sums sums}))

(deftest a-held-sum-under-the-sampling-floor-carries-cases
  (testing "ten arms held to exactly one admit 10 of 1024 samples"
    (let [wide (mapv #(keyword (str "w" %)) (range 10))
          form (typed/lower (choice wide [(t/sum wide :required)]))]
      (is (= 'typed.clojure/U (first form)))
      (is (= 12 (count form)) "the disjunction, the base record, one case per arm")
      (testing "the base record leaves every arm optional"
        (is (= (typed/lower (choice wide [])) (second form))))
      (testing "a case requires the arm it picks and drops the others"
        (is (= (list 'typed.clojure/HMap
                     :mandatory {:id 'typed.clojure/Str, :w0 'typed.clojure/AnyInteger})
               (nth form 2))))))
  (testing "one arm required is one selection of two samples: no case, so no
            disjunction, and the sum constrains nothing"
    (is (= (list 'typed.clojure/HMap :mandatory {:id 'typed.clojure/Str}
                 :optional {:a 'typed.clojure/AnyInteger})
           (typed/lower (t/record [(t/field :id (t/string))
                                   (t/field :a (t/int) :optional)]
                                  {:sums [(t/sum [:a] :required)]})))))
  (testing "several sums take a selection each, the widest arm count deciding
            how many cases there are"
    (let [arms (mapv #(keyword (str "s" %)) (range 9))
          form (typed/lower (choice (conj arms :one)
                                    [(t/sum [:one :s0] :required)
                                     (t/sum (subvec arms 1) :required)]))]
      (is (= 'typed.clojure/U (first form)))
      (is (= 10 (count form))
          "2 x 8 of 2^10 samples: the base record and 8 cases, never 2 x 8"))))

(deftest a-sum-above-the-sampling-floor-keeps-only-its-fields
  (testing "at most one of three admits 4 of 8 samples: the constraint is dropped"
    (is (= (typed/lower (choice [:a :b :c] []))
           (typed/lower (choice [:a :b :c] [(t/sum [:a :b :c] :optional)]))))
    (is (= (list 'typed.clojure/HMap :mandatory {:id 'typed.clojure/Str}
                 :optional {:a 'typed.clojure/AnyInteger, :b 'typed.clojure/AnyInteger,
                            :c 'typed.clojure/AnyInteger})
           (typed/lower (choice [:a :b :c] [(t/sum [:a :b :c] :optional)]))))))

(deftest an-arm-of-a-sum-is-an-optional-field
  (testing "even when the sum says exactly one, as the algebra requires"
    (is (= (list 'typed.clojure/HMap :mandatory {:id 'typed.clojure/Str}
                 :optional {:a 'typed.clojure/AnyInteger})
           (typed/lower (t/record [(t/field :id (t/string))
                                   (t/field :a (t/int) :optional)]
                                  {:sums [(t/sum [:a] :required)]}))))))

;; --- refusals -------------------------------------------------------------------------

(defn- refusal
  "The ex-data of what `f` throws, or nil."
  [f]
  (try (f) nil (catch clojure.lang.ExceptionInfo e (ex-data e))))

(deftest lower-refuses-what-it-cannot-project
  (testing "a value that is not a neutral type, with the path that says why"
    (is (= {:error :hive-domain.adapter.typed/not-a-type
            :explain {:path [:fields 0 :type :min] :reason :not-an-integer :value "0"}}
           (refusal #(typed/lower (t/record [(t/field :n (t/int {:min "0"}))])))))
    (is (= :hive-domain.adapter.typed/not-a-type
           (:error (refusal #(typed/lower [:map {:closed true}]))))))
  (testing "a form another adapter kept, as a type or on a field"
    (let [foreign (t/opaque :malli [:maybe :int])]
      (is (= {:error :hive-domain.adapter.typed/cannot-lower
              :reason :cannot-lower
              :kind :opaque
              :adapter :typed
              :path []
              :type foreign}
             (refusal #(typed/lower foreign))))
      (is (= [:fields 0 :type]
             (:path (refusal #(typed/lower
                               (t/record [(t/field :raw foreign)]))))))))
  (testing "a reference cycle, which the facet cannot resolve either"
    (is (= :cycle (:reason (refusal #(typed/lower (t/ref :a/node) {:a/node (t/list (t/ref :a/node))})))))))

(deftest refusals-names-every-foreign-part-with-its-path
  (is (= [{:path [] :reason :not-a-type}] (typed/refusals [:map])))
  (is (= [{:path [:element] :reason :cannot-lower}]
         (typed/refusals (t/list (t/opaque :malli :uuid)))))
  (is (= [{:path [:fields 1 :type] :reason :cannot-lower}]
         (typed/refusals (t/record [(t/field :a (t/string))
                                    (t/field :b (t/opaque :malli :uuid))]))))
  (is (= [{:path [:fields 0 :opaque] :reason :cannot-lower}]
         (typed/refusals (t/record [(t/field :b (t/string) :required
                                              (t/opaque :malli {:doc "x"}))]))))
  (testing "a kept form of this adapter is not refused"
    (is (= [] (typed/refusals (t/opaque :typed [:maybe :int])))))
  (testing "a nested record's field, at its full path"
    (is (= [{:path [:value :fields 0 :type] :reason :cannot-lower}]
           (typed/refusals (t/map (t/string)
                                  (t/record [(t/field :a (t/opaque :malli :uuid))])))))))

;; --- properties ---------------------------------------------------------------------

(defn- kinds-in
  "Every `:kind` of `type`, its own included."
  [type]
  (into #{} (keep :kind) (filter map? (tree-seq coll? seq type))))

(def ^:private gen-plain
  "A generated neutral type holding no `:any` and no `:opaque`."
  (gen/such-that #(not-any? #{:any :opaque} (kinds-in %)) type-gen/gen-type 200))

;; `lower` is total there, and agrees with `refusals`.
(properties/defprop-total lower-and-refusals-agree-on-a-plain-type
  (fn [type] (and (some? (typed/lower type)) (empty? (typed/refusals type))))
  gen-plain
  {:pred true? :num-tests 300})

(def ^:private gen-foreign
  "`[wrapped-type path]`: a foreign opaque, alone in a list or on a field."
  (gen/fmap (fn [on-field?]
              (if on-field?
                [(t/record [(t/field :x (t/opaque :malli :uuid))]) [:fields 0 :type]]
                [(t/list (t/opaque :malli :uuid)) [:element]]))
            gen/boolean))

;; A foreign opaque anywhere is refused, and `refusals` names it there.
(properties/defprop-total a-foreign-opaque-is-always-refused
  (fn [[type path]]
    (and (nil? (refusal #(typed/lower type)))
         (= [{:path path :reason :cannot-lower}] (typed/refusals type))))
  gen-foreign
  {:pred false? :num-tests 50})
