(ns hive-domain.adapter.malli-test
  "Malli is a faithful projection of the neutral type algebra.

   The three laws of `hive-domain.adapter.malli`, each over generated values:

     (a) `(= form (lower (raise form)))`, for any form at all;
     (b) `(= type (raise (lower type)))`, for every type without an opaque part;
     (c) `lower` of an opaque `:malli` type is the form it keeps.

   Beside them: the projection row by row, what stays opaque, that Malli itself
   accepts what `lower` writes, and what `lower` refuses."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.test.check.generators :as gen]
            [hive-domain.adapter.malli :as malli]
            [hive-domain.core.type :as t]
            [hive-domain.core.type-gen :as type-gen]
            [hive-test.properties :as properties]
            [malli.core :as m]
            [malli.registry :as mr]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; --- the laws, generated --------------------------------------------------------

;; (a) A form survives being raised and lowered again, whatever it is: a
;; generated EDN value is almost never a schema, and still comes back.
(properties/defprop-roundtrip law-a-any-form-survives-the-algebra
  malli/raise malli/lower gen/any-printable-equatable {:num-tests 1000})

;; (a) again, over the forms that DO raise: every form `lower` writes.
(properties/defprop-roundtrip law-a-a-lowered-form-survives-the-algebra
  malli/raise malli/lower (gen/fmap malli/lower type-gen/gen-type)
  {:num-tests 1000})

;; (b) A neutral type survives being lowered and raised again.
(properties/defprop-roundtrip law-b-a-neutral-type-survives-malli
  malli/lower malli/raise type-gen/gen-type {:num-tests 2000})

;; (c) An opaque type lowers to the very form it keeps.
(properties/defprop-roundtrip law-c-an-opaque-type-lowers-to-its-form
  #(t/opaque :malli %) malli/lower gen/any-printable-equatable {:num-tests 500})

;; `raise` never throws, and what it answers is always a neutral type.
(properties/defprop-total raise-answers-a-neutral-type-for-anything
  malli/raise gen/any-printable {:pred t/type? :num-tests 1000})

(defn- ref-ids
  "Every type id a neutral type refers to."
  [type]
  (into #{}
        (comp (filter #(and (map? %) (= :ref (:kind %)))) (map :id))
        (tree-seq coll? seq type)))

(defn- malli-accepts?
  "True when Malli builds a schema from the lowered `type`, its references
   resolved to `:any`."
  [type]
  (let [registry (mr/composite-registry (m/default-schemas)
                                        (zipmap (ref-ids type) (repeat :any)))]
    (some? (m/schema (malli/lower type) {:registry registry}))))

;; What `lower` writes is not only data that round-trips: Malli takes it.
(properties/defprop-total malli-accepts-every-lowered-type
  malli-accepts? type-gen/gen-type {:pred true? :num-tests 500})

;; --- the projection, row by row ---------------------------------------------------

(def ^:private rows
  "`[neutral-type malli-form]`: each side is the other's image."
  [[(t/any) :any]
   [(t/bool) :boolean]
   [(t/float) [:or :int :double]]
   [(t/bytes) 'bytes?]
   [(t/int) :int]
   [(t/int {:min 0}) [:int {:min 0}]]
   [(t/int {:max 9}) [:int {:max 9}]]
   [(t/int {:min 1 :max 31}) [:int {:min 1 :max 31}]]
   [(t/string) :string]
   [(t/string {:max 280}) [:string {:max 280}]]
   [(t/string {:pattern "^[a-z]+$"}) [:re "^[a-z]+$"]]
   [(t/string {:min 1 :pattern "^[a-z]+$"}) [:and [:string {:min 1}] [:re "^[a-z]+$"]]]
   [(t/enum [:pendente :pago]) [:enum :pendente :pago]]
   [(t/ref :pay.v1/card) :pay.v1/card]
   [(t/list (t/string)) [:vector :string]]
   [(assoc (t/list (t/int)) :min 1 :max 7) [:vector {:min 1 :max 7} :int]]
   [(t/map (t/string) (t/ref :pay.v1/card)) [:map-of :string :pay.v1/card]]
   [(assoc (t/map (t/string) (t/int)) :max 3) [:map-of {:max 3} :string :int]]
   [(t/record []) [:map {:closed true}]]
   [(t/record [] {:closed false}) :map]
   [(t/record [(t/field :id (t/string))] {:closed false}) [:map [:id :string]]]
   [(t/record [(t/field :id (t/string))
               (t/field :note (t/string) :optional)
               (t/field :tags (t/list (t/string)) :optional)])
    [:map {:closed true}
     [:id :string]
     [:note {:optional true} :string]
     [:tags {:optional true} [:vector :string]]]]
   [(t/opaque :malli [:maybe :int]) [:maybe :int]]])

(deftest each-kind-has-its-malli-form
  (doseq [[type form] rows]
    (testing (pr-str form)
      (is (= form (malli/lower type)))
      (is (= type (malli/raise form))))))

;; --- sums -------------------------------------------------------------------------

(defn- choice
  "A closed record of `:id` and optional integer `arms`, held to `sums`."
  [arms sums]
  (t/record (into [(t/field :id (t/string))]
                  (map #(t/field % (t/int) :optional))
                  arms)
            {:sums sums}))

(deftest a-sum-is-the-conjunction-a-oneof-policy-writes
  (testing "at most one: no two variants together"
    (let [type (choice [:a :b :c] [(t/sum [:a :b :c] :optional)])
          form [:and
                [:map {:closed true}
                 [:id :string]
                 [:a {:optional true} :int]
                 [:b {:optional true} :int]
                 [:c {:optional true} :int]]
                [:not [:map [:a :any] [:b :any]]]
                [:not [:map [:a :any] [:c :any]]]
                [:not [:map [:b :any] [:c :any]]]]]
      (is (= form (malli/lower type)))
      (is (= type (malli/raise form)))))
  (testing "exactly one: and some variant is there"
    (let [type (choice [:a :b] [(t/sum [:a :b] :required)])
          form [:and
                [:map {:closed true}
                 [:id :string]
                 [:a {:optional true} :int]
                 [:b {:optional true} :int]]
                [:not [:map [:a :any] [:b :any]]]
                [:or [:map [:a :any]] [:map [:b :any]]]]]
      (is (= form (malli/lower type)))
      (is (= type (malli/raise form)))))
  (testing "several sums, a lone required variant among them, in the order held"
    (let [type (choice [:a :b :c :d :e]
                       [(t/sum [:d :c] :optional)
                        (t/sum [:e] :required)
                        (t/sum [:a :b] :required)])
          form (malli/lower type)]
      (is (= [[:not [:map [:d :any] [:c :any]]]
              [:or [:map [:e :any]]]
              [:not [:map [:a :any] [:b :any]]]
              [:or [:map [:a :any]] [:map [:b :any]]]]
             (subvec form 2)))
      (is (= type (malli/raise form)))))
  (testing "a wide sum brings its sampling cases, and they raise away again"
    (let [arms (mapv #(keyword (str "w" %)) (range 10))
          type (choice arms [(t/sum arms :required)])
          [head lead & constraints] (malli/lower type)]
      (is (= :and head))
      (is (= :or (first lead)))
      (is (= (malli/lower (choice arms [])) (second lead)))
      (is (= 10 (count (drop 2 lead))))
      (is (= 46 (count constraints)) "45 pairs and the clause naming every arm")
      (is (= type (malli/raise (malli/lower type))))))
  (testing "Malli holds the record to what the sum says"
    (let [valid? (m/validator (malli/lower (choice [:a :b] [(t/sum [:a :b] :required)])))]
      (is (true? (valid? {:id "x" :a 1})))
      (is (false? (valid? {:id "x" :a 1 :b 2})))
      (is (false? (valid? {:id "x"}))))))

(deftest a-conjunction-that-is-no-sum-stays-opaque
  (doseq [form [[:and :int [:> 0]]
                [:and [:map {:closed true} [:a {:optional true} :int]]]
                [:and [:map {:closed true} [:a {:optional true} :int] [:b {:optional true} :int]]
                 [:not [:map [:a :any] [:c :any]]]]
                [:and [:map {:closed true} [:a :int] [:b {:optional true} :int]]
                 [:not [:map [:a :any] [:b :any]]]]
                [:and [:map {:closed true} [:a {:optional true} :int] [:b {:optional true} :int]]
                 [:or [:map [:a :any]] [:map [:b :any]]]]
                [:and :string [:re "^a$"]]]]
    (testing (pr-str form)
      (is (= (t/opaque :malli form) (malli/raise form))))))

;; --- what stays opaque ------------------------------------------------------------

(def ^:private kept
  "Forms the algebra has no kind for, or that are not written the one way
   `lower` writes them. Each is kept whole."
  [:keyword :uuid :double :nat-int 'pos-int? :qualified-keyword
   [:maybe :string]
   [:= "BRL"]
   [:enum 0 1]
   [:enum]
   [:enum {:title "status"} :a :b]
   [:or :string :int]
   [:or :double :int]
   [:vector {:title "parts"} :int]
   [:vector {:min 1 :max 7 :title "parts"} :int]
   [:map-of {:title "index"} :string :int]
   [:set :keyword]
   [:tuple :int :int]
   [:re {:gen/elements ["a"]} "^a$"]
   [:int {}]
   [:int {:min 0 :gen/max 9}]
   [:int {:max 9 :min 0}]
   [:string {:max 9 :min 0}]
   [:map]
   [:map {:closed false} [:a :int]]
   [:map {:closed true :title "T"} [:a :int]]
   [:map {:closed true} [:a :int] [:a :string]]
   [:map {:closed true} ["a" :int]]
   [:map {:closed true} [:a {} :int]]
   [:multi {:dispatch :kind} [:a [:map [:kind [:= :a]]]]]
   [:fn pos?]
   nil 42 "text" {} []])

(deftest a-form-without-a-kind-is-kept-whole
  (doseq [form kept]
    (testing (pr-str form)
      (let [type (malli/raise form)]
        (is (= (t/opaque :malli form) type))
        (is (identical? form (malli/lower type)))))))

(deftest a-form-keeps-the-order-it-was-written-in
  (testing "equal forms that print differently are different forms to emit"
    (let [form [:map {:closed true} [:n [:int {:max 9 :min 0}]]]]
      (is (= form [:map {:closed true} [:n [:int {:min 0 :max 9}]]]))
      (is (= "[:map {:closed true} [:n [:int {:max 9, :min 0}]]]"
             (pr-str (malli/lower (malli/raise form)))))))
  (testing "so only the written-out canonical order raises to a bounded int"
    (is (= (t/int {:min 0 :max 9}) (malli/raise [:int {:min 0 :max 9}])))
    (is (= :opaque (:kind (malli/raise [:int {:max 9 :min 0}]))))))

(deftest an-opaque-part-does-not-spread
  (let [form [:map {:closed true}
              [:id :uuid]
              [:name :string]
              [:scores {:optional true} [:vector [:maybe :int]]]]
        type (malli/raise form)]
    (is (= (t/record [(t/field :id (t/opaque :malli :uuid))
                      (t/field :name (t/string))
                      (t/field :scores (t/list (t/opaque :malli [:maybe :int]))
                               :optional)])
           type))
    (is (= [(t/opaque :malli :uuid) (t/opaque :malli [:maybe :int])]
           (t/opaque-parts type)))
    (is (= form (malli/lower type)))))

(deftest entry-properties-are-kept-on-the-field
  (testing "`{:optional true}` alone is presence, nothing kept"
    (is (= (t/field :note (t/string) :optional)
           (malli/raise-field :note {:optional true} (t/string))))
    (is (= (t/field :note (t/string)) (malli/raise-field :note nil (t/string)))))
  (testing "any other property map is kept whole, in its own order"
    (doseq [[properties presence] [[{:doc "free text" :optional true} :optional]
                                   [{:optional true :doc "free text"} :optional]
                                   [{:doc "centavos"} :required]
                                   [{:optional false} :required]]]
      (let [form [:map {:closed true} [:note properties :string]]
            type (malli/raise form)]
        (testing (pr-str properties)
          (is (= (t/record [(t/field :note (t/string) presence
                                     (t/opaque :malli properties))])
                 type))
          (is (= (pr-str form) (pr-str (malli/lower type)))))))))

;; --- refusals ---------------------------------------------------------------------

(defn- refusal
  "The ex-data of what `f` throws, or nil."
  [f]
  (try (f) nil (catch clojure.lang.ExceptionInfo e (ex-data e))))

(deftest lower-refuses-what-it-cannot-project
  (testing "a value that is not a neutral type, with the path that says why"
    (is (= {:error :hive-domain.adapter.malli/not-a-type
            :explain {:path [:fields 0 :type :min] :reason :not-an-integer :value "0"}}
           (refusal #(malli/lower (t/record [(t/field :n (t/int {:min "0"}))])))))
    (is (= :hive-domain.adapter.malli/not-a-type
           (:error (refusal #(malli/lower [:map {:closed true}]))))))
  (testing "a form another adapter kept, as a type or on a field"
    (let [foreign (t/opaque :go "[]byte")]
      (is (= {:error :hive-domain.adapter.malli/cannot-lower
              :reason :foreign-opaque
              :type foreign}
             (refusal #(malli/lower (t/list foreign)))))
      (is (= :hive-domain.adapter.malli/cannot-lower
             (:error (refusal #(malli/lower
                                (t/record [(t/field :raw (t/bytes) :required foreign)])))))))))

;; --- a DomainSpec's types ---------------------------------------------------------

(deftest types-of-raises-every-type-of-a-spec
  (let [spec {:types {:pay.v1/order {:schema [:map {:closed true}
                                              [:id :string]
                                              [:status :pay.v1/status]]
                                     :doc "An order."}
                      :pay.v1/status {:schema [:enum :open :paid]}
                      :pay.v1/currency {:schema [:= "BRL"]}}}]
    (is (= {:pay.v1/currency (t/opaque :malli [:= "BRL"])
            :pay.v1/order (t/record [(t/field :id (t/string))
                                     (t/field :status (t/ref :pay.v1/status))])
            :pay.v1/status (t/enum [:open :paid])}
           (malli/types-of spec)))
    (is (= [:pay.v1/currency :pay.v1/order :pay.v1/status]
           (keys (malli/types-of spec))))
    (is (= (t/enum [:open :paid])
           (malli/of-typedef (get-in spec [:types :pay.v1/status]))))))
