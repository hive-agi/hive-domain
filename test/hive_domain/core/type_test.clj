(ns hive-domain.core.type-test
  "The neutral type algebra: what its constructors build, what `type?` holds
   for, and the path `explain` names when it does not."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core.type :as t]
            [hive-domain.core.type-gen :as type-gen]
            [hive-test.properties :as properties]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private order
  "A record with one sum: an id, a note, and exactly one of two ways to pay."
  (t/record [(t/field :id (t/string {:min 1}))
             (t/field :note (t/string) :optional)
             (t/field :card (t/ref :pay.v1/card) :optional)
             (t/field :pix (t/ref :pay.v1/pix) :optional)]
            {:sums [(t/sum [:card :pix] :required)]}))

(def ^:private examples
  "One neutral type, at least, of every kind."
  [order
   (t/record [] {:closed false})
   (t/record [(t/field :amount (t/int {:min 0}) :required
                       (t/opaque :malli {:doc "centavos"}))])
   (t/enum [:pendente :pago])
   (t/int)
   (t/int {:min 0})
   (t/int {:min -5 :max 5})
   (t/float)
   (t/bool)
   (t/string)
   (t/string {:min 1 :max 280 :pattern "^[a-z]+$"})
   (t/bytes)
   (t/list (t/ref :pay.v1/card))
   (t/map (t/string) (t/list (t/int)))
   (t/ref :pay.v1/card)
   (t/any)
   (t/opaque :malli [:maybe :int])])

(deftest constructors-build-plain-data
  (is (= {:kind :record
          :fields [{:key :id :type {:kind :string :min 1} :presence :required}
                   {:key :note :type {:kind :string} :presence :optional}
                   {:key :card :type {:kind :ref :id :pay.v1/card} :presence :optional}
                   {:key :pix :type {:kind :ref :id :pay.v1/pix} :presence :optional}]
          :closed true
          :sums [{:kind :sum :variants [:card :pix] :presence :required}]}
         order))
  (testing "a record is closed unless it says otherwise"
    (is (true? (:closed (t/record []))))
    (is (false? (:closed (t/record [] {:closed false})))))
  (testing "a part that is absent is left out, never nil"
    (is (= {:kind :int} (t/int)))
    (is (= {:kind :string} (t/string)))
    (is (not (contains? (t/record [] {:sums []}) :sums)))
    (is (not (contains? (t/field :id (t/string)) :opaque)))))

(deftest every-kind-has-a-neutral-type
  (doseq [type examples]
    (testing (pr-str type)
      (is (nil? (t/explain type)))
      (is (t/type? type))))
  (testing "the examples leave no kind out; a sum stands inside its record"
    (is (= t/kinds (into #{:sum} (map :kind) examples)))))

(defn- held
  "A record of a required `:id` and optional `:a`, `:b` and `:c`, held to
   `sums` as given, canonical or not."
  [sums]
  (t/record [(t/field :id (t/string))
             (t/field :a (t/int) :optional)
             (t/field :b (t/int) :optional)
             (t/field :c (t/int) :optional)]
            {:sums sums}))

(def ^:private refused
  "`[value path reason]`: a value that is not a neutral type, and the first
   offending path `explain` names in it."
  [[nil [] :not-a-map]
   [[:map] [] :not-a-map]
   [{} [:kind] :unknown-kind]
   [{:kind :tuple} [:kind] :unknown-kind]
   [(t/sum [:a :b] :optional) [] :sum-outside-record]
   [{:kind :list} [:element] :missing-key]
   [(assoc (t/int) :step 2) [:step] :unknown-key]
   [(t/int {:min 0.5}) [:min] :not-an-integer]
   [(t/int {:max nil}) [:max] :not-an-integer]
   [(t/string {:min -1}) [:min] :not-a-length]
   [(t/string {:pattern #"a"}) [:pattern] :not-a-string]
   [(t/enum []) [:members] :no-member]
   [(t/enum [:a "b"]) [:members 1] :not-a-keyword]
   [(t/ref :unqualified) [:id] :not-a-qualified-keyword]
   [(t/opaque "malli" [:maybe :int]) [:adapter] :not-a-keyword]
   [(t/list (t/map (t/string) {:kind :nope})) [:element :value :kind] :unknown-kind]
   [(t/record [(t/field "id" (t/string))]) [:fields 0 :key] :not-a-keyword]
   [(t/record [(t/field :id (t/string) :sometimes)]) [:fields 0 :presence]
    :unknown-presence]
   [(t/record [(t/field :id (t/int {:min "0"}))]) [:fields 0 :type :min]
    :not-an-integer]
   [(t/record [(t/field :id (t/string)) (t/field :id (t/int))]) [:fields 1 :key]
    :duplicate-key]
   [(t/record [(t/field :id (t/string) :required {:doc "x"})]) [:fields 0 :opaque]
    :not-opaque]
   [(assoc (t/record []) :closed nil) [:closed] :not-a-boolean]
   [(assoc (t/record []) :sums []) [:sums] :empty-sums]
   [(held [(t/enum [:a])]) [:sums 0 :kind] :not-a-sum]
   [(held [(t/sum [:a :b] :maybe)]) [:sums 0 :presence] :unknown-presence]
   [(held [(t/sum [:a :zz] :required)]) [:sums 0 :variants 1] :unknown-field]
   [(held [(t/sum [:id] :required)]) [:sums 0 :variants 0] :variant-not-optional]
   [(held [(t/sum [:a :a] :optional)]) [:sums 0 :variants 1] :variant-repeated]
   [(held [(t/sum [:a :b] :optional) (t/sum [:b :c] :optional)])
    [:sums 1 :variants 0] :variant-repeated]
   [(held [(t/sum [] :required)]) [:sums 0 :variants] :no-variant]
   [(held [(t/sum [:a] :optional)]) [:sums 0 :variants] :lone-optional-variant]])

(deftest explain-names-the-first-offending-path
  (doseq [[value path reason] refused]
    (testing (pr-str value)
      (is (= {:path path :reason reason}
             (select-keys (t/explain value) [:path :reason])))
      (is (false? (t/type? value)))))
  (testing "the offending value comes with the path"
    (is (= {:path [:fields 1 :type :max] :reason :not-an-integer :value "9"}
           (t/explain (t/record [(t/field :a (t/int))
                                 (t/field :b (t/int {:max "9"}))])))))
  (testing "of two problems the earlier one, depth first, is named"
    (is (= [:fields 0 :type :element :kind]
           (:path (t/explain (t/record [(t/field :a (t/list {:kind :nope}))
                                        (t/field :a (t/int))])))))))

(deftest a-sum-holds-optional-fields-of-its-record
  (testing "exactly one, at most one, and several sums over disjoint fields"
    (is (t/type? (held [(t/sum [:a :b] :required)])))
    (is (t/type? (held [(t/sum [:a :b :c] :optional)])))
    (is (t/type? (held [(t/sum [:a :b] :optional) (t/sum [:c] :required)]))))
  (testing "one optional variant alone is an optional field, not a sum"
    (is (= :lone-optional-variant
           (:reason (t/explain (held [(t/sum [:c] :optional)])))))))

(deftest opaque-parts-are-every-kept-form
  (is (= [] (t/opaque-parts order)))
  (is (= [(t/opaque :malli [:maybe :int])]
         (t/opaque-parts (t/opaque :malli [:maybe :int]))))
  (testing "at any depth, and on a field's entry as well as in its type"
    (is (= [(t/opaque :malli :uuid)
            (t/opaque :malli {:doc "centavos"})
            (t/opaque :malli [:maybe :int])]
           (t/opaque-parts
            (t/record [(t/field :id (t/opaque :malli :uuid))
                       (t/field :amount (t/int) :required
                                (t/opaque :malli {:doc "centavos"}))
                       (t/field :tags (t/map (t/string)
                                             (t/list (t/opaque :malli [:maybe :int]))))]))))))

;; Every generated value is a neutral type with nothing kept opaque: the
;; adapter laws quantify over these, so the generator must not leave the
;; algebra.
(properties/defprop-total every-generated-type-is-neutral
  t/explain type-gen/gen-type {:pred nil? :num-tests 500})

(properties/defprop-total a-generated-type-keeps-nothing-opaque
  t/opaque-parts type-gen/gen-type {:pred empty? :num-tests 500})
