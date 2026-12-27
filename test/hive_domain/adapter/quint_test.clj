(ns hive-domain.adapter.quint-test
  "One test per row of the quint adapter's table, against the text of
   `test/fixtures/quint/type_rows.qnt`.

   That fixture is hand written and `quint typecheck` accepts it. The tests build
   the same types, hand them to the adapter and require the adapter's whole
   module to be the fixture: a row written differently from the accepted file
   fails, and so does a fixture edited without the adapter.

   Dropped constraints, refusal, dependency order, name collisions and the header
   are tested beside the rows."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.adapter.quint :as quint]
            [hive-domain.core.type :as t]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private fixture-path "test/fixtures/quint/type_rows.qnt")

(def ^:private fixture-lines
  "The accepted fixture, trimmed, line by line."
  (vec (map str/trim (str/split-lines (slurp fixture-path)))))

(defn- declaration-lines
  "The declarations of `lines`: trimmed, without blank lines, comments, the
   `module` line and the braces."
  [lines]
  (vec (keep (fn [line]
               (let [line (str/trim line)]
                 (when-not (or (str/blank? line) (str/starts-with? line "//")
                               (str/starts-with? line "module ") (= "}" line))
                   line)))
             lines)))

(defn- body-of
  "The declarations of a module text."
  [text]
  (declaration-lines (str/split-lines text)))

(defn- body-of-fixture
  "The declarations of the fixture."
  []
  (declaration-lines fixture-lines))

(def ^:private repayment
  "The record carrying the two sums of the table's `:sum` row."
  (t/record [(t/field :id (t/string))
             (t/field :card (t/ref :row/line-item) :optional)
             (t/field :cash (t/ref :row/quantity) :optional)
             (t/field :reason (t/string) :optional)
             (t/field :void (t/bool) :optional)]
            {:sums [(t/sum [:card :cash] :required)
                    (t/sum [:reason :void] :optional)]}))

(def ^:private types
  "The types of the fixture, one per row, in the fixture's order."
  (array-map
   :row/quantity (t/int {:min 0 :max 9})
   :row/signed (t/int {:min -20 :max 5})
   :row/enabled (t/bool)
   :row/label (t/string {:min 1 :max 4 :pattern "^a"})
   :row/ledger-entry-state (t/enum [:pending :settled])
   :row/single-arm (t/enum [:only])
   :row/line (t/list (t/ref :row/quantity))
   :row/totals (t/map (t/string) (t/ref :row/quantity))
   :row/line-item (t/record [(t/field :sku (t/string))
                             (t/field :quantity (t/ref :row/quantity))
                             (t/field :enabled (t/ref :row/enabled))])
   :row/basket (t/record [(t/field :note (t/ref :row/label) :optional)
                          (t/field :items (t/ref :row/line))])
   :row/settlement repayment
   :row/settled (t/ref :row/settlement)
   :rows/settled (t/ref :row/settlement)))

(defn- row
  "The adapter's declaration of `id` for `type`, as lines."
  [id type]
  (str/split-lines (quint/declaration id type)))

(defn- fixture-row
  "The fixture's declaration of `name`: its `type` line and the lines the
   declaration continues on, up to the next declaration."
  [name]
  (let [head (str "type " name " =")
        lines (body-of-fixture)
        start (first (keep-indexed (fn [index line]
                                     (when (str/starts-with? line head) index))
                                   lines))]
    (when (nil? start) (throw (ex-info (str "no fixture row " name) {})))
    (into [(nth lines start)]
          (take-while #(not (str/starts-with? % "type ")) (drop (inc start) lines)))))

(defn- same-row
  "Assert that the adapter's declaration of `id` is the fixture row `name`."
  [name id type]
  (is (= (fixture-row name) (row id type))
      (str "the row `" name "` must be the fixture's, line for line")))

;; --- the rows ----------------------------------------------------------------

(deftest int-is-int-and-both-bounds-give-values
  (same-row "RowQuantity" :row/quantity (types :row/quantity))
  (testing "a negative minimum needs its own parentheses or Quint reads a call"
    (same-row "RowSigned" :row/signed (types :row/signed))))

(deftest bool-is-bool
  (same-row "RowEnabled" :row/enabled (types :row/enabled)))

(deftest string-is-str-and-nothing-else
  (same-row "RowLabel" :row/label (types :row/label)))

(deftest an-enum-is-a-sum-of-its-members-with-values
  (same-row "RowLedgerEntryState" :row/ledger-entry-state (types :row/ledger-entry-state))
  (testing "one member still parses, and leads with the bar"
    (same-row "RowSingleArm" :row/single-arm (types :row/single-arm))))

(deftest a-list-is-list-of-the-element
  (same-row "RowLine" :row/line (types :row/line)))

(deftest a-map-is-key-arrow-value
  (same-row "RowTotals" :row/totals (types :row/totals)))

(deftest a-record-is-a-field-per-key-in-lower-camel-case
  (same-row "RowLineItem" :row/line-item (types :row/line-item)))

(deftest an-optional-field-is-an-option
  (same-row "RowBasket" :row/basket (types :row/basket)))

(deftest a-sum-is-a-sum-type-held-in-one-field
  (let [text (quint/declaration :row/settlement repayment)]
    (testing "the record holds each sum in ONE field, named after the variants"
      (is (str/includes? text "cardCash: RowSettlementVariant1"))
      (is (str/includes? text "reasonVoid: Option[RowSettlementVariant2]")))
    (testing "and the variants never appear as fields of their own"
      (is (not (str/includes? text "card: Option[")))
      (is (not (str/includes? text "reason: Option["))))
    (testing "each sum is a type, its constructors carrying the variant's type"
      (is (str/includes? text "= RowSettlementVariant1Card(RowLineItem)"))
      (is (str/includes? text "= RowSettlementVariant2Reason(str)")))))

(deftest a-ref-is-the-referenced-name
  (testing "a ref to another name names it"
    (is (= "type RowSettled = RowSettlement"
           (quint/declaration :row/settled (t/ref :row/settlement))))
    (is (= "type RowBasket = { note: Option[RowLabel], items: RowLine }"
           (quint/declaration :row/basket (types :row/basket)))
        "and so does a ref inside a record")))

(deftest a-ref-to-its-own-name-takes-the-referenced-text
  (testing "`type X = X` is a cycle in Quint"
    (is (= ["type RowSettlement = { id: str }" "type RowsSettled = RowSettlement"]
           (body-of (quint/module-text
                     "m" (array-map :row/settlement (t/record
                                                     [(t/field :id (t/string))])
                                    :rows/settled (t/ref :row/settlement))))))))

(deftest the-whole-module-is-the-fixture
  (let [built (quint/module-text "type_rows" types)]
    (testing "the same declarations, in the same order, and nothing else"
      (is (= (body-of-fixture) (body-of built))))
    (testing "the `Option` row is declared once, and only because of the optional
              fields"
      (is (= 1 (count (re-seq #"type Option" built)))))))

;; --- names -------------------------------------------------------------------

(deftest two-fields-of-one-quint-name-are-refused
  (testing "a separator and an underscore collapse to the same field name"
    (let [e (try (quint/module-text "m" (array-map
                                         :p/r (t/record
                                               [(t/field :foo-bar (t/int))
                                                (t/field :foo_bar (t/bool))])))
                 (catch clojure.lang.ExceptionInfo e e))]
      (is (= :field-name-collision (:reason (ex-data e))))
      (is (= "fooBar" (:name (ex-data e))))
      (is (= :p/r (:id (ex-data e))))))
  (testing "a sum field has the name its variants give it, and can collide too"
    (let [e (try (quint/module-text
                  "m" (array-map
                       :p/r (t/record [(t/field :a-b (t/bool))
                                       (t/field :a (t/int) :optional)
                                       (t/field :b (t/int) :optional)]
                                      {:sums [(t/sum [:a :b] :required)]})))
                 (catch clojure.lang.ExceptionInfo e e))]
      (is (= :field-name-collision (:reason (ex-data e))))
      (is (= "aB" (:name (ex-data e)))))))

(deftest a-field-named-like-a-quint-word-is-escaped
  (testing "with a trailing underscore, which is injective"
    (let [text (quint/module-text "m" (array-map :p/r (t/record
                                                       [(t/field :type (t/bool))
                                                        (t/field :assume (t/bool))
                                                        (t/field :Set (t/bool))
                                                        (t/field :ok (t/bool))])))]
      (is (str/includes? text "type_: bool"))
      (is (str/includes? text "assume_: bool"))
      (testing "a word that is not reserved keeps its own spelling, lower cased"
        (is (str/includes? text "set: bool"))
        (is (str/includes? text "ok: bool")))))
  (testing "the escape cannot silently collide with a real name"
    (let [e (try (quint/module-text "m" (array-map
                                         :p/r (t/record
                                               [(t/field :type (t/bool))
                                                (t/field :type_ (t/bool))])))
                 (catch clojure.lang.ExceptionInfo e e))]
      (is (= :field-name-collision (:reason (ex-data e)))))))

(deftest two-declarations-of-one-name-are-refused
  (testing "an enum member and a type can build the same constructor"
    (let [e (try (quint/module-text "m" (array-map
                                         :p/a (t/enum [:b-c])
                                         :p/a-b (t/enum [:c])))
                 (catch clojure.lang.ExceptionInfo e e))]
      (is (= :name-collision (:reason (ex-data e))))
      (is (= "PABC" (:name (ex-data e))))))
  (testing "a sum type can collide with a type id"
    (let [e (try (quint/module-text
                  "m" (array-map
                       :p/foo (t/record [(t/field :a (t/int) :optional)
                                         (t/field :b (t/int) :optional)]
                                        {:sums [(t/sum [:a :b] :required)]})
                       :p/foo-variant (t/bool)))
                 (catch clojure.lang.ExceptionInfo e e))]
      (is (= :name-collision (:reason (ex-data e))))
      (is (= "PFooVariant" (:name (ex-data e)))))))

(deftest type-names-are-unique-and-camel-cased
  (let [names (map quint/type-name (keys types))]
    (is (= (count names) (count (set names))))
    (is (every? #(re-matches #"[A-Z][A-Za-z0-9]*" %) names))))

(deftest a-name-is-its-parts-in-upper-camel-case
  (is (= "HiveDomainTestV1Allocation"
         (quint/type-name :hive.domain.test.v1/allocation)))
  (testing "a separator and an underscore split the same way"
    (is (= (quint/type-name :pkg/foo-bar) (quint/type-name :pkg/foo_bar)))))

(deftest two-ids-that-would-share-a-name-are-refused
  (let [e (try (quint/module-text "m" (array-map :a/foo-bar (t/bool)
                                                 :a/foo_bar (t/bool)))
               (catch clojure.lang.ExceptionInfo e e))]
    (is (= :name-collision (:reason (ex-data e))))
    (is (= "AFooBar" (:name (ex-data e))))
    (is (= [:a/foo-bar :a/foo_bar] (:ids (ex-data e))))))

;; --- refusal -----------------------------------------------------------------

(deftest the-unexpressible-kinds-are-refused-by-name
  (doseq [type [(t/float) (t/bytes) (t/any) (t/opaque :malli :int)]]
    (testing (str (:kind type))
      (let [e (try (quint/lower-type type) (catch clojure.lang.ExceptionInfo e e))]
        (is (= :cannot-lower (:reason (ex-data e))))
        (is (= (:kind type) (:kind (ex-data e))))
        (is (= :quint (:adapter (ex-data e))))))))

(deftest a-refusal-names-the-path-that-led-to-it
  (let [e (try (quint/lower-type (t/record [(t/field :items (t/list (t/any)))]))
               (catch clojure.lang.ExceptionInfo e e))]
    (is (= :cannot-lower (:reason (ex-data e))))
    (is (= [:fields :items :element] (:path (ex-data e))))))

(deftest a-refused-type-is-left-out-and-says-why
  (let [text (quint/module-text "m" (array-map :p/amount (t/float)))]
    (is (str/includes? text "// Left out"))
    (is (str/includes? text "//   :p/amount -- float"))
    (is (not (str/includes? text "type PAmount")))
    (is (str/includes? text "module m {"))))

(deftest a-type-referring-to-a-refused-type-is-left-out-in-turn
  (let [text (quint/module-text "m" (array-map
                                     :p/amount (t/float)
                                     :p/order (t/record
                                               [(t/field :amount (t/ref :p/amount))])
                                     :p/deep (t/record
                                              [(t/field :order (t/ref :p/order))])))]
    (is (str/includes? text "//   :p/order, which refers to refused :p/amount"))
    (is (str/includes? text "//   :p/deep, which refers to refused :p/order"))
    (is (not (str/includes? text "type POrder")))
    (is (not (str/includes? text "type PDeep")))))

(deftest a-value-that-is-no-neutral-type-is-not-a-type
  (let [e (try (quint/lower-type [:int]) (catch clojure.lang.ExceptionInfo e e))]
    (is (= :not-a-type (:reason (ex-data e))))
    (is (= :not-a-map (get-in (ex-data e) [:explain :reason])))))

;; --- a bound or an enum below the top level ----------------------------------

(defn- declared
  "The declarations of `type` for `id`, as a vector of lines."
  [id type]
  (str/split-lines (quint/declaration id type)))

(deftest a-two-sided-bound-below-the-top-level-keeps-its-values
  (testing "in a record field"
    (let [lines (declared :b/order (t/record [(t/field :amount
                                                        (t/int {:min 1 :max 2}))]))]
      (is (some #(str/includes? % "amount: BOrderAmount") lines) (pr-str lines))
      (is (some #(= "pure val BOrderAmount_values = (1).to(2)" %) lines))))
  (testing "in a list element"
    (let [lines (declared :b/order (t/list (t/int {:min 0 :max 1})))]
      (is (some #(str/includes? % "List[BOrderElement]") lines) (pr-str lines))
      (is (some #(= "pure val BOrderElement_values = (0).to(1)" %) lines))))
  (testing "as a map value"
    (let [lines (declared :b/order (t/map (t/string) (t/int {:min 3 :max 4})))]
      (is (some #(str/includes? % "-> BOrderValue") lines) (pr-str lines))
      (is (some #(= "pure val BOrderValue_values = (3).to(4)" %) lines))))
  (testing "and at the top level it stays where it was"
    (is (= ["type BTop = int" "pure val BTop_values = (0).to(9)"]
           (declared :b/top (t/int {:min 0 :max 9})))))
  (testing "nothing about a carried bound is reported as dropped"
    (is (= [] (quint/dropped (t/record [(t/field :amount
                                                  (t/int {:min 1 :max 2}))]))))))

(deftest a-two-sided-bound-in-a-list-inside-a-record-reaches-the-fixtures-shape
  (let [lines (declared :caixa/movement
                        (t/record [(t/field :amount
                                            (t/list (t/int {:min 1 :max 2})))]))]
    (is (some #(= "type CaixaMovementAmountElement = int" %) lines) (pr-str lines))
    (is (some #(= "pure val CaixaMovementAmountElement_values = (1).to(2)" %) lines))))

;; --- dropped constraints -----------------------------------------------------

(deftest string-length-and-pattern-are-dropped-with-their-path
  (is (= [{:path [] :constraint :min :value 1}
          {:path [] :constraint :max :value 4}
          {:path [] :constraint :pattern :value "^a"}]
         (quint/dropped (t/string {:min 1 :max 4 :pattern "^a"}))))
  (testing "each under the path that leads to it"
    (is (= [{:path [:fields :name] :constraint :min :value 2}
            {:path [:fields :items :element] :constraint :pattern :value "x"}
            {:path [:fields :index :key] :constraint :min :value 1}]
           (quint/dropped
            (t/record [(t/field :name (t/string {:min 2}))
                       (t/field :items (t/list (t/string {:pattern "x"})))
                       (t/field :index (t/map (t/string {:min 1}) (t/bool)))]))))))

(deftest a-one-sided-integer-bound-is-dropped-and-a-range-is-not
  (is (= [{:path [] :constraint :bound :value {:min 0}}]
         (quint/dropped (t/int {:min 0}))))
  (is (= [{:path [] :constraint :bound :value {:max 9}}]
         (quint/dropped (t/int {:max 9}))))
  (testing "both sides is a type Quint can carry, so nothing is dropped"
    (is (= [] (quint/dropped (t/int {:min 0 :max 9}))))))

(deftest a-list-or-map-item-count-is-dropped-with-its-path
  (is (= [{:path [] :constraint :size :value {:min 1 :max 6}}]
         (quint/dropped (assoc (t/list (t/string)) :min 1 :max 6))))
  (testing "a map's count is reported before what its key and value drop"
    (is (= [{:path [:fields :index] :constraint :size :value {:max 3}}
            {:path [:fields :index :key] :constraint :min :value 1}]
           (quint/dropped
            (t/record [(t/field :index (assoc (t/map (t/string {:min 1}) (t/bool)) :max 3))]))))))

(deftest nothing-else-is-dropped
  (doseq [type [(t/bool) (t/enum [:a :b]) (t/record [(t/field :a (t/bool))])]]
    (is (= [] (quint/dropped type)))))

;; --- the module --------------------------------------------------------------

(deftest declarations-come-after-the-types-they-refer-to
  (let [text (quint/module-text "m" (array-map :p/zebra (t/string)
                                               :p/item (t/record
                                                        [(t/field :z (t/ref :p/zebra))])))]
    (is (< (str/index-of text "type PZebra")
           (str/index-of text "type PItem")))))

(deftest a-mutual-reference-is-refused-on-the-cycle
  (let [text (quint/module-text "m" (array-map
                                     :p/a (t/record [(t/field :b (t/list (t/ref :p/b)))])
                                     :p/b (t/record [(t/field :a (t/list (t/ref :p/a)))])))]
    (testing "nothing is declared: Quint has no recursive type alias"
      (is (not (str/includes? text "type PA =")))
      (is (not (str/includes? text "type PB ="))))
    (testing "and both are named as on a cycle"
      (is (str/includes? text "//   :p/a, on a cycle with :p/a, :p/b"))
      (is (str/includes? text "//   :p/b, on a cycle with :p/a, :p/b")))))

(deftest a-self-reference-through-a-list-is-refused
  (let [text (quint/module-text "m" (array-map
                                     :p/a (t/record [(t/field :kids
                                                              (t/list (t/ref :p/a)))])))]
    (is (not (str/includes? text "type PA =")))
    (is (str/includes? text "//   :p/a, on a cycle with :p/a"))))

(deftest a-type-referring-to-a-cyclic-type-is-refused-in-turn
  (let [text (quint/module-text "m" (array-map
                                     :p/a (t/record [(t/field :b (t/list (t/ref :p/b)))])
                                     :p/b (t/record [(t/field :a (t/list (t/ref :p/a)))])
                                     :p/c (t/record [(t/field :a (t/ref :p/a))])))]
    (is (str/includes? text "//   :p/c, on a cycle with :p/a, :p/b, :p/c"))))

(deftest option-is-declared-only-when-a-declaration-uses-it
  (let [with (quint/module-text "m" (array-map :p/a (t/record
                                                     [(t/field :b (t/bool) :optional)])))
        without (quint/module-text "m" (array-map :p/a (t/bool)))]
    (is (str/includes? with "type Option[a] = Some(a) | None"))
    (is (not (str/includes? without "Option")))))

(deftest the-module-name-and-the-fields-are-identifiers
  (let [text (quint/module-text "hive.domain.test/v1" (array-map
                                                       :p/a (t/record
                                                             [(t/field :a_b (t/bool))])))]
    (is (str/includes? text "module hive_domain_test_v1 {"))
    (testing "a field named in snake case becomes lower camel case"
      (is (str/includes? text "aB: bool")))))

(deftest the-header-says-the-file-is-generated
  (let [text (quint/module-text "m" {:p/a (t/bool)})]
    (is (str/starts-with? text "// Generated from the neutral type algebra"))
    (is (str/includes? text "// Do not edit"))))
