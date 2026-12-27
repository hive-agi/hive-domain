(ns hive-domain.protojure-test
  "Values spelled the Protojure way, read into the DomainSpec vocabulary.

   The spec below is written by hand in the shape the transpiler emits, so the
   test needs no protoc: the bridge is decided by the `:wire :proto` facts and
   by nothing else."
  (:refer-clojure :exclude [read])
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.contract :as contract]
            [hive-domain.protojure :as protojure]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- field
  [number key kind & {:as more}]
  [number (merge {:key key :kind kind :ref nil :label :optional
                  :presence (if (= kind :message) :explicit :implicit)}
                 more)])

(def spec
  {:domain/id :shop/v1
   :domain/version "1.0.0"
   :types
   {:shop.v1/status
    {:schema [:enum :open :closed]
     :wire {:proto {:kind :enum
                    :values {:open 1 :closed 2}
                    :values-by-number {0 "STATUS_UNSPECIFIED" 1 "STATUS_OPEN" 2 "STATUS_CLOSED"}
                    :sentinels {:unspecified 0}}}}

    :shop.v1/money
    {:schema [:map {:closed true} [:minor-units :int] [:currency :string]]
     :wire {:proto {:kind :message
                    :fields-by-number
                    (into {} [(field 1 :minor-units :int64)
                              (field 2 :currency :string)])}}}

    :shop.v1/order
    {:schema [:map {:closed true}
              [:id :string]
              [:status :shop.v1/status]
              [:total :shop.v1/money]
              [:discount {:optional true} :shop.v1/money]
              [:paid :boolean]
              [:ratio [:or :int :double]]
              [:history {:optional true} [:vector :shop.v1/status]]
              [:lines {:optional true} [:vector :shop.v1/money]]
              [:by-shop {:optional true} [:map-of :string :shop.v1/money]]
              [:state-by-shop {:optional true} [:map-of :string :shop.v1/status]]
              [:placed-at {:optional true} :string]]
     :wire {:proto {:kind :message
                    :fields-by-number
                    (into {} [(field 1 :id :string)
                              (field 2 :status :enum :ref :shop.v1/status)
                              (field 3 :total :message :ref :shop.v1/money)
                              (field 4 :discount :message :ref :shop.v1/money)
                              (field 5 :paid :bool)
                              (field 6 :ratio :double)
                              (field 7 :history :enum :ref :shop.v1/status
                                     :label :repeated :presence :repeated)
                              (field 8 :lines :message :ref :shop.v1/money
                                     :label :repeated :presence :repeated)
                              (field 9 :by-shop :map :label :repeated :presence :repeated
                                     :map {:key {:kind :string}
                                           :value {:kind :message :ref :shop.v1/money}})
                              (field 10 :state-by-shop :map :label :repeated :presence :repeated
                                     :map {:key {:kind :string}
                                           :value {:kind :enum :ref :shop.v1/status}})
                              (field 11 :placed-at :message
                                     :type-name "google.protobuf.Timestamp")])}}}}})

(def read (protojure/reader spec))
(def write (protojure/writer spec))
(def strict (contract/validator spec))

(def wire-order
  {:id "o-1"
   :status :status-open
   :total {:minor-units 1990 :currency "BRL"}
   :discount nil
   :paid true
   :ratio 0.5
   :history [:status-open :status-closed]
   :lines [{:minor-units 1000 :currency "BRL"} {:minor-units 990}]
   :by-shop {"a" {:minor-units 1}}
   :state-by-shop {"a" :status-closed}})

(deftest enum-names-follow-the-wire-facts
  (is (= :publish-status-accepted (protojure/enum-keyword "PUBLISH_STATUS_ACCEPTED")))
  (testing "every admitted value is translated, and the zero sentinel is not"
    (is (= {:status-open :open :status-closed :closed}
           (protojure/enum-table spec :shop.v1/status)))))

(deftest a-protojure-value-reads-as-a-domain-value
  (let [order (read :shop.v1/order wire-order)]
    (testing "as written it is refused; read, the spec accepts it"
      (is (some? (strict :shop.v1/order wire-order)))
      (is (nil? (strict :shop.v1/order order))))
    (testing "enums lose their prefix wherever they sit"
      (is (= :open (:status order)))
      (is (= [:open :closed] (:history order)))
      (is (= {"a" :closed} (:state-by-shop order))))
    (testing "a nil message is a missing key"
      (is (not (contains? order :discount))))
    (testing "an absent scalar without presence is its zero value, at any depth"
      (is (= {:minor-units 990 :currency ""} (second (:lines order))))
      (is (= {"a" {:minor-units 1 :currency ""}} (:by-shop order))))
    (testing "what is present is kept as it is"
      (is (= "o-1" (:id order)))
      (is (true? (:paid order)))
      (is (= 0.5 (:ratio order))))))

(deftest reading-translates-and-never-excuses
  (testing "the unspecified sentinel has no domain value, so it is still refused"
    (let [order (read :shop.v1/order (assoc wire-order :status :status-unspecified))]
      (is (= :status-unspecified (:status order)))
      (is (some? (strict :shop.v1/order order)))))
  (testing "an absent enum is not invented"
    (let [order (read :shop.v1/order (dissoc wire-order :status))]
      (is (not (contains? order :status)))
      (is (some? (strict :shop.v1/order order)))))
  (testing "an absent required message stays absent"
    (is (some? (strict :shop.v1/order (read :shop.v1/order (assoc wire-order :total nil))))))
  (testing "a key the message does not declare is kept, for the closed map to refuse"
    (is (some? (strict :shop.v1/order (read :shop.v1/order (assoc wire-order :extra 1))))))
  (testing "a value that is not a message of the type passes through"
    (is (= 7 (read :shop.v1/order 7)))
    (is (= :status-open (read :shop.v1/status :status-open)))
    (is (= {:a 1} (read :shop.v1/no-such-type {:a 1})))))

(defrecord OrderRecord [id status total])

(deftest a-record-reads-as-a-plain-map
  (let [order (read :shop.v1/order (map->OrderRecord wire-order))]
    (is (not (record? order)))
    (is (= (read :shop.v1/order wire-order) order))
    (is (nil? (strict :shop.v1/order order)))))

(deftest writing-spells-enums-the-protojure-way
  (let [order (read :shop.v1/order wire-order)
        back (write :shop.v1/order order)]
    (is (= :status-open (:status back)))
    (is (= [:status-open :status-closed] (:history back)))
    (is (= {"a" :status-closed} (:state-by-shop back)))
    (testing "absence is left alone on the way out"
      (is (not (contains? back :discount)))
      (is (= {:id "x"} (write :shop.v1/order {:id "x"}))))
    (testing "reading what was written gives the value back"
      (is (= order (read :shop.v1/order back))))))

(deftest a-timestamp-is-an-rfc-3339-string-in-the-spec
  (let [at {:seconds 1796500000 :nanos 5000000}
        order (read :shop.v1/order (assoc wire-order :placed-at at))]
    (is (= "2026-12-05T19:46:40.005Z" (:placed-at order)))
    (is (nil? (strict :shop.v1/order order)))
    (testing "written back, it is Protojure's seconds and nanos again"
      (is (= at (:placed-at (write :shop.v1/order order)))))
    (testing "a nil timestamp is absent, and a string is left alone"
      (is (not (contains? (read :shop.v1/order (assoc wire-order :placed-at nil)) :placed-at)))
      (is (= "2026-12-05T00:00:00Z"
             (:placed-at (read :shop.v1/order (assoc wire-order :placed-at "2026-12-05T00:00:00Z"))))))
    (testing "a string that is no instant is not guessed at"
      (is (= "soon" (protojure/string->timestamp "soon")))
      (is (= 7 (protojure/timestamp->string 7))))))

(deftest an-empty-map-field-is-an-empty-map
  (is (= {} (:by-shop (read :shop.v1/order (assoc wire-order :by-shop [])))))
  (testing "a vector that holds something is no map, and is left to be refused"
    (is (= [1] (:by-shop (read :shop.v1/order (assoc wire-order :by-shop [1])))))))

;; --- oneofs and enum aliases ------------------------------------------------

(def parcel-spec
  "A message with two oneofs, and one enum per place an alias can sit: at a
   number that is not zero, and at zero on either side of the sentinel."
  {:domain/id :parcel/v1
   :domain/version "1.0.0"
   :types
   {:parcel.v1/route
    {:schema [:enum :road :truck :air]
     :wire {:proto {:kind :enum
                    :values {:road 1 :truck 1 :air 2}
                    :values-by-number {0 "ROUTE_UNSPECIFIED" 1 "ROUTE_ROAD" 2 "ROUTE_AIR"}
                    :sentinels {:unspecified 0}
                    :aliases {:road {:number 1 :canonical "ROUTE_ROAD"
                                     :aliases ["ROUTE_TRUCK"] :keys [:truck]}}}}}

    :parcel.v1/urgency
    {:schema [:enum :normal :high]
     :wire {:proto {:kind :enum
                    :values {:normal 0 :high 1}
                    :values-by-number {0 "URGENCY_UNSPECIFIED" 1 "URGENCY_HIGH"}
                    :sentinels {:unspecified 0 :normal 0}
                    :aliases {:unspecified {:number 0 :canonical "URGENCY_UNSPECIFIED"
                                            :aliases ["URGENCY_NORMAL"] :keys [:normal]}}}}}

    :parcel.v1/grade
    {:schema [:enum :plain :fragile]
     :wire {:proto {:kind :enum
                    :values {:plain 0 :fragile 1}
                    :values-by-number {0 "GRADE_PLAIN" 1 "GRADE_FRAGILE"}
                    :sentinels {:plain 0 :unspecified 0}
                    :aliases {:plain {:number 0 :canonical "GRADE_PLAIN"
                                      :aliases ["GRADE_UNSPECIFIED"] :keys [:unspecified]}}}}}

    :parcel.v1/address
    {:schema [:map {:closed true} [:street :string] [:via {:optional true} :parcel.v1/route]]
     :wire {:proto {:kind :message
                    :fields-by-number
                    (into {} [(field 1 :street :string)
                              (field 2 :via :enum :ref :parcel.v1/route)])}}}

    :parcel.v1/parcel
    {:schema [:map {:closed true}
              [:id :string]
              [:route {:optional true} :parcel.v1/route]
              [:locker {:optional true} :string]
              [:address {:optional true} :parcel.v1/address]
              [:transit {:optional true} :parcel.v1/route]
              [:sender {:optional true} :string]
              [:invoice-to {:optional true} :parcel.v1/address]]
     :wire {:proto {:kind :message
                    :oneofs {:destination [:locker :address :transit]
                             :payer [:sender :invoice-to]}
                    :fields-by-number
                    (into {} [(field 1 :id :string)
                              (field 2 :route :enum :ref :parcel.v1/route)
                              (field 3 :locker :string :presence :oneof :group :destination)
                              (field 4 :address :message :ref :parcel.v1/address
                                     :presence :oneof :group :destination)
                              (field 5 :transit :enum :ref :parcel.v1/route
                                     :presence :oneof :group :destination)
                              (field 6 :sender :string :presence :oneof :group :payer)
                              (field 7 :invoice-to :message :ref :parcel.v1/address
                                     :presence :oneof :group :payer)])}}}}})

(def read-parcel (partial (protojure/reader parcel-spec) :parcel.v1/parcel))
(def write-parcel (partial (protojure/writer parcel-spec) :parcel.v1/parcel))
(def rule-parcel (partial (contract/validator parcel-spec) :parcel.v1/parcel))

(deftest names-that-share-a-number-read-as-one-value
  (testing "the first declared name the spec admits, whichever name was used"
    (is (= {:route-road :road :route-truck :road :route-air :air}
           (protojure/enum-table parcel-spec :parcel.v1/route))))
  (testing "a value of the business at zero is read, on either side of the sentinel"
    (is (= {:urgency-unspecified :normal :urgency-normal :normal :urgency-high :high}
           (protojure/enum-table parcel-spec :parcel.v1/urgency)))
    (is (= {:grade-plain :plain :grade-unspecified :plain :grade-fragile :fragile}
           (protojure/enum-table parcel-spec :parcel.v1/grade)))))

(deftest a-value-is-written-under-the-last-name-of-its-number
  (let [writer (protojure/writer parcel-spec)
        written (fn [k value] (get (writer :parcel.v1/parcel {:id "p" k value}) k))]
    (is (= :route-truck (written :route :road) (written :route :truck)))
    (is (= :route-air (written :route :air)))))

(deftest a-member-of-a-oneof-reads-as-a-field
  (testing "each kind of member, its own value translated"
    (is (= {:id "p" :locker "l-1"}
           (read-parcel {:id "p" :destination {:locker "l-1"} :payer nil})))
    (is (= {:id "p" :transit :road}
           (read-parcel {:id "p" :destination {:transit :route-truck}})))
    (is (= {:id "p" :address {:street "" :via :air} :sender "s"}
           (read-parcel {:id "p"
                         :destination {:address {:via :route-air}}
                         :payer {:sender "s"}}))))
  (testing "a zero value that is present is kept, and an absent member is not filled in"
    (is (= {:id "p" :locker ""} (read-parcel {:id "p" :destination {:locker ""}}))))
  (testing "an unset oneof is a missing key, and so is a nil member"
    (is (= {:id "p"}
           (read-parcel {:id "p" :destination nil :payer {}})
           (read-parcel {:id "p" :destination {:address nil}})
           (read-parcel {:id "p"}))))
  (testing "a value already in the spec's shape is left alone"
    (is (= {:id "p" :locker "l-1"} (read-parcel {:id "p" :locker "l-1"})))))

(deftest what-is-no-oneof-value-stays-to-be-refused
  (doseq [[label wire-value]
          [["two members" {:id "p" :destination {:locker "l" :transit :route-air}}]
           ["a key that is no member" {:id "p" :destination {:bogus 1}}]
           ["a field of the message that is no member" {:id "p" :destination {:id "q"}}]
           ["a member of another oneof" {:id "p" :destination {:sender "s"}}]
           ["a member the message already has" {:id "p" :locker "a" :destination {:locker "b"}}]
           ["no map at all" {:id "p" :destination 7}]]]
    (testing label
      (let [value (read-parcel wire-value)]
        (is (= (:destination wire-value) (:destination value)))
        (is (= "p" (:id value)))
        (is (some? (rule-parcel value)))))))

(deftest a-field-of-a-oneof-is-written-under-its-name
  (is (= {:id "p"
          :destination {:address {:street "s" :via :route-truck}}
          :payer {:sender "t"}}
         (write-parcel {:id "p" :address {:street "s" :via :road} :sender "t"})))
  (testing "an unset oneof is left out"
    (is (= {:id "p"} (write-parcel {:id "p"}))))
  (testing "two members have no Protojure form and are not reduced to one"
    (is (= {:id "p" :locker "l" :transit :route-air}
           (write-parcel {:id "p" :locker "l" :transit :air}))))
  (testing "reading what was written gives the value back"
    (doseq [value [{:id "p" :locker ""}
                   {:id "p" :transit :air :sender ""}
                   {:id "p" :route :road :address {:street "s" :via :road}
                    :invoice-to {:street "i" :via :air}}]]
      (is (nil? (rule-parcel value)))
      (is (= value (read-parcel (write-parcel value)))))))

(def badge-spec
  "A message whose proto names are not lower_snake_case, with a oneof whose
   name differs from its member's only by case."
  {:domain/id :badge/v1
   :domain/version "1.0.0"
   :types
   {:badge.v1/badge
    {:schema [:map {:closed true}
              [:id :string]
              [:holder-name :string]
              [:short-code {:optional true} :string]
              [:user-id {:optional true} :string]
              [:a-b {:optional true} :string]
              [:data {:optional true} :string]]
     :wire {:proto {:kind :message
                    :oneofs {:pick-one [:user-id :a-b] :data [:data]}
                    :oneof-names {:pick-one "pickOne" :data "Data"}
                    :fields-by-number
                    (into {} [(field 1 :id :string :name "id")
                              (field 2 :holder-name :string :name "holderName")
                              (field 3 :short-code :string :name "short__code" :presence :explicit)
                              (field 4 :user-id :string :name "userId"
                                     :presence :oneof :group :pick-one)
                              (field 5 :a-b :string :name "a__b"
                                     :presence :oneof :group :pick-one)
                              (field 6 :data :string :name "data"
                                     :presence :oneof :group :data)])}}}}})

(deftest a-name-that-is-not-snake-case-keeps-its-place
  (let [read-badge (partial (protojure/reader badge-spec) :badge.v1/badge)
        write-badge (partial (protojure/writer badge-spec) :badge.v1/badge)
        rule-badge (partial (contract/validator badge-spec) :badge.v1/badge)]
    (testing "written with its case and every underscore, in a oneof or not"
      (is (= {:id "b" :holderName "h" :short--code "s" :pickOne {:a--b "x"} :Data {:data "d"}}
             (write-badge {:id "b" :holder-name "h" :short-code "s" :a-b "x" :data "d"}))))
    (testing "reading what was written gives the value back"
      (doseq [value [{:id "b" :holder-name "h"}
                     {:id "b" :holder-name "" :user-id "x"}
                     {:id "b" :holder-name "h" :short-code "" :a-b "" :data ""}]]
        (is (nil? (rule-badge value)))
        (is (= value (read-badge (write-badge value))))))
    (testing "an absent one is settled under its domain key"
      (is (= {:id "b" :holder-name ""} (read-badge {:id "b" :short--code nil :pickOne nil}))))
    (testing "a value given under both names is not reduced to one"
      (let [value (read-badge {:id "b" :holderName "x" :holder-name "y"})]
        (is (= ["x" "y"] ((juxt :holderName :holder-name) value)))
        (is (some? (rule-badge value)))))))

(deftest a-lifted-member-is-not-taken-for-another-oneof
  (let [message-spec
        {:types
         {:m/inner {:schema [:map {:closed true} [:x {:optional true} :string]]
                    :wire {:proto {:kind :message
                                   :fields-by-number
                                   (into {} [(field 1 :x :string :name "x" :presence :explicit)])}}}
          :m/outer {:schema [:map {:closed true}
                             [:data {:optional true} :m/inner]
                             [:x {:optional true} :string]]
                    :wire {:proto {:kind :message
                                   :oneofs {:pick [:data] :data [:x]}
                                   :oneof-names {:pick "pick" :data "data"}
                                   :fields-by-number
                                   (into {} [(field 2 :data :message :name "Data" :ref :m/inner
                                                    :presence :oneof :group :pick)
                                             (field 4 :x :string :name "x"
                                                    :presence :oneof :group :data)])}}}}}
        read-outer (partial (protojure/reader message-spec) :m/outer)
        write-outer (partial (protojure/writer message-spec) :m/outer)]
    (is (= {:data {:x "d"}} (read-outer {:pick {:Data {:x "d"}}})))
    (is (= {:data {}} (read-outer {:pick {:Data {}} :data nil})))
    (is (= {:data {:x "d"} :x "e"} (read-outer {:pick {:Data {:x "d"}} :data {:x "e"}})))
    (is (= {:pick {:Data {:x "d"}} :data {:x "e"}} (write-outer {:data {:x "d"} :x "e"})))))

(deftest a-nil-in-the-domain-shape-is-left-to-be-refused
  (let [value (read-parcel {:id "p" :locker nil})]
    (is (contains? value :locker))
    (is (some? (rule-parcel value)))))

(deftest the-validator-reads-before-it-rules
  (let [reading (contract/validator spec {:read read})]
    (is (nil? (reading :shop.v1/order wire-order)))
    (is (some? (reading :shop.v1/order (assoc wire-order :id 7))))
    (is (= {:unknown-type :shop.v1/no-such-type}
           (reading :shop.v1/no-such-type {})))))
