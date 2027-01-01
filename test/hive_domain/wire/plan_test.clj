(ns hive-domain.wire.plan-test
  "The wire plan of a DomainSpec: what it holds, and what it refuses."
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.wire.fixture :as fixture]
            [hive-domain.wire.json :as json]
            [hive-domain.wire.plan :as plan])
  (:import [java.io PushbackReader]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- field
  "The planned field `key` of the fixture message `message`."
  [message key]
  (->> (get-in @fixture/wire-plan [:messages message :fields])
       (filter #(= key (:key %)))
       first))

(defn- offer [key] (field :hive.domain.test.v1/codec-offer key))
(defn- number [key] (field :hive.domain.test.v1/codec-numbers key))

(def ^:private exact 9007199254740991)

(deftest a-field-has-its-three-names
  (is (= ["offerId" "offer_id"] ((juxt :json :name) (offer :offer-id))))
  (testing "a json_name of its own wins"
    (is (= ["customLabel" "display_name"] ((juxt :json :name) (offer :display-name))))))

(deftest every-integer-has-the-narrowest-bounds
  (is (= {:kind :int :min -2147483648 :max 2147483647}
         (:type (number :any-int32)) (:type (number :any-sint32)) (:type (number :any-sfixed32))))
  (is (= {:kind :int :min 0 :max 4294967295}
         (:type (number :any-uint32)) (:type (number :any-fixed32))))
  (is (= {:kind :int-text :min (- exact) :max exact}
         (:type (number :any-int64)) (:type (number :any-sint64)) (:type (number :any-sfixed64))))
  (is (= {:kind :int-text :min 0 :max exact}
         (:type (number :any-uint64)) (:type (number :any-fixed64))))
  (testing "the bounds of the spec narrow those of the wire"
    (is (= {:kind :int :min 0 :max 100} (:type (number :percent))))
    (is (= {:kind :int-text :min 1 :max exact} (:type (number :at-least-one))))))

(deftest every-other-type-has-a-wire-type
  (is (= {:kind :float} (:type (number :ratio))))
  (is (= {:kind :bool} (:type (offer :paid))))
  (is (= {:kind :text} (:type (offer :offer-id))))
  (is (= {:kind :text :min 3 :max 3}
         (:type (field :hive.domain.test.v1/codec-money :currency-code))))
  (is (= {:kind :timestamp} (:type (offer :placed-at))))
  (is (= {:kind :enum :id :hive.domain.test.v1/codec-phase} (:type (offer :phase))))
  (is (= {:kind :message :id :hive.domain.test.v1/codec-money} (:type (offer :price))))
  (is (= {:kind :list :element {:kind :timestamp}} (:type (offer :seen-at))))
  (is (= {:kind :map :value {:kind :message :id :hive.domain.test.v1/codec-money}}
         (:type (offer :by-shop)))))

(deftest absence-follows-presence
  (let [absence (juxt :absent :zero)]
    (testing "a scalar without presence is its zero"
      (is (= [:zero ""] (absence (offer :offer-id))))
      (is (= [:zero "0"] (absence (number :any-int64))))
      (is (= [:zero 0] (absence (number :percent))))
      (is (= [:zero false] (absence (offer :paid)))))
    (testing "so is an enum whose number 0 is a member"
      (is (= [:zero "CODEC_SIDE_LEFT"] (absence (offer :side)))))
    (testing "a list or a map is empty"
      (is (= [:empty []] (absence (offer :tags))))
      (is (= [:empty {}] (absence (offer :flags)))))
    (testing "an optional field is left out"
      (is (= [[:left-out nil]]
             (distinct (map (comp absence offer)
                            [:note :stock :next-phase :list-price :closed-at])))))
    (testing "what the spec requires and nothing stands for is refused"
      (is (= [[:refused nil]]
             (distinct (map (comp absence offer) [:price :phase :rank :placed-at])))))))

(deftest an-enum-names-its-members-and-its-number-0
  (is (= {:id :hive.domain.test.v1/codec-phase
          :name "hive.domain.test.v1.CodecPhase"
          :members [{:key :draft :json "CODEC_PHASE_DRAFT"}
                    {:key :live-now :json "CODEC_PHASE_LIVE_NOW"}]
          :unspecified "CODEC_PHASE_UNSPECIFIED"}
         (get-in @fixture/wire-plan [:enums :hive.domain.test.v1/codec-phase])))
  (is (= "CODEC_SIDE_LEFT"
         (get-in @fixture/wire-plan [:enums :hive.domain.test.v1/codec-side :zero]))))

(deftest an-operation-has-the-path-of-its-rpc
  (is (= [{:id :hive.domain.test.v1/count-offers
           :service "hive.domain.test.v1.CodecOfferService"
           :method "CountOffers"
           :path "/hive.domain.test.v1.CodecOfferService/CountOffers"
           :input :hive.domain.test.v1/codec-empty
           :output :hive.domain.test.v1/codec-numbers}
          {:id :hive.domain.test.v1/put-offer
           :service "hive.domain.test.v1.CodecOfferService"
           :method "PutOffer"
           :path "/hive.domain.test.v1.CodecOfferService/PutOffer"
           :input :hive.domain.test.v1/codec-offer
           :output :hive.domain.test.v1/codec-empty}]
         (:operations @fixture/wire-plan))))

(deftest a-service-without-a-package-has-no-dot
  (is (= [["S" "Go" "/S/Go"]]
         (->> (fixture/of-source "message M { string a = 1; }
                                  service S { rpc Go(M) returns (M); }")
              plan/plan
              :operations
              (map (juxt :service :method :path))))))

(deftest a-plan-can-hold-some-operations-alone
  (let [{:keys [messages enums operations] :as whole} @fixture/wire-plan
        put :hive.domain.test.v1/put-offer
        count-offers :hive.domain.test.v1/count-offers]
    (testing "with what they reach, at any depth"
      (is (= {:messages (dissoc messages :hive.domain.test.v1/codec-numbers)
              :enums enums
              :operations [(second operations)]}
             (plan/only whole [put]))))
    (testing "and nothing they do not"
      (is (= {:messages (select-keys messages [:hive.domain.test.v1/codec-empty
                                               :hive.domain.test.v1/codec-numbers])
              :enums {}
              :operations [(first operations)]}
             (plan/only whole [count-offers]))))
    (testing "all of them are the whole plan"
      (is (= whole (plan/only whole [put count-offers put]))))
    (is (= :wire/unknown-operation
           (try (plan/only whole [:no/such])
                (catch clojure.lang.ExceptionInfo thrown (:error (ex-data thrown))))))))

;; --- refusals ----------------------------------------------------------------

(defn- spec-of
  [types]
  {:domain/id :wire/test :domain/version "1.0.0" :types types})

(defn- message
  "A message type of the Malli `schema`, with the wire `facts` of its fields."
  [schema & facts]
  {:schema schema
   :wire {:proto {:kind :message
                  :name "t.v1.M"
                  :fields-by-number
                  (into (sorted-map)
                        (map-indexed (fn [index fact]
                                       [(inc index) (merge {:json-name (name (:key fact))
                                                            :name (name (:key fact))
                                                            :label :optional
                                                            :presence :implicit}
                                                           fact)]))
                        facts)}}})

(defn- one-field
  "The spec of one message with the field `:a`: its `schema` and its `facts`."
  [schema facts]
  (spec-of {:t.v1/m (message [:map {:closed true} [:a schema]] (assoc facts :key :a))}))

(defn- refusal
  "The reason `plan` refuses `spec` for, or `:planned`."
  [spec]
  (try (plan/plan spec)
       :planned
       (catch clojure.lang.ExceptionInfo refused
         (:error (ex-data refused)))))

(def ^:private refused-specs
  "Refusal -> specs refused for it."
  {:wire/unsupported-type
   [(one-field :any {:kind :string})
    (one-field [:map-of :int :string]
               {:kind :map :label :repeated :presence :repeated
                :map {:key {:kind :int32} :value {:kind :string}}})]

   :wire/unsupported-constraint
   [(one-field [:re "^[a-z]+$"] {:kind :string})
    (one-field [:string {:min 2}] {:kind :message :type-name "google.protobuf.Timestamp"})]

   :wire/kind-mismatch
   [(one-field :int {:kind :string})
    (one-field [:or :int :double] {:kind :float})
    (one-field :string {:kind :bytes})
    (one-field :string {:kind :message :type-name "google.protobuf.Duration"})
    (one-field :int {:kind :int32 :label :repeated :presence :repeated})
    (one-field [:vector :int] {:kind :int32})]

   :wire/empty-bounds
   [(one-field [:int {:min 4294967296}] {:kind :uint32})
    (one-field [:int {:min 9007199254740992}] {:kind :int64})
    (one-field [:string {:min 5 :max 3}] {:kind :string})
    (one-field [:vector {:min 3 :max 2} :string]
               {:kind :string :label :repeated :presence :repeated})
    (one-field [:map-of {:min 3 :max 2} :string :string]
               {:kind :map :label :repeated :presence :repeated
                :map {:key {:kind :string} :value {:kind :string}}})
    (one-field [:vector [:string {:min 5 :max 3}]]
               {:kind :string :label :repeated :presence :repeated})]

   :wire/open-record
   [(spec-of {:t.v1/m (message [:map [:a :string]] {:key :a :kind :string})})]

   :wire/field-mismatch
   [(spec-of {:t.v1/m (message [:map {:closed true} [:a :string]]
                               {:key :a :kind :string} {:key :b :kind :string})})]

   :wire/optional-without-presence
   [(spec-of {:t.v1/m (message [:map {:closed true} [:a {:optional true} :string]]
                               {:key :a :kind :string})})]

   :wire/unknown-type
   [(-> (one-field :t.v1/n {:kind :message :ref :t.v1/n :presence :explicit})
        (assoc-in [:types :t.v1/n] {:schema [:map {:closed true} [:b :string]]}))]

   :wire/endless-type
   [(one-field :t.v1/m {:kind :message :ref :t.v1/m :presence :explicit})
    (one-field [:vector {:min 1} :t.v1/m]
               {:kind :message :ref :t.v1/m :label :repeated :presence :repeated})]

   :wire/nothing-on-the-wire
   [(spec-of {:t.v1/n {:schema [:map {:closed true} [:b :string]]}})]})

(deftest what-has-no-wire-form-is-refused-by-name
  (doseq [[reason specs] refused-specs
          spec specs]
    (is (= reason (refusal spec)) (pr-str (:types spec))))
  (testing "a choice among fields, and two names for one number"
    (is (= :wire/sum
           (refusal (fixture/of-source "package t.v1;
                                        message M { oneof c { string a = 1; int32 b = 2; } }"
                                       {:oneof-policy :at-most-one}))))
    (is (= :wire/enum-alias (refusal (fixture/transpiled "hive/domain/test/v1/wire.proto")))))
  (testing "an operation that streams"
    (is (= :wire/streaming
           (refusal (assoc-in @fixture/spec [:metadata :proto/services 0 :methods 0 :streaming?]
                              true)))))
  (testing "the table covers every refusal"
    (is (= (set (keys plan/refusals))
           (into #{:wire/sum :wire/oneof :wire/enum-alias :wire/streaming
                   :wire/duplicate-member :wire/duplicate-field :wire/no-json-name
                   :wire/invalid-name :wire/duplicate-type :wire/duplicate-path
                   :wire/unknown-operation :wire/unknown-message}
                 (keys refused-specs))))))

(deftest a-nil-bound-is-no-bound
  (let [bounded-int @#'plan/bounded-int
        size-bounds @#'plan/size-bounds]
    (is (= {:kind :int :min -2147483648 :max 10} (bounded-int {:min nil :max 10} :int32 {})))
    (is (= {:kind :int :min 0 :max 2147483647} (bounded-int {:min 0 :max nil} :int32 {})))
    (is (= {} (size-bounds {:min nil :max nil} {})))
    (is (= {:max 3} (size-bounds {:min nil :max 3} {})))))

(deftest an-operation-names-the-side-that-is-not-on-the-wire
  (let [operation-plan @#'plan/operation-plan
        refused-at (fn [input output]
                     (try (operation-plan {:t.v1/m {}} {:service "S"}
                                          {:id :t.v1/go :method "Go" :input input :output output})
                          (catch clojure.lang.ExceptionInfo thrown (ex-data thrown))))]
    (is (= {:error :wire/unknown-type :operation :t.v1/go :input :t.v1/none}
           (refused-at :t.v1/none :t.v1/m)))
    (is (= {:error :wire/unknown-type :operation :t.v1/go :output :t.v1/none}
           (refused-at :t.v1/m :t.v1/none)))))

(deftest a-part-of-a-plan-has-an-operation
  (is (= :wire/nothing-on-the-wire
         (try (plan/only @fixture/wire-plan [])
              (catch clojure.lang.ExceptionInfo thrown (:error (ex-data thrown)))))))

(deftest two-names-that-meet-are-refused
  (testing "two members of an enum that become one key"
    (is (= :wire/duplicate-member
           (refusal (fixture/of-source
                     "package t.v1;
                      enum E { E_UNSPECIFIED = 0; FOO_BAR = 1; FooBar = 2; }
                      message M { optional E e = 1; }")))))
  (let [two-fields (fn [first-fact second-fact]
                     (spec-of {:t.v1/m (message [:map {:closed true} [:a :string] [:b :string]]
                                                (merge {:key :a :kind :string} first-fact)
                                                (merge {:key :b :kind :string} second-fact))}))]
    (is (= :planned (refusal (two-fields {} {}))))
    (testing "two fields with one json name"
      (is (= :wire/duplicate-field (refusal (two-fields {:json-name "x"} {:json-name "x"})))))
    (testing "a field without a json name"
      (is (= :wire/no-json-name (refusal (two-fields {} {:json-name nil}))))
      (is (= :wire/no-json-name (refusal (two-fields {} {:json-name ""}))))))
  (testing "two fields with one key"
    (is (= :wire/duplicate-field
           (refusal (spec-of {:t.v1/m (message [:map {:closed true} [:a :string]]
                                               {:key :a :kind :string}
                                               {:key :a :kind :string :json-name "b"})}))))))

(deftest a-name-no-proto-file-can-hold-is-refused
  (let [text-field {:key :a :kind :string}
        one (one-field :string {:kind :string})
        with-enum (assoc-in one [:types :t.v1/e]
                            {:schema [:enum :x]
                             :wire {:proto {:kind :enum :name "t.v1.E" :values {:x 1}
                                            :values-by-number {1 "E_X"}}}})
        with-service (fn [service method]
                       (assoc one :metadata
                              {:proto/services
                               [{:service service
                                 :methods [{:id :t.v1/go :method method
                                            :input :t.v1/m :output :t.v1/m}]}]}))
        refused-name (fn [spec]
                       (try (plan/plan spec)
                            :planned
                            (catch clojure.lang.ExceptionInfo refused
                              ((juxt :error :name) (ex-data refused)))))
        bad-names ["x\"\"\"; f(); \"\"\"y" "a\nb" "M\n" "*/" "a b" "a-b" "1a" "" "\u00e9" nil]]
    (testing "names that proto has"
      (is (= :planned (refusal with-enum) (refusal (with-service "S_1" "Go"))))
      (is (= :planned (refusal (assoc-in one [:types :t.v1/m :wire :proto :name] "M")))))
    (doseq [bad bad-names]
      (testing (pr-str bad)
        (is (= [:wire/invalid-name bad]
               (refused-name (assoc-in one [:types :t.v1/m :wire :proto :name] bad))
               (refused-name (assoc-in with-enum [:types :t.v1/e :wire :proto :name] bad))
               (refused-name (spec-of {:t.v1/m (message [:map {:closed true} [:a :string]]
                                                        (assoc text-field :name bad))}))
               (refused-name (with-service "S" bad))))
        (is (= :wire/invalid-name (first (refused-name (with-service bad "Go")))))
        (when bad
          (is (= [:wire/invalid-name bad]
                 (refused-name (assoc-in with-enum [:types :t.v1/e :wire :proto
                                                    :values-by-number 1] bad)))))))
    (testing "a dot joins a package and a name, and nothing else"
      (doseq [bad [".t.M" "t..M" "t.M."]]
        (is (= [:wire/invalid-name bad]
               (refused-name (assoc-in one [:types :t.v1/m :wire :proto :name] bad)))))
      (is (= [:wire/invalid-name "a.b"] (refused-name (with-service "S" "a.b")))))))

(deftest two-types-of-one-wire-name-are-refused
  (let [text-message (message [:map {:closed true} [:a :string]] {:key :a :kind :string})
        an-enum {:schema [:enum :x]
                 :wire {:proto {:kind :enum :name "t.v1.M" :values {:x 1}
                                :values-by-number {1 "E_X"}}}}]
    (is (= :wire/duplicate-type
           (refusal (spec-of {:t.v1/m text-message :t.v1/n text-message}))
           (refusal (spec-of {:t.v1/m text-message :t.v1/e an-enum}))))))

(deftest two-operations-of-one-path-are-refused
  (let [rpc (fn [id method]
              {:id id :method method :input :t.v1/m :output :t.v1/m})
        refused-for (fn [& services]
                      (try (plan/plan (assoc-in (one-field :string {:kind :string})
                                                [:metadata :proto/services] (vec services)))
                           :planned
                           (catch clojure.lang.ExceptionInfo refused (ex-data refused))))
        refusal {:error :wire/duplicate-path :path "/t.v1.S/Go"
                 :operations [:t.v1/go :t.v1/went]}]
    (is (= refusal
           (refused-for {:service "S" :methods [(rpc :t.v1/went "Go") (rpc :t.v1/go "Go")]})
           (refused-for {:service "S" :methods [(rpc :t.v1/went "Go")]}
                        {:service "S" :methods [(rpc :t.v1/go "Go")]})))
    (testing "one method name in two services is two paths"
      (is (= :planned
             (:error (refused-for {:service "S" :methods [(rpc :t.v1/go "Go")]}
                                  {:service "T" :methods [(rpc :t.v1/went "Go")]})
                     :planned))))))

(deftest an-arm-of-a-oneof-is-refused-as-one
  (let [refused-for (fn [arms options]
                      (refusal (fixture/of-source
                                (str "package t.v1;
                                      import \"buf/validate/validate.proto\";
                                      message M { oneof c { " arms " } }")
                                options)))
        required "[(buf.validate.field).required = true]"
        both (str "string a = 1 " required "; int32 b = 2 " required ";")]
    (is (= :wire/oneof (refused-for both {})))
    (is (= :wire/oneof (refused-for (str "string a = 1 " required "; int32 b = 2;") {})))
    (is (= :wire/oneof (refused-for "string a = 1; int32 b = 2;" {})))
    (testing "a oneof held by a policy is a choice among fields"
      (is (= :wire/sum (refused-for "string a = 1; int32 b = 2;" {:oneof-policy :at-most-one}))))))

(defn- forms-in
  "Every form at any depth of the source `file` of the wire form, for Clojure
   and for ClojureScript."
  [file]
  (with-open [source (PushbackReader. (io/reader (io/resource (str "hive_domain/wire/" file))))]
    (->> (repeatedly #(read {:read-cond :preserve :eof ::end} source))
         (take-while #(not= ::end %))
         (mapcat #(tree-seq (some-fn coll? reader-conditional?)
                            (fn [form] (if (reader-conditional? form) (:form form) (seq form)))
                            %))
         doall)))

(deftest every-refusal-and-every-reason-is-listed
  (let [forms (mapcat forms-in ["plan.clj" "json.cljc" "text.cljc"])
        first-arguments (fn [function]
                          (into #{} (comp (filter seq?) (filter #(= function (first %)))
                                          (map second) (filter keyword?))
                                forms))
        values-of (fn [key]
                    (into #{} (comp (filter map?) (map key) (filter keyword?)) forms))]
    (testing "what the plan and the codec throw"
      (is (= (set (keys plan/refusals))
             (into (first-arguments 'refuse!) (values-of :error)))))
    (testing "what a value is refused for"
      (is (= json/reasons
             (into (first-arguments 'refused) (values-of :reason)))))))

(deftest a-message-may-hold-itself-where-it-need-not
  (is (= :planned
         (refusal (one-field [:vector :t.v1/m]
                             {:kind :message :ref :t.v1/m :label :repeated
                              :presence :repeated})))))
