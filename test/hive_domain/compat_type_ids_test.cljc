(ns hive-domain.compat-type-ids-test
  "A type id nothing defines is found wherever a Malli form can hold a type."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.compat :as compat]
            [hive-domain.compat.type-ids :as type-ids]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- undefined
  "What a pair with a parameter of type `schema` on both sides is refused for."
  [schema]
  (let [side {:params {:x :q/made} :types {:q/made {:schema schema} :q/known {:schema :int}}}
        {:keys [compatible? undefined-types results]}
        (compat/check-compatibility {:model [0]} side side)]
    (is (false? compatible?))
    (when undefined-types
      (is (every? #{:undefined-type :type-with-own-registry} (map :reason (vals results)))))
    undefined-types))

(def ^:private holding
  "Forms in which :q/missing stands for a type."
  [:q/missing
   [:map {:title "t"} [:n :q/missing]]
   [:map {:title "t"} [:n {:title "t"} :q/missing]]
   [:map :q/missing]
   [:map [:q/missing]]
   [:map [:q/missing {:optional true}]]
   [:map [:malli.core/default [:map-of :keyword :q/missing]]]
   [:vector {:title "t"} :q/missing]
   [:vector nil :q/missing]
   [:sequential :q/missing]
   [:set :q/missing]
   [:map-of {:title "t"} :keyword :q/missing]
   [:map-of {:title "t"} :q/missing :int]
   [:multi {:dispatch :k} [1 :q/missing]]
   [:multi {:dispatch :k} [:a :q/known] [:q/b {:title "t"} [:map [:n :q/missing]]]]
   [:cat :int :q/missing]
   [:catn [:a :int] [:b :q/missing]]
   [:alt :int :q/missing]
   [:altn [:a :q/missing]]
   [:orn [:a :int] [:b :q/missing]]
   [:* :q/missing]
   [:repeat {:min 1} :q/missing]
   [:and {:title "t"} :int :q/missing]
   [:maybe {:title "t"} :q/missing]
   [:not :q/missing]
   [:=> [:cat :q/missing] :int]
   [:function [:=> [:cat :int] :q/missing]]
   [:ref :q/missing]
   [:tuple {:registry {:q/in :int}} :q/in :q/missing]
   [:tuple {:registry {:q/in [:vector :q/missing]}} :q/in]
   [:q/missing {:title "t"}]])

(def ^:private free-of-it
  "Forms that name no undefined type, though a qualified keyword stands there."
  [[:enum {:title "t"} :q/a :q/b]
   [:= :q/a]
   [:not= :q/a]
   [:fn {:title "t"} :q/a]
   [:map {:title "t"} [:q/key :int]]
   [:map {:title :q/a} [:n :int]]
   [:map :q/known]
   [:multi {:dispatch :q/k} [:q/a :q/known]]
   [:catn [:q/a :int]]
   [:schema {:registry {:q/in [:map [:next [:maybe [:ref :q/in]]]]}} :q/in]])

(deftest an-undefined-id-is-refused-by-name-in-every-form-that-holds-types
  (doseq [schema holding]
    (testing (pr-str schema)
      (is (= [:q/missing] (undefined schema)))))
  (testing "through a type that is defined, once each and in order"
    (let [side {:params {:x :q/made} :output :q/answer
                :types {:q/made {:schema [:cat {:title "t"} :q/row :q/row]}
                        :q/row {:schema [:map {:title "t"} [:n :q/missing] [:up :q/made]]}}}]
      (is (= [:q/answer :q/missing]
             (:undefined-types (compat/check-compatibility {:model [0]} side side)))))))

(deftest a-value-a-key-or-a-name-of-the-form-itself-is-no-undefined-type
  (doseq [schema free-of-it]
    (testing (pr-str schema)
      (is (nil? (undefined schema)))))
  (testing "a name one form defines for itself is not known beside it"
    (is (= [:q/in] (undefined [:tuple [:tuple {:registry {:q/in :int}} :q/in] :q/in]))))
  (testing "nor in a type of the table it names"
    (let [types {:q/a {:schema [:tuple {:registry {:q/in :int}} :q/in :q/b]}
                 :q/b {:schema [:vector :q/in]}}]
      (is (= #{:q/in} (type-ids/undefined types :q/a))))))

(def ^:private without-types
  "Heads of the Malli forms whose members are values, or that have none."
  #{:enum := :not= :< :<= :> :>= :fn :re :any :some :nil :boolean :int :float :double
    :string :keyword :symbol :qualified-keyword :qualified-symbol :uuid})

(deftest every-form-of-malli-is-known-to-hold-types-or-not-to
  (let [heads (into #{} (filter keyword?) (keys (m/default-schemas)))]
    (is (< 30 (count heads)))
    (is (empty? (remove (into without-types (keys type-ids/holders)) heads))
        "a form Malli has gained belongs in type-ids/holders or here")))
