(ns hive-domain.state-domain-test
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.state-domain :as state-domain]))

(deftest finite-domain-derives-supported-schema-shapes
  (let [domain {:types {:state/value
                        {:schema [:map {:closed true}
                                  [:kind [:enum :open :closed]]
                                  [:enabled :boolean]
                                  [:count [:int {:min 0 :max 1}]]]}}}
        result (state-domain/finite-domain domain :state/value)]
    (is (= :derived (:status result)))
    (is (= 8 (count (:values result))))
    (is (some #{ {:kind :open :enabled true :count 1}} (:values result)))))

(deftest finite-domain-resolves-named-field-schemas-and-multi
  (let [domain {:types {:state/value {:schema [:map {:closed true}
                                               [:tag :state/tag]]}
                        :state/tag {:schema [:multi {:dispatch :kind}
                                             [:left [:map {:closed true}
                                                     [:kind [:= :left]]
                                                     [:value [:int {:min 0 :max 1}]]]]
                                             [:right [:map {:closed true}
                                                      [:kind [:= :right]]]]]}}}
        result (state-domain/finite-domain domain :state/value)]
    (is (= :derived (:status result)))
    (is (= 3 (count (:values result))))
    (is (some #{ {:tag {:kind :left :value 0}}} (:values result)))))

(deftest finite-domain-refuses-unknown-unbounded-and-over-limit
  (let [unbounded (state-domain/finite-domain
                   {:types {:state/value {:schema [:map {:closed true}
                                                   [:note :string]]}}}
                   :state/value)
        unknown (state-domain/finite-domain
                 {:types {:state/value {:schema [:map {:closed true}
                                                 [:values [:vector :int]]]}}}
                 :state/value)
        too-large (state-domain/finite-domain
                   {:types {:state/value {:schema [:map {:closed true}
                                                   [:count [:int {:min 0 :max 10000}]]]}}}
                   :state/value)]
    (is (= :unsupported (:status unbounded)))
    (is (= :unbounded-string (:reason unbounded)))
    (is (= :note (:field unbounded)))
    (is (= :unsupported (:status unknown)))
    (is (= :unsupported-schema (:reason unknown)))
    (is (= :enumeration-limit (:reason too-large)))
    (is (= 10000 (:limit too-large)))))

(deftest unknown-cardinality-does-not-claim-a-small-domain
  (testing "tla values still decides whether an unknown shape is supported"
    (let [result (state-domain/finite-domain
                  {:types {:state/value {:schema [:map {:closed true}
                                                  [:nested [:map {:closed true}
                                                            [:x :string]]]]}}}
                  :state/value)]
      (is (= :unbounded-string (:reason result)))
      (is (= :nested (:field result))))))

(deftest the-limit-is-the-lowering-limit-and-names-the-field
  (let [over (fn [schema] (state-domain/finite-domain {:types {:state/value {:schema schema}}}
                                                       :state/value))
        nested (over [:map {:closed true}
                      [:ok :boolean]
                      [:inner [:map {:closed true} [:n [:int {:min 0 :max 20000}]]]]])
        product (over [:map {:closed true}
                       [:a [:int {:min 0 :max 99}]]
                       [:b [:int {:min 0 :max 99}]]
                       [:c :boolean]])]
    (is (= hive-domain.lower.tla/enumeration-limit 10000))
    (is (= {:status :unsupported :reason :enumeration-limit :limit 10000 :field :inner}
           (select-keys nested [:status :reason :limit :field])))
    (is (= {:status :unsupported :reason :enumeration-limit :limit 10000}
           (select-keys product [:status :reason :limit :field])))
    (is (= 10000 (count (:values (over [:map {:closed true}
                                        [:a [:int {:min 0 :max 99}]]
                                        [:b [:int {:min 0 :max 99}]]])))))))

(deftest optional-entry-options-survive-name-resolution
  (let [domain {:types {:state/value {:schema [:map {:closed true}
                                               [:tag {:optional false} :state/tag]
                                               [:flag :boolean]]}
                        :state/tag {:schema [:multi {:dispatch :kind}
                                             [:a [:map {:closed true} [:kind [:= :a]]]]
                                             [:b [:map {:closed true} [:kind [:= :b]]]]]}}}
        result (state-domain/finite-domain domain :state/value)]
    (is (= :derived (:status result)))
    (is (= 4 (count (:values result))))))
