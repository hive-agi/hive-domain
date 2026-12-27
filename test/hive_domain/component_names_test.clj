(ns hive-domain.component-names-test
  "A law's recife component name is an injective function of its full id, and
   the table maps it back; a collision after munging is refused by name."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.emit.component-names :as names]
            [hive-domain.emit.recife :as emit]
            [hive-domain.examples.bazaar :as bazaar]
            [hive-domain.examples.caixa :as caixa]
            [hive-domain.examples.outbound :as outbound]
            [hive-domain.examples.parcela :as parcela]
            [hive-domain.law-names-fixture :as fixture]
            [hive-domain.model :as model]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- plans
  [spec]
  (map (comp model/plan val) (:machines (domain/compile-domain spec {:facets [:recife]}))))

(deftest two-laws-with-one-short-name-are-two-components
  (let [[plan] (plans fixture/two-lows)]
    (is (= ["tank++low" "other++low"] (mapv (comp str second) (emit/forms plan))))
    (is (= {"other++low" :other/low "tank++low" :tank/low}
           (:component->law (emit/component-table plan))))))

(deftest the-table-round-trips-every-law-of-the-examples
  (doseq [[label spec] [["caixa" (caixa/spec "caixa")] ["parcela" (parcela/spec "parcela")]
                        ["outbound" outbound/spec] ["bazaar" bazaar/spec]]
          plan (plans spec)
          :let [ids (names/plan-law-ids plan)
                {:keys [component->law law->component]} (emit/component-table plan)]]
    (testing label
      (is (seq ids))
      (is (= (count ids) (count component->law) (count law->component)))
      (doseq [id ids]
        (is (= id (component->law (law->component id))) (pr-str id)))
      (testing "the emitted forms name exactly the table's components"
        (is (= (set (keys component->law)) (set (map (comp str second) (emit/forms plan)))))))))

(deftest the-name-keeps-the-namespace-and-is-injective
  (is (not= (names/component-name :tank/low) (names/component-name :other/low)))
  (is (not= (names/component-name :a.b/c) (names/component-name :a/b.c)))
  (is (not= (names/component-name :a_/b) (names/component-name :a/_b)))
  (is (not= (names/component-name :a__b/c) (names/component-name :a/b__c))))

(deftest a-collision-after-munging-is-refused-by-name
  (let [refusal {:reason :identifier-collision
                 :identifier "tank_PLUS__PLUS_a_PLUS_pb"
                 :laws [:tank/a+b :tank/a-PLUS-pb]}]
    (is (= refusal (names/refusal [:tank/a-PLUS-pb :tank/a+b])))
    (is (contains? names/reasons :identifier-collision))
    (testing "the lowering refuses the model, naming both laws and the identifier"
      (let [[plan] (plans (fixture/spec [[:tank/a+b 2] [:tank/a-PLUS-pb 3]]))
            error (try (emit/forms plan) nil
                       (catch clojure.lang.ExceptionInfo e (ex-data e)))]
        (is (= refusal error))))
    (testing "distinct identifiers are accepted"
      (is (nil? (names/refusal [:tank/low :other/low]))))))
