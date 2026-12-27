(ns hive-domain.adapter.malli-registry-test
  "`core/install!` still installs, and the forms it installs are the ones the
   type's own `:schema` always was.

   The write moved out of the core, so the check is that the move is invisible
   to a caller: registered through the registry's own lookup (`registered`),
   every type id of an example spec resolves to exactly the form the spec
   declares, and a type that a registry lookup can compile still compiles."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.examples.bazaar :as bazaar]
            [hive-spi.schema.registry :as registry]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(deftest install-puts-every-type-in-the-registry-as-its-own-schema
  (let [spec (domain/normalize bazaar/spec)]
    (domain/install! spec)
    (testing "each id resolves to the form the spec declares, unchanged"
      (doseq [[type-id definition] (:types spec)]
        (is (= (:schema definition) (get (registry/registered) type-id))
            (str type-id))))
    (testing "and the registry can still compile what it holds"
      (doseq [type-id (keys (:types spec))]
        (is (some? (registry/schema type-id)) (str type-id))))))

(deftest install-is-idempotent-by-key
  (let [spec (domain/normalize bazaar/spec)
        before (select-keys (registry/registered) (keys (:types spec)))]
    (domain/install! spec)
    (is (= before (select-keys (registry/registered) (keys (:types spec)))))))

(deftest install-answers-the-normalized-domain
  (let [spec (domain/normalize bazaar/spec)]
    (is (= spec (domain/install! spec)))))
