(ns hive-domain.generated-isolation-test
  "The generated facets of `hive-domain.generated-test` do not depend on what
   another namespace left in the shared schema registry.

   `apply-payment-generated-contract` failed once, alone, on 2026-07-29 and was
   never reproduced by rerunning. This reproduces that exact symptom on demand:
   overwrite one of the fixture's registry entries after the namespace has
   loaded, then run it. Before the `:once` fixture the contract facet, and only
   it, failed here."
  (:require [clojure.test :as t :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.examples.bazaar :as bazaar]
            [hive-domain.generated-test]
            [hive-spi.schema.registry :as registry]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private narrowed-parcela
  "`:bazaar/parcela` as a foreign spec might redeclare it: a status vocabulary
   that no longer admits what `apply-payment` returns."
  [:map {:closed true}
   [:bazaar.parcela/due-cents [:int {:min 0 :max 1000000000000}]]
   [:bazaar.parcela/paid-cents [:int {:min 0 :max 1000000000000}]]
   [:bazaar.parcela/status [:enum :pendente :atrasado]]])

(defn- run-generated-tests
  "Run the generated namespace quietly; its summary counters."
  []
  (binding [t/*test-out* (java.io.StringWriter.)]
    (select-keys (t/run-tests 'hive-domain.generated-test)
                 [:test :pass :fail :error])))

(defn- own-schemas []
  (update-vals (:types (domain/validate! bazaar/spec)) :schema))

(deftest a-foreign-registry-entry-does-not-reach-the-generated-facets
  (let [prior (select-keys (registry/registered) (keys (own-schemas)))]
    (try
      (registry/register! :bazaar/parcela narrowed-parcela)
      (testing "the pollution is in place before the run"
        (is (= narrowed-parcela (get (registry/registered) :bazaar/parcela))))
      (testing "every generated facet still passes"
        (is (= {:test 3 :pass 3 :fail 0 :error 0} (run-generated-tests))))
      (testing "the run put the foreign entry back instead of keeping its own"
        (is (= narrowed-parcela (get (registry/registered) :bazaar/parcela))))
      (finally
        (registry/register-all! prior)))))

(deftest the-fixture-leaves-no-entry-behind
  (let [ids (keys (own-schemas))
        prior (select-keys (registry/registered) ids)]
    (try
      (registry/deregister-all! ids)
      (is (= {:test 3 :pass 3 :fail 0 :error 0} (run-generated-tests)))
      (is (= {} (select-keys (registry/registered) ids))
          "keys absent before the run are absent after it")
      (finally
        (registry/register-all! prior)))))
