(ns hive-domain.generated-test
  "Executable proof that DomainSpec feeds hive-schemas' real generated facets."
  (:require [clojure.test :refer [use-fixtures]]
            [hive-domain.core :as domain]
            [hive-domain.examples.bazaar :as bazaar]
            [hive-schemas.test :as hive-schema-test]
            [hive-spi.schema.registry :as registry]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; The generated facets build their generator and oracle when this namespace
;; LOADS, so the fixture's types must be in hive-spi's registry by then.
(domain/install! bazaar/spec)

(defn with-own-registry-entries
  "Run `tests` with this fixture's types installed, then put back whatever the
   shared registry held for those keys before.

   The contract facet resolves `:bazaar/...` keys when it RUNS, not when this
   namespace loads. The registry is process-wide and `compile-domain` installs
   into it, so a namespace that ran in between and reused one of these ids with
   another schema would fail that facet alone. Installing here makes the run
   independent of what happened since load."
  [tests]
  (let [ids (keys (:types (domain/validate! bazaar/spec)))
        prior (select-keys (registry/registered) ids)]
    (domain/install! bazaar/spec)
    (try
      (tests)
      (finally
        (registry/deregister-all! (remove (set (keys prior)) ids))
        (registry/register-all! prior)))))

(use-fixtures :once with-own-registry-entries)

(def payment-relation
  (domain/relation-predicate bazaar/spec :bazaar/payment-conserved))

#_{:clj-kondo/ignore [:unresolved-symbol]}
(hive-schema-test/deftrifecta-from-schema
  apply-payment-generated
  hive-domain.examples.bazaar/apply-payment
  {:in :bazaar/payment-command
   :out :bazaar/parcela
   :rel payment-relation
   :contract true
   :mutation false
   :num-tests 100})
