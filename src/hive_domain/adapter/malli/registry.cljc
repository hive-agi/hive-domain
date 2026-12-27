(ns hive-domain.adapter.malli.registry
  "The one global effect of the Malli adapter: installing a domain's shapes into
   hive-spi's process-wide schema registry.

   `hive-domain.core` used to do this itself, which tied the core to both
   `hive-spi.schema.registry` and the Malli form of a type. Here it is the
   adapter's business: `install!` takes the types of a normalized DomainSpec and
   registers each under its id by the Malli form the algebra projects, so a
   generated hive-schemas namespace can name them.

   Idempotent by type key, like `hive-spi.schema.registry/register-all!` under
   it."
  (:require [hive-domain.adapter.malli :as malli]
            [hive-spi.schema.registry :as registry]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn install!
  "Register the Malli form of every type of `types` (a DomainSpec's `:types`
   map) under its id. Answers the registered keys, sorted, as
   `register-all!` does."
  [types]
  (registry/register-all!
   (into (sorted-map)
         (map (fn [[type-id definition]]
                [type-id (malli/lower (malli/of-typedef definition))]))
         types)))
