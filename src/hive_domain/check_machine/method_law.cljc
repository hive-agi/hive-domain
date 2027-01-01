(ns hive-domain.check-machine.method-law
  "The fields that the law of an operation reads, against the types of the
   methods that name it."
  (:require [hive-domain.check-machine :as check-machine]
            [hive-domain.declared :as declared]
            [hive-domain.lower.bounds :as bounds]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- unknown-fields
  "One error per read in `law` of a field the types of `method` do not have."
  [types law method]
  (let [ctx (check-machine/environment types (bounds/method-params method))]
    (for [[part expression] (keep #(% law) [declared/premise declared/assertion])
          error (second (check-machine/infer ctx expression))
          :when (= :unknown-field (:reason error))]
      (assoc error :part part))))

(defn refusals
  "An `:unknown-field` error for each field that the law of a method of the
   normalized `domain` reads and the method's types do not have. The law would
   compare nil there, whatever the method answers."
  [{:keys [types laws operations]}]
  (vec (distinct
        (for [[operation-id {:keys [methods]}] (sort-by key operations)
              {law-id :law :as method} methods
              :let [law (get laws law-id)]
              :when law
              {:keys [part] :as error} (unknown-fields types law method)]
          (merge (dissoc error :part)
                 {:kind :law :subject [:law law-id part] :law law-id
                  :operation operation-id})))))
