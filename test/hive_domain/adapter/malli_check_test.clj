(ns hive-domain.adapter.malli-check-test
  "The Malli checker against the validator `hive-domain.machine` builds today.

   `legacy-type-validator` is a copy of the private `machine/type-validator`
   body as it stands, verbatim but for the name, so the two answers are
   compared without a var trick. Every type id, and every value the example
   machines' input and state domains declare for it, is put through both: the
   port has to answer what the code it replaces answers, or it is no
   substitute."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.adapter.malli.check :as check]
            [hive-domain.core :as domain]
            [hive-domain.core.port :as port]
            [hive-domain.examples.bazaar :as bazaar]
            [hive-domain.examples.caixa :as caixa]
            [hive-domain.examples.parcela :as parcela]
            [hive-domain.state-domain :as state-domain]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- legacy-type-validator
  "The body of `hive-domain.machine/type-validator` as it is today."
  [registry id]
  (m/validator [:schema {:registry registry} id]
               {:registry (m/default-schemas) ::m/disable-sci true}))

(deftest the-checker-answers-to-the-lowerings-id
  (is (= :malli (port/checker-id check/checker)))
  (is (= check/adapter (port/checker-id (port/resolve-checker :malli))))
  (is (identical? check/checker (port/resolve-checker check/checker))
      "the instance passes through, so a caller may hand in its own"))

(defn- spec-value
  "`spec`, called when it is a function: `caixa` and `parcela` build theirs."
  [spec]
  (if (fn? spec) (spec) spec))

(def ^:private specs
  "Label -> normalized example spec, the three the brief names."
  (delay
    (into (sorted-map)
          (map (fn [[label spec]] [label (domain/normalize (spec-value spec))]))
          {:bazaar bazaar/spec
           :caixa caixa/spec
           :parcela parcela/spec})))

(defn- legacy
  "`(fn [value] boolean)` for `type-id`, the way `machine` builds one."
  [spec type-id]
  (legacy-type-validator (update-vals (:types spec) :schema) type-id))

(defn- values
  "The values the machines declare for `type-id`: every entry of an input
   domain naming it as input, and the state domain of every machine naming it
   as state."
  [spec type-id]
  (let [transitions (mapcat (comp vals :transitions) (vals (:machines spec)))
        inputs (for [{:keys [input input-domain]} transitions
                     :when (= type-id input)]
                 input-domain)
        states (for [[_ {:keys [state state-domain]}] (:machines spec)
                     :when (= type-id state)]
                 (or state-domain
                     (:values (state-domain/finite-domain spec state))))]
    (vec (distinct (concat (apply concat inputs) (apply concat states))))))

(defn- comparable
  "`[type-id value]` pairs: every declared type id, each with the values the
   machines declare for it, plus a value outside the type in each case."
  [spec]
  (for [type-id (keys (:types spec))
        value (conj (values spec type-id) nil)]
    [type-id value]))

(deftest the-checker-answers-what-the-validator-it-replaces-answers
  (let [checker (port/resolve-checker :malli)]
    (doseq [[label spec] @specs
            [type-id value] (comparable spec)]
      (is (= (boolean ((legacy spec type-id) value))
             (boolean ((port/validator checker (:types spec) type-id) value)))
          (str label " " type-id " " (pr-str value))))))

(deftest an-unresolvable-type-validates-nothing-and-does-not-throw
  (let [checker (port/resolve-checker :malli)
        types (:types (:bazaar @specs))]
    (testing "an id the registry does not hold"
      (is (false? ((port/validator checker types :bazaar/no-such-type) {})))
      (is (false? ((port/validator checker types :bazaar/no-such-type) nil))))
    (testing "the legacy path throws instead, which is why it is wrapped"
      (is (thrown? Exception ((legacy (:bazaar @specs) :bazaar/no-such-type) {}))))))

(deftest explain-is-nil-exactly-when-valid
  (let [checker (port/resolve-checker :malli)
        spec (:parcela @specs)
        types (:types spec)
        type-id :parcela/state
        valid (get-in spec [:machines :parcela/machine :initial])]
    (is (nil? (port/explain checker types type-id valid)))
    (is (some? (port/explain checker types type-id {:status :received})))))
