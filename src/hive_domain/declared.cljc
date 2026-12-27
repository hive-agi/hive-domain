(ns hive-domain.declared
  "Whether a law or a transition DECLARES a field, and what it declares there.

   `nil` and `false` are expressions: `:when nil` is a premise that never
   holds, not a missing one, and a guard `false` never enables. A reader that
   tests the VALUE of the field confuses the two, and two readers that confuse
   them differently disagree about the same law. So presence is decided here,
   by key, once per field, and every other namespace asks here.

   Each accessor has two arities. With the declaration alone it answers the
   map entry `[field expression]`, or nil when the field is absent: an entry
   is truthy whatever the expression is. With an `absent` argument it answers
   the expression, or `absent` when there is none, so the caller states what a
   missing field reads as.

   `hive-domain.declared-test` reads the sources and refuses any other reader
   of these keys.")

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn premise
  "The `:when` of `law`."
  ([law] (find law :when))
  ([law absent] (get law :when absent)))

(defn assertion
  "The `:assert` of `law`."
  ([law] (find law :assert))
  ([law absent] (get law :assert absent)))

(defn guard
  "The `:guard` of `transition`. A transition is enabled where its guard
   holds, so one that declares none is never enabled."
  ([transition] (find transition :guard))
  ([transition absent] (get transition :guard absent)))

(defn claim
  "What `law` claims, as `{:expression e}`, or nil when it asserts nothing.

   A declared law claims its assertion, under its premise when it declares
   one: `[:implies when assert]`. A leads-to relates two states, so its premise
   is its antecedent and no part of the claim. A compiled law keeps no
   `:assert`; its `:expression` is the claim already."
  [law]
  (if-let [[_ asserted] (assertion law)]
    (let [[_ when-expression :as declared] (premise law)]
      {:expression (if (and declared (not= :leads-to (:kind law)))
                     [:implies when-expression asserted]
                     asserted)})
    (when (contains? law :expression)
      (select-keys law [:expression]))))
