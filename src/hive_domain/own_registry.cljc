(ns hive-domain.own-registry
  "Whether a type carries a Malli `:registry` of its own, and its refusal.

   Under a local registry a name means what the registry says: `:s/small` need
   not be the domain's `:s/small`, nor `:nat-int` Malli's. Every reader that
   turns a type into a bound, a sort, a domain or an encoding reads names as the
   domain and Malli define them, so it would state facts about other values, and
   a false invariant could be proven from them.

   No reader resolves a local registry. `errors` refuses such a type in `check`,
   before any of them runs. `refusal` keeps it from the kernel where a type
   comes without `check`: `hive-domain.core/compile-unchecked`, and the type
   tables of a compatibility contract and of a refinement triple.")

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(declare below)

(def ^:private value-forms
  "Malli forms whose children are values or code, never schemas."
  #{:enum := :not= :< :<= :> :>= :fn :re})

(def ^:private entry-forms
  "Malli forms whose children are entries, `[key properties? schema]`."
  #{:map :multi :orn :andn :catn :altn})

(defn- unfolded
  "`[properties children]` of what follows the head of a form or the key of an
   entry: Malli reads a map or nil in the first place as the properties."
  [[candidate & others :as args]]
  (if (and (seq args) (or (nil? candidate) (map? candidate)))
    [candidate others]
    [nil args]))

(defn- below-entry
  "`below` for the entry `child` of a form. One without a schema names the type
   of its key."
  [types seen child]
  (if (vector? child)
    (let [[properties schemas] (unfolded (rest child))]
      (if (contains? properties :registry)
        []
        (some #(below types seen %) (or (seq schemas) [(first child)]))))
    (below types seen child)))

(defn- below-field
  "`below-entry` for a child of a `:map` form, the field's key leading the
   answer."
  [types seen child]
  (when-let [found (below-entry types seen child)]
    (if (vector? child) (into [(first child)] found) found)))

(defn- below-form
  "`below` for a Malli form with a head. Its head is searched too: it may be the
   name of a type."
  [types seen [head & args]]
  (let [[properties children] (unfolded args)
        search (cond (= :map head) below-field
                     (entry-forms head) below-entry
                     :else below)]
    (cond
      (contains? properties :registry) []
      (value-forms head) nil
      :else (or (below types seen head)
                (some #(search types seen %) children)))))

(defn- below
  "`path` for `form`. `seen` is a volatile of the type ids one search has met.
   The search ends at the first `:registry`, so a type met before has none, or
   is being searched now."
  [types seen form]
  (cond
    (and (keyword? form) (contains? types form))
    (when-not (contains? @seen form)
      (vswap! seen conj form)
      (below types seen (get-in types [form :schema])))

    (sequential? form) (below-form types seen form)

    (map? form)
    (if (contains? form :registry) [] (some #(below types seen %) (mapcat identity form)))

    (coll? form)
    (some #(below types seen %) form)))

(defn path
  "The fields that lead to the first `:registry` in the Malli `form`, `[]` for
   one above every field, nil when there is none at any depth. A type of
   `types` (id -> `{:schema form}`) that the form names is searched as well."
  [types form]
  (below types (volatile! #{}) form))

(defn errors
  "One error per type of the normalized `domain` whose schema carries a
   `:registry`, with the `:path` of the field that holds it."
  [{:keys [types]}]
  (vec (for [[type-id {:keys [schema]}] (sort-by key types)
             :let [fields (path {} schema)]
             :when fields]
         {:kind :type :subject [:type type-id] :reason :type-with-own-registry
          :path (into [:types type-id] fields)})))

(defn refusal
  "Why no obligation over the parameters `params` (parameter -> type id) can be
   lowered, as `{:reason :type-with-own-registry :paths [[parameter & fields]
   ...]}`, or nil. The whole type counts, not only what a law reads: a step is
   given the bounds of every field it updates."
  [types params]
  (when-let [found (seq (for [[parameter type-id] (sort-by (comp str key) params)
                              :let [fields (path types type-id)]
                              :when fields]
                          (into [parameter] fields)))]
    {:reason :type-with-own-registry :paths (vec found)}))
