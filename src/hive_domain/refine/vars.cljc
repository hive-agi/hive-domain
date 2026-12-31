(ns hive-domain.refine.vars
  "Whether `:vars`, variable -> type, can be the typing of a refinement tree: it
   names the variables of the tree, all of them and no other, each with a type
   of the domain that has values, and `:values` keeps to those types."
  (:require [hive-domain.examples.refine :as refine]
            [hive-domain.expr :as expr]
            [hive-domain.lower.bounds :as bounds]
            [hive-domain.old-name :as old-name]
            [malli.core :as m]
            [hive-domain.refine.inside :as inside]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- program-variables
  "The program variables among `names`: an old name stands for its variable, and
   the names of the rules (the result, a variant snapshot) are none."
  [names]
  (into (sorted-set)
        (comp (map old-name/base-name) (remove refine/reserved?))
        names))

(defn- contract-names
  [{:keys [params pre post frame effect result]}]
  (concat params frame (keys effect)
          (mapcat expr/variables-in (list* pre post result (vals effect)))))

(defn- used
  "The variables the tree or one of its side `conditions` reads or writes."
  [triple conditions]
  (program-variables (into (refine/variables triple)
                           (mapcat (comp expr/variables-in :expression)) conditions)))

(defn- possible
  "`used`, and what the contracts of the called operations name besides."
  [triple conditions contracts]
  (into (used triple conditions)
        (program-variables (mapcat #(contract-names (get contracts %)) (refine/called-ops triple)))))

(defn- empty-reads
  "The variables a condition reads at a path whose type holds no integer. Every
   condition over such a path is vacuous, one about a value the program never
   gives it included."
  [types vars conditions]
  (let [paths (into (mapv vector (keys vars))
                    (comp (keep :expression) (mapcat expr/read-paths)
                          (map #(update % 0 old-name/base-name)))
                    conditions)]
    (into (sorted-set)
          (keep (fn [[[x] {:keys [min max]}]] (when (and min max (< max min)) x)))
          (bounds/of-paths types vars paths))))

(defn- type-problem
  "What is wrong with `type` as the type of `x`, whose values are `values`."
  [types values [x type]]
  (let [valid? (inside/validator types type)
        about {:variable x :type type}
        outside (when valid? (remove valid? values))]
    (cond
      (nil? valid?) (assoc about :problem :unknown-type)
      (seq outside) (assoc about :problem :value-outside-type :value (first outside)))))

(defn- renamed-type
  "A type of the domain that has the id of a schema of Malli, as `:boolean`. The
   readers of a type take that name as Malli defines it."
  [types]
  (when-let [id (first (filter (m/default-schemas) (keys types)))]
    {:problem :type-named-as-in-malli :type id}))

(defn- name-problem [vars used possible]
  (if-let [[odd] (seq (remove keyword? (keys vars)))]
    {:problem :variable-not-a-keyword :variable odd}
    (let [unknown (into (sorted-set) (remove possible) (keys vars))
          missing (into (sorted-set) (remove (set (keys vars))) used)]
      (cond
        (seq unknown) {:problem :unknown-variable :vars unknown}
        (seq missing) {:problem :missing-variable :vars missing}))))

(defn problem
  "Why `vars` cannot be the typing of `triple`, as `{:problem kind ...}`, or nil.
   `conditions` are its side conditions, `types` the normalized types of the
   domain, `values` variable -> the values it is checked on, nil for none."
  [{:keys [triple conditions contracts types values]} vars]
  (if-not (map? vars)
    {:problem :not-a-map}
    (or (name-problem vars (used triple conditions) (possible triple conditions contracts))
        (renamed-type types)
        (some (fn [[x :as entry]] (type-problem types (when values (values x)) entry))
              (sort-by key vars))
        (when-let [x (first (empty-reads types vars conditions))]
          {:problem :empty-type :variable x :type (get vars x)}))))

(m/=> problem [:=> [:cat :map :any] [:maybe [:map [:problem :keyword]]]])
