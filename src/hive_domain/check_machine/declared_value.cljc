(ns hive-domain.check-machine.declared-value
  "The values a machine declaration writes down, and the ones no lookup can
   tell from another value.

   A list equals the vector with its elements, so a domain, an index and a set
   take one for the other. An expression does not: `[:get xs 0]` reads an
   element of the vector and nil of the list. A Float is the other way round: it
   can equal a Double, but has another hash, so a set does not find it.")

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- part
  "The first part of `value`, itself included, that `pred` holds of, else nil."
  [pred value]
  (cond
    (pred value) value
    (map? value) (some #(part pred %) (mapcat identity value))
    (coll? value) (some #(part pred %) value)
    :else nil))

(defn- listed?
  "True of a list or a lazy seq."
  [value]
  (and (sequential? value) (not (vector? value))))

(defn- single-float?
  "True of a Float. ClojureScript has one kind of floating point number."
  [value]
  #?(:clj (instance? Float value) :cljs false))

(defn- written
  "The literal values that the update `expression` can write."
  [expression]
  (if (vector? expression)
    (let [[operator & args] expression]
      (case operator
        :literal [(first args)]
        :if (mapcat written (rest args))
        (:get :nth) (written (first args))
        nil))
    [expression]))

(defn- of-transition
  "`[path values]` of what `transition` declares."
  [{:keys [state-domain input-domain updates]}]
  (concat [[[:state-domain] state-domain]
           [[:input-domain] input-domain]]
          (for [[field expression] (sort-by key updates)]
            [[:updates field] (written expression)])))

(defn- places
  "`[subject values]` of every place of a machine context that declares values."
  [{:keys [machine-id machine transitions checked-laws states]}]
  (concat
   [[[machine-id :initial] [(:initial machine)]]
    [[machine-id :state-domain] states]]
   (for [[id transition] transitions
         [path values] (of-transition transition)]
     [(into [machine-id :transition id] path) values])
   (for [[id {:keys [checked-on]}] checked-laws
         :when (contains? checked-on :input)]
     [[machine-id :law id :checked-on] [(:input checked-on)]])))

(defn- violations
  "One violation of `reason` per place of `ctx` that declares a value with a part
   `pred` holds of: the first such `:value` and the part `:found` in it."
  [ctx reason pred]
  (for [[subject values] (places ctx)
        :let [[value found] (some #(when-some [found (part pred %)] [% found]) values)]
        :when (some? found)]
    {:subject subject :reason reason :value value :found found}))

(defn list-violations
  "The places of a machine context that declare a list where a vector belongs."
  [ctx]
  (violations ctx :list-not-vector listed?))

(defn float-violations
  "The places of a machine context that declare a Float where a Double belongs."
  [ctx]
  (violations ctx :float-not-double single-float?))
