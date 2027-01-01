(ns hive-domain.compat.type-ids
  "The type ids a Malli form names, read off the form as data.

   A qualified keyword is a type in some places and a value or a key in others,
   so `holders` says for each head which of its members are types. A name the
   form defines in a `:registry` of its own is no id of the type table.")

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- entry-type
  "The type of an entry `[key type]` or `[key properties type]`. An entry that is
   a key alone, with properties or without, is of the type of that name."
  [entry]
  (cond
    (not (vector? entry)) entry
    (or (= 1 (count entry)) (map? (peek entry))) (first entry)
    :else (peek entry)))

(def holders
  "Head of a Malli form -> (fn [members]) answering those that are types. The
   members of a form with another head are values."
  (merge (zipmap [:and :or :not :maybe :vector :sequential :set :seqable :every :map-of
                  :tuple :cat :alt :* :+ :? :repeat :=> :-> :function :schema :ref
                  :malli.core/schema :merge :union]
                 (repeat identity))
         (zipmap [:map :multi :catn :altn :orn :andn] (repeat #(map entry-type %)))
         {:select-keys #(take 1 %)}))

(defn- split-form
  "`[registry members]` of a vector form: the types it defines itself, by name,
   and what stands behind its head and its properties."
  [[_ & [properties :as more]]]
  (let [registry (when (map? properties) (:registry properties))]
    [(if (map? registry) registry {})
     (if (or (nil? properties) (map? properties)) (rest more) more)]))

(defn- named
  "The ids `form` names itself, without those of `own`: the names the forms
   around it define."
  [own form]
  (cond
    (qualified-keyword? form) (remove own [form])
    (vector? form) (let [[head] form
                         [registry members] (split-form form)
                         own (into own (keys registry))
                         types (if-let [held (get holders head)] (held members) [head])]
                     (mapcat #(named own %) (concat types (vals registry))))
    :else nil))

(defn undefined
  "The type ids `form` is made of, directly or through types of `table`, that
   `table` gives no `:schema`. A schema object is not looked into."
  [table form]
  (loop [seen #{} left (set (named #{} form))]
    (if-let [id (first left)]
      (let [seen (conj seen id)]
        (recur seen (into (disj left id) (remove seen)
                          (named #{} (get-in table [id :schema])))))
      (into #{} (remove #(some? (get-in table [% :schema]))) seen))))
