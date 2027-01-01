(ns hive-domain.counterexample
  "Which inputs break a law: run a function on every input its operation takes
   and keep those for which the law does not hold."
  (:require [hive-domain.core :as domain]
            [hive-domain.declared :as declared]
            [hive-domain.expr :as expr]
            [hive-domain.facet :as facet]
            [hive-domain.state-domain :as state-domain]
            [hive-domain.values :as values]
            [malli.core :as m]
            [hive-spi.schema.registry :as registry]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private Signature
  "The argument types of one method."
  [:sequential :qualified-keyword])

(defn- refuse! [message data]
  (throw (ex-info message data)))

(defn- relation-law
  "The relation law `law-id` of the normalized `domain`; throws on any other."
  [domain law-id]
  (let [law (get-in domain [:laws law-id])]
    (cond
      (nil? law)
      (refuse! (str "Unknown domain law " law-id)
               {:error :hive-domain/unknown-law :law law-id})

      (not= :relation (:kind law))
      (refuse! (str law-id " is not a law between an input and an output")
               {:error :hive-domain/not-a-relation :law law-id :kind (:kind law)})

      :else law)))

(defn- bound-methods
  "Operation id -> its methods that name `law-id`, each as its `:signature` and
   the signatures `:before` it in dispatch order."
  [domain law-id]
  (into (sorted-map)
        (keep (fn [[operation-id {:keys [methods]}]]
                (let [signatures (mapv :signature methods)
                      bound (keep-indexed
                             (fn [index {:keys [signature law]}]
                               (when (= law-id law)
                                 {:signature signature
                                  :before (subvec signatures 0 index)}))
                             methods)]
                  (when (seq bound) [operation-id (vec bound)]))))
        (:operations domain)))

(defn- type-values
  "Every value of type `type-id`; throws when they cannot be listed."
  [domain type-id]
  (let [{:keys [status reason] :as answer} (state-domain/finite-domain domain type-id)]
    (if (= :derived status)
      (:values answer)
      (refuse! (str "Cannot list every value of " type-id ": " reason)
               {:error ::inputs-not-listed :type type-id :refusal answer}))))

(defn- over-limit?
  "True when choosing one of each of `counts` passes the enumeration limit."
  [counts]
  (< values/enumeration-limit
     (reduce (fn [size n]
               (let [size (* size n)]
                 (if (< values/enumeration-limit size) (reduced size) size)))
             1 counts)))

(defn- argument-vectors
  "Every argument vector `signature` admits."
  [domain signature]
  (let [choices (mapv #(type-values domain %) signature)]
    (when (over-limit? (map count choices))
      (refuse! (str "More than " values/enumeration-limit " inputs for " signature)
               {:error ::inputs-not-listed
                :signature signature
                :refusal {:status :unsupported
                          :reason :enumeration-limit
                          :limit values/enumeration-limit}}))
    (reduce (fn [rows column] (for [row rows value column] (conj row value)))
            [[]] choices)))

(defn- type-validator
  "The predicate of the values type `type-id` admits; throws when its schema
   cannot be read."
  [domain type-id]
  (m/validator [:schema {:registry (update-vals (:types domain) :schema)} type-id]
               {:registry registry/registry}))

(defn- accepts
  "The predicate of the argument vectors `signature` accepts."
  [domain signature]
  (let [validators (mapv #(type-validator domain %) signature)]
    (fn [args]
      (and (= (count validators) (count args))
           (every? true? (map #(%1 %2) validators args))))))

(defn- dispatched-inputs
  "Every argument vector dispatch sends to one of the `bound` methods, once: a
   method is not reached by what a method before it accepts."
  [domain bound]
  (into []
        (comp (mapcat (fn [{:keys [signature before]}]
                        (let [taken (mapv #(accepts domain %) before)]
                          (remove (fn [args] (some #(% args) taken))
                                  (argument-vectors domain signature)))))
              (distinct))
        bound))

(defn- refuse-several!
  "Throw that the operations `ids` name `law-id` and take different inputs."
  [law-id ids]
  (refuse! (str "Operations with different inputs name the law " law-id)
           {:error ::several-operations :law law-id :operations (vec ids)}))

(defn- inputs-of
  "The argument vectors one function under `law-id` is called with. Throws when
   no operation names the law, or when several do and take different inputs."
  [domain law-id]
  (let [bound (bound-methods domain law-id)]
    (when (empty? bound)
      (refuse! (str "No operation names the law " law-id ", so its inputs are not known")
               {:error ::no-operation :law law-id}))
    (when-not (apply = (map #(mapv :signature %) (vals bound)))
      (refuse-several! law-id (keys bound)))
    (let [inputs (mapv #(dispatched-inputs domain %) (vals bound))]
      (when-not (apply = (map set inputs))
        (refuse-several! law-id (keys bound)))
      (first inputs))))

(defn- shown
  "The input as a caller writes it: the one argument, or the argument vector."
  [args]
  (if (= 1 (count args)) (first args) args))

(defn- answer-of
  "`f` applied to `args`. A throw is rethrown with the input it came from; on
   the JVM an OutOfMemoryError and a ThreadDeath pass as they are."
  [f args]
  (try
    (apply f args)
    #?@(:clj [(catch OutOfMemoryError error (throw error))
              (catch ThreadDeath error (throw error))])
    (catch #?(:clj Throwable :cljs :default) error
      (throw (ex-info (str "The function threw on the input " (pr-str (shown args)))
                      {:error ::function-threw :input (shown args)}
                      error)))))

(defn- kept?
  "True when `relation` holds for `args` and `answer`. A law that cannot be
   evaluated on them, such as a sum over a missing field, is not kept."
  [relation args answer]
  (try
    (true? (relation args answer))
    (catch #?(:clj Exception :cljs :default) _ false)))

(defn counterexamples
  "The inputs for which `f` breaks the relation law `law-id` of `spec`, as a
   vector in the order the input types list their values; `[]` when the law
   holds for every input.

     (counterexamples spec :tickets/seats-add-up careless-sell)
     ;; => [{:free 0 :wanted 1} ...]

   `f` is called once with every input of the operation that names the law. In
   an operation of several methods these are the inputs dispatch sends to a
   method that names it: one an earlier method accepts belongs to that method.
   The input of a function of several arguments is shown as the argument
   vector. An input outside the law's `:when` breaks nothing. The law is all
   that is asked: whether an answer has the output type is not. An answer the
   law cannot be evaluated on counts as a break.

   Throws, with the reason under `:error`, when the law is unknown or not a
   relation, when no operation names it (`::no-operation`) or several with
   different inputs do (`::several-operations`), when the inputs cannot be
   listed or are more than `hive-domain.values/enumeration-limit` for one
   signature (`::inputs-not-listed`), and when `f` throws
   (`::function-threw`, with the `:input`). On the JVM an OutOfMemoryError
   and a ThreadDeath from `f` pass as they are."
  [spec law-id f]
  (let [domain (domain/validate! spec)
        law (relation-law domain law-id)
        predicate (expr/compile-predicate (:expression (declared/claim law)))
        ;; an expression that reads `:args` always takes the argument vector
        relation (facet/law-relation [:var :args] predicate)]
    (into []
          (comp (remove #(kept? relation % (answer-of f %)))
                (map shown))
          (inputs-of domain law-id))))

(m/=> relation-law [:=> [:cat :map :qualified-keyword] :map])
(m/=> bound-methods
      [:=> [:cat :map :qualified-keyword]
       [:map-of :qualified-keyword
        [:vector [:map [:signature Signature] [:before [:vector Signature]]]]]])
(m/=> inputs-of [:=> [:cat :map :qualified-keyword] [:vector [:vector :any]]])
(m/=> type-validator [:=> [:cat :map :qualified-keyword] fn?])
(m/=> accepts [:=> [:cat :map Signature] fn?])
(m/=> dispatched-inputs
      [:=> [:cat :map [:sequential :map]] [:vector [:vector :any]]])
(m/=> type-values [:=> [:cat :map :qualified-keyword] [:sequential :any]])
(m/=> over-limit? [:=> [:cat [:sequential :int]] :boolean])
(m/=> argument-vectors
      [:=> [:cat :map [:sequential :qualified-keyword]] [:sequential [:vector :any]]])
(m/=> shown [:=> [:cat [:vector :any]] :any])
(m/=> answer-of [:=> [:cat ifn? [:vector :any]] :any])
(m/=> kept? [:=> [:cat fn? [:vector :any] :any] :boolean])

(m/=> counterexamples [:=> [:cat :map :qualified-keyword ifn?] [:vector :any]])
