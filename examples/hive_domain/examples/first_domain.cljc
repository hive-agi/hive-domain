(ns hive-domain.examples.first-domain
  "A first domain: a hall sells seats.

   The domain has two shapes (a request and an answer), one operation (`sell`)
   and one law: the seats that are left and the seats that were sold add up to
   the seats that were free.

   Two functions implement the operation. Both give answers of the right shape.
   Only one of them keeps the law. `counterexamples` tries every request the
   shape allows, 30 of them, and answers the ones that break the law.

   Run it from the root of the repository:

     clojure -M:dev -m hive-domain.examples.first-domain"
  (:require [hive-domain.core :as domain]
            [hive-domain.values :as values]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def spec
  "The domain, as plain data."
  {:domain/id :tickets/v1
   :types
   {:tickets/request [:map {:closed true}
                      [:free [:int {:min 0 :max 5}]]
                      [:wanted [:int {:min 1 :max 5}]]]
    :tickets/answer  [:map {:closed true}
                      [:free [:int {:min 0 :max 5}]]
                      [:sold [:int {:min 0 :max 5}]]]}
   :operations
   {:tickets/sell {:input  :tickets/request
                   :output :tickets/answer
                   :law    :tickets/seats-add-up}}
   :laws
   {:tickets/seats-add-up
    {:assert [:= [:+ [:get [:var :output] :free]
                     [:get [:var :output] :sold]]
                 [:get [:var :input] :free]]}}})

(defn sell
  "Sell what is asked for, but never more than what is free."
  [{:keys [free wanted]}]
  (let [sold (min free wanted)]
    {:free (- free sold) :sold sold}))

(defn careless-sell
  "Sell what is asked for, and do not look at what is free."
  [{:keys [free wanted]}]
  {:free (max 0 (- free wanted)) :sold wanted})

(def requests
  "Every request the shape allows."
  (values/values (get-in spec [:types :tickets/request])))

(defn right-shape?
  "True when `answer` has the shape `:tickets/answer`."
  [answer]
  (let [compiled (domain/compile-domain spec)
        validate (get-in compiled [:types :tickets/answer :runtime :validate])]
    (validate answer)))

(defn counterexamples
  "The requests for which the function `f` breaks the law, with its answers."
  [f]
  (let [law-holds? (domain/relation-predicate spec :tickets/seats-add-up)]
    (for [request requests
          :let [answer (f request)]
          :when (not (law-holds? request answer))]
      {:request request :answer answer})))

(defn- report
  [label f]
  (let [broken (counterexamples f)]
    (println (str label ": " (count requests) " requests, "
                  (count broken) " break the law"))
    (when-let [{:keys [request answer]} (first broken)]
      (println "  request:" (pr-str request))
      (println "  answer: " (pr-str answer))
      (println "  right shape?" (right-shape? answer)))))

(defn -main
  "Print how each of the two functions keeps the law."
  [& _]
  (report "sell" sell)
  (report "careless-sell" careless-sell))
