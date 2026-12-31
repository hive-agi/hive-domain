(ns hive-domain.step-law
  "The value of a law checked on a transition, at one step of it.

   A law can have no value at a step: `[:<= [:get [:var :state] :n] 2]` where
   the optional field `:n` is absent compares nil with a number, which raises.
   That is neither a law that holds nor one that is broken, so it is a refusal
   that names the law, the step and the paths that read nil there. The rewrite
   is a law that says what holds without the field, such as
   `[:implies [:not= n nil] ...]` or `[:and [:not= n nil] ...]`."
  (:require [hive-domain.expr :as expr]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def Outcome
  "What an expression answers at a step. `:nil-paths` are the paths it reads
   that are nil there, empty when it raised for another reason."
  [:or [:enum :holds :fails]
   [:map {:closed true} [:nil-paths [:vector [:vector :any]]]]])

(defn- nil-paths [expression environment]
  (filterv #(nil? (get-in environment %)) (expr/read-paths expression)))

(defn reader
  "`(fn [environment])` answering the `outcome` of `expression` there. The
   expression is validated once, at the first environment, so a malformed one
   that is never asked does not throw."
  [expression]
  (let [holds? (delay (expr/compile-predicate expression))]
    (fn [environment]
      (try (if (@holds? environment) :holds :fails)
           (catch #?(:clj clojure.lang.ExceptionInfo :cljs ExceptionInfo) e (throw e))
           (catch #?(:clj Exception :cljs :default) _
             {:nil-paths (nil-paths expression environment)})))))

(defn outcome
  "`:holds` or `:fails`, as `hive-domain.expr/holds?` reads `expression` in
   `environment`, or `{:nil-paths [..]}` when it has no value there. A
   malformed expression throws as it does everywhere."
  [expression environment]
  ((reader expression) environment))

(defn holds?
  "Whether the step law `law-id`, `relation` being its entry in
   `hive-domain.law-parameter/relations`, holds at the step from `state` under
   `input`. Throws `:hive-domain/law-not-evaluable` when it has no value
   there."
  [law-id {:keys [transition expression state-params]} state input]
  (let [environment (into {:state state :input input} (map (fn [p] [p state])) state-params)
        found (outcome expression environment)]
    (when (map? found)
      (throw (ex-info (str "Law " law-id " has no value at " transition " from "
                           (pr-str state) " under " (pr-str input)
                           "; it reads nil at " (pr-str (:nil-paths found)))
                      (merge found {:error :hive-domain/law-not-evaluable :law law-id
                                    :transition transition :state state :input input}))))
    (= :holds found)))

(m/=> reader [:=> [:cat :any] [:=> [:cat :map] Outcome]])
(m/=> outcome [:=> [:cat :any :map] Outcome])
(m/=> holds? [:=> [:cat :qualified-keyword :map :any :any] :boolean])
