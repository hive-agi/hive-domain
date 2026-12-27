(ns box-office
  "A box office that sells five seats, one at a time. The `prove` task of
   hive-domain reads this file as data; see the README beside it.")

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def spec
  {:domain/id :tickets/v1
   :types
   {:tickets/hall    [:map {:closed true}
                      [:free [:int {:min 0 :max 5}]]
                      [:sold [:int {:min 0 :max 5}]]]
    :tickets/nothing [:map {:closed true}]
    :tickets/order   [:map {:closed true}
                      [:seats [:int {:min 1 :max 5}]]
                      [:price [:int {:min 1 :max 9}]]]
    :tickets/bill    [:map {:closed true}
                      [:total [:int {:min 0 :max 45}]]]}
   :operations
   {:tickets/charge {:input  :tickets/order
                     :output :tickets/bill
                     :law    :tickets/total-is-seats-times-price}}
   :laws
   {;; In every state: no seat is lost.
    :tickets/seats-add-up
    {:kind   :invariant
     :params {:state :tickets/hall}
     :assert [:= [:+ [:get [:var :state] :free] [:get [:var :state] :sold]] 5]}
    ;; At some point: the hall is sold out.
    :tickets/sold-out-in-the-end
    {:kind   :liveness
     :params {:state :tickets/hall}
     :assert [:= [:get [:var :state] :free] 0]}
    ;; For every order: the total is seats times price.
    :tickets/total-is-seats-times-price
    {:kind   :relation
     :assert [:= [:get [:var :output] :total]
                 [:* [:get [:var :input] :seats] [:get [:var :input] :price]]]}}
   :machines
   {:tickets/box-office
    {:state      :tickets/hall
     :initial    {:free 5 :sold 0}
     :terminal   [:= [:get [:var :state] :free] 0]
     :invariants [:tickets/seats-add-up]
     :liveness   [:tickets/sold-out-in-the-end]
     :transitions
     {:tickets/sell-one
      {:id           :tickets/sell-one
       :state        :tickets/hall
       :input        :tickets/nothing
       :input-domain [{}]
       :fairness     :weak
       :guard        [:> [:get [:var :state] :free] 0]
       :updates      {:free [:- [:get [:var :state] :free] 1]
                      :sold [:+ [:get [:var :state] :sold] 1]}}}}}})
