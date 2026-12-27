(ns hive-domain.examples.bazaar
  "Bazaar vertical slice: one DomainSpec plus a real operation implementation."
  (:require [hive-domain.core :as domain]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn apply-payment
  "Apply a positive payment, capped at the installment's due amount."
  [{:bazaar.payment/keys [parcela amount-cents]}]
  (let [due-cents  (:bazaar.parcela/due-cents parcela)
        paid-cents (:bazaar.parcela/paid-cents parcela)
        next-paid  (min due-cents (+ paid-cents amount-cents))
        status     (cond
                     (= next-paid due-cents) :pago
                     (pos? next-paid)         :parcialmente-pago
                     :else                    :pendente)]
    (assoc parcela
           :bazaar.parcela/paid-cents next-paid
           :bazaar.parcela/status status)))

(def spec
  {:domain/id :bazaar/v1
   :domain/version "0.1.0-prototype"

   :types
   {:bazaar/money
    {:doc "Integer minor-unit money; prototype currency is BRL."
     :schema
     [:map {:closed true}
      [:bazaar.money/cents [:int {:min 0 :max 1000000000000}]]
      [:bazaar.money/currency [:= "BRL"]]]
     :wire
     {:proto {:message "Money"
              :fields {:bazaar.money/cents 1
                       :bazaar.money/currency 2}}}}

    :bazaar/parcela-status
    {:schema
     [:enum :pendente :atrasado :parcialmente-pago :pago :cancelado]
     :wire
     {:proto {:enum "ParcelaStatus"
              :values {:pendente 1
                       :atrasado 2
                       :parcialmente-pago 3
                       :pago 4
                       :cancelado 5}}}}

    :bazaar/parcela
    {:schema
     [:map {:closed true}
      [:bazaar.parcela/due-cents [:int {:min 0 :max 1000000000000}]]
      [:bazaar.parcela/paid-cents [:int {:min 0 :max 1000000000000}]]
      [:bazaar.parcela/status :bazaar/parcela-status]]
     :wire
     {:proto {:message "Parcela"
              :fields {:bazaar.parcela/due-cents 1
                       :bazaar.parcela/paid-cents 2
                       :bazaar.parcela/status 3}
              :reserved #{4}}}}

    :bazaar/payment-command
    {:schema
     [:map {:closed true}
      [:bazaar.payment/parcela :bazaar/parcela]
      [:bazaar.payment/amount-cents [:int {:min 1 :max 1000000000000}]]]
     :wire
     {:proto {:message "ApplyPaymentCommand"
              :fields {:bazaar.payment/parcela 1
                       :bazaar.payment/amount-cents 2}}}}}

   :operations
   {:bazaar/apply-payment
    {:doc "Apply one payment and return the updated installment."
     :input :bazaar/payment-command
     :output :bazaar/parcela
     :handler 'hive-domain.examples.bazaar/apply-payment
     :law :bazaar/payment-conserved}}

   :laws
   {:bazaar/payment-conserved
    {:kind :relation
     :params {:input :bazaar/payment-command
              :output :bazaar/parcela}
     :assert
     [:and
      [:=
       [:get [:var :output] :bazaar.parcela/paid-cents]
       [:min
        [:get
         [:get [:var :input] :bazaar.payment/parcela]
         :bazaar.parcela/due-cents]
        [:+
         [:get
          [:get [:var :input] :bazaar.payment/parcela]
          :bazaar.parcela/paid-cents]
         [:get [:var :input] :bazaar.payment/amount-cents]]]]
      [:<=
       [:get [:var :output] :bazaar.parcela/paid-cents]
       [:get
        [:get [:var :input] :bazaar.payment/parcela]
        :bazaar.parcela/due-cents]]
      [:=
       [:get [:var :output] :bazaar.parcela/status]
       [:if
        [:=
         [:get [:var :output] :bazaar.parcela/paid-cents]
         [:get
          [:get [:var :input] :bazaar.payment/parcela]
          :bazaar.parcela/due-cents]]
        :pago
        [:if
         [:>
          [:get [:var :output] :bazaar.parcela/paid-cents]
          0]
         :parcialmente-pago
         :pendente]]]]
     :targets #{:sample :ansatz}}

    :bazaar/nonnegative-balance
    {:kind :invariant
     :params {:state :bazaar/parcela}
     :assert
     [:>=
      [:-
       [:get [:var :state] :bazaar.parcela/due-cents]
       [:get [:var :state] :bazaar.parcela/paid-cents]]
      0]
     :targets #{:ansatz :stateful :recife}}

    :bazaar/eventually-settled
    {:kind :liveness
     :params {:state :bazaar/parcela}
     :assert
     [:in
      [:get [:var :state] :bazaar.parcela/status]
      #{:pago :cancelado}]
     :targets #{:recife}}}

   :machines
   {:bazaar/parcela-machine
    {:state :bazaar/parcela
     :initial {:bazaar.parcela/due-cents 10000
               :bazaar.parcela/paid-cents 0
               :bazaar.parcela/status :pendente}
     :commands
     {:pay {:input :bazaar/payment-command
            :operation :bazaar/apply-payment}}
     :invariants [:bazaar/nonnegative-balance]
     :liveness [:bazaar/eventually-settled]}}})

(defn compile-spec
  "Compile the fixture on demand; avoids global registry work at ns load."
  []
  (domain/compile-domain spec))
