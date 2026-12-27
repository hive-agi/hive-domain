(ns hive-domain.examples.state-machine
  "A state machine with declared ends: the life of an order.

   An order is a draft. A draft is paid or cancelled. A paid order is shipped.
   After `:shipped` and `:cancelled` nothing more can happen, and the machine
   says so under `:terminal`.

   `check` walks through the states the machine can reach, at most 10000 of
   them. A state with no way out is accepted only where `:terminal` holds.
   Everywhere else it is a dead end, and the domain is refused. A machine with
   more states is not walked to the end: `check` then answers `:status
   :incomplete` for it, and does not refuse it.

   Run it from the root of the repository:

     clojure -M:dev -m hive-domain.examples.state-machine"
  (:require [hive-domain.core :as domain]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- step
  "A transition that takes an order from status `from` to status `to`."
  [id from to]
  {:id id
   :state :order/state
   :input :order/nothing
   :input-domain [{}]
   :guard [:= [:get [:var :state] :status] from]
   :updates {:status to}})

(def spec
  "The order machine. `:guard` says when a step may happen, `:updates` says
   what it changes, `:terminal` says where the machine may stop."
  {:domain/id :order/v1
   :types
   {:order/state   [:map {:closed true}
                    [:status [:enum :draft :paid :shipped :cancelled]]]
    :order/nothing [:map {:closed true}]}
   :machines
   {:order/life
    {:state    :order/state
     :initial  {:status :draft}
     :terminal [:in [:get [:var :state] :status] #{:shipped :cancelled}]
     :transitions
     {:order/pay    (step :order/pay :draft :paid)
      :order/ship   (step :order/ship :paid :shipped)
      :order/cancel (step :order/cancel :draft :cancelled)}}}})

(def forgot-cancelled
  "The same machine, whose author forgot that a cancelled order is finished."
  (assoc-in spec [:machines :order/life :terminal]
            [:= [:get [:var :state] :status] :shipped]))

(def no-end
  "The same machine without `:terminal`."
  (update-in spec [:machines :order/life] dissoc :terminal))

(defn dead-ends
  "The states where the machine of `domain-spec` stops but may not."
  [domain-spec]
  (get-in (domain/check domain-spec)
          [:undeclared-dead-ends :order/life :states]))

(defn- report
  [label domain-spec]
  (println (str label ":") (if (:valid? (domain/check domain-spec)) "valid" "refused"))
  (doseq [state (dead-ends domain-spec)]
    (println "  dead end:" (pr-str state))))

(defn -main
  "Print what `check` says about the three machines."
  [& _]
  (report "both ends declared" spec)
  (report "cancelled forgotten" forgot-cancelled)
  (report "no end declared" no-end))
