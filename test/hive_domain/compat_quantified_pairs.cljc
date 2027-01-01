(ns hive-domain.compat-quantified-pairs
  "Contract pairs known by hand, as in `hive-domain.compat-pairs`, whose
   assertions quantify over the fields of a value.")

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- v [x] [:var x])

(defn- each
  "`op` holds between every one of the fields `:r` and `:g` of `x` and `bound`."
  [op x bound]
  [:every [:k [:literal [:r :g]]] [op [:get (v x) (v :k)] bound]])

(def ^:private digit [:int {:min 0 :max 9}])

(def ^:private types
  {:p/digits {:schema [:map [:r digit] [:g digit]]}
   :p/half-open {:schema [:map [:r digit] [:g :int]]}
   :p/digit {:schema digit}
   :p/int {:schema :int}})

(defn- given
  "A side that takes an `x` of the type `type-id`."
  [type-id more]
  (merge {:types types :params {:x type-id}} more))

(defn- answered
  "A side that answers a value of the type `type-id`."
  [type-id post]
  {:types types :output type-id :post post})

(def refused
  "Pair id -> a pair that does not fit, with the `:refusals` of its halves: what
   it says under a quantifier contradicts its types or the other side."
  (let [red [:get (v :x) :r]
        no-end [nil {:reason :no-possible-end}]
        no-call [{:reason :no-possible-call} nil]
        wants-one {:post [:>= (v :result) 1]}
        answers-zero (fn [more] {:post [:and [:= (v :result) 0] more]})]
    {:the-promise-limits-what-the-caller-gives
     {:why "the call x = {:r 5 :g 5} answers 0" :refusals no-end
      :required (given :p/digits (assoc wants-one :pre (each :>= :x 5)))
      :provided (given :p/digits (answers-zero (each :<= :x 4)))}

     :only-the-caller-quantifies
     {:why "the call x = {:r 5 :g 5} answers 0" :refusals no-end
      :required (given :p/digits (assoc wants-one :pre (each :>= :x 5)))
      :provided (given :p/digits (answers-zero [:<= red 4]))}

     :only-the-provider-quantifies
     {:why "the call x = {:r 5 :g 5} answers 0" :refusals no-end
      :required (given :p/digits (assoc wants-one :pre [:>= red 5]))
      :provided (given :p/digits (answers-zero (each :<= :x 4)))}

     :the-promise-lies-past-its-type
     {:why "the answer {:r 9 :g 9}" :refusals no-end
      :required (answered :p/digits (each :>= :result 100))
      :provided (answered :p/digits (each :>= :result 10))}

     :the-call-lies-past-its-type
     {:why "no x has a field above 9" :refusals no-call
      :required (given :p/digits {:pre (each :> :x 9)})
      :provided (given :p/digits {:pre [:>= red 100]})}

     :the-call-lies-past-its-type-in-one-field
     {:why "no x has an :r above 9" :refusals no-call
      :required (given :p/half-open {:pre (each :> :x 9)})
      :provided (given :p/half-open {:pre [:>= red 100]})}

     :the-promise-lies-past-its-type-in-one-field
     {:why "the answer {:r 9 :g 9}" :refusals no-end
      :required (answered :p/half-open (each :>= :result 100))
      :provided (answered :p/half-open (each :>= :result 10))}

     :the-call-lies-past-its-type-beside-an-open-name
     {:why "no x is above 9" :refusals no-call
      :required {:types types :params {:x :p/digit :y :p/int}
                 :pre [:every [:k 0 2] [:and [:> (v :x) 9] [:> (v :y) (v :k)]]]}
      :provided {:types types :params {:x :p/digit :y :p/int} :pre [:>= (v :x) 100]}}}))

(def fitting
  "Pair id -> a pair that fits."
  {:the-answer-is-a-field-the-caller-bounds
   {:required (given :p/digits {:pre (each :>= :x 5) :post [:>= (v :result) 5]})
    :provided (given :p/digits {:post [:= (v :result) [:get (v :x) :r]]})}

   :the-promise-leaves-some-of-the-calls
   {:required (given :p/digits {:pre (each :>= :x 5) :post [:>= (v :result) 0]})
    :provided (given :p/digits {:post [:and [:= (v :result) 0] (each :<= :x 5)]})}})
