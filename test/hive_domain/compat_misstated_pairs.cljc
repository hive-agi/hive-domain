(ns hive-domain.compat-misstated-pairs
  "Contract pairs known by hand, as in `hive-domain.compat-pairs`, where one
   side is wrong in itself.")

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- v [x] [:var x])

(def refused
  "Pair id -> a pair that must not be accepted, with the `:refusal` of both
   halves."
  (let [reserved {:reason :reserved-type-id :type :hive-domain/untyped}
        bit {:hive-domain/untyped {:schema [:int {:min 0 :max 1}]}}
        row {:hive-domain/untyped {:schema [:map [:n :int]]}}]
    {:the-provider-defines-the-reserved-id
     {:why "the call x = 0.5" :refusal reserved
      :required {:types {:t/r {:schema :double}} :params {:x :t/r}}
      :provided {:types bit :params {:x :hive-domain/untyped}}}

     :the-caller-defines-the-reserved-id
     {:why "the call x = {:n 0.5}" :refusal reserved
      :required {:types row :params [:x] :pre [:> [:get (v :x) :n] 0]}
      :provided {:params [:x] :pre [:>= [:get (v :x) :n] 1]}}

     :the-effect-of-the-provider-is-no-map
     {:why "it says that n changes, and n is no result"
      :refusal {:reason :effect-not-a-map :side :provided}
      :required {:post [:>= (v :result) 1]}
      :provided {:effect [:n] :post [:>= (v :n) 1]}}

     :the-effect-of-the-caller-is-no-map
     {:why "what it assigns is not said" :refusal {:reason :effect-not-a-map :side :required}
      :required {:effect #{:n}}
      :provided {}}}))

(def outside-the-frame
  "Pair id -> a provider whose `:effect` assigns what the caller holds unchanged,
   with the `:variables` the refusal of the post half names."
  {:assigned-beside-its-own-frame
   {:why "the provider sets k" :variables [:k]
    :required {:frame #{:n}}
    :provided {:frame #{:n} :effect {:k 1}}}

   :assigned-beside-a-mapped-frame
   {:why "the provider sets k" :variables [:k]
    :required {:frame #{:n}}
    :provided {:frame #{:m} :effect {:k 1}}
    :param-map {:n :m}}

   :assigned-beside-an-empty-frame
   {:why "the provider sets j and k" :variables [:j :k]
    :required {:frame #{}}
    :provided {:frame #{} :effect {:k 1 :j 2}}}

   :left-in-the-frame-beside-an-effect
   {:why "the provider may set k" :variables [:k]
    :required {:frame #{:n}}
    :provided {:frame #{:n :k} :effect {:n 1}}}})

(def within-the-frame
  "Pair id -> a pair that fits: the provider assigns nothing the caller holds."
  {:assigned-inside-its-own-frame
   {:required {:frame #{:n}}
    :provided {:frame #{:n} :effect {:n 1}}}

   :assigned-where-the-caller-allows-it
   {:required {:frame #{:n :k}}
    :provided {:frame #{:n} :effect {:k 1}}}

   :assigned-for-a-caller-without-a-frame
   {:required {}
    :provided {:frame #{:n} :effect {:k 1}}}})

(def wrong-types
  "Pair id -> a pair with a type that is wrong in itself, with the `:refusals` of
   its halves."
  (let [side (fn [schema pre] {:types {:p/made {:schema schema}} :params {:x :p/made} :pre pre})
        answers (fn [schema] {:types {:p/made {:schema schema}} :output :p/made})
        high [:int {:min 100 :max 200}]
        above (fn [field] [:> [:get (v :x) field] 0])
        from-one (fn [field] [:>= [:get (v :x) field] 1])
        undefined {:reason :undefined-type :type :p/made}
        no-field (fn [field] [{:reason :path-not-an-integer :paths [[:x field]]} nil])]
    {:without-a-schema
     {:why "the call x = 0.5" :refusals [undefined undefined]
      :required {:types {:p/made {:type :double}} :params {:x :p/made}}
      :provided {:types {:p/made {:type [:int {:min 0 :max 1}]}} :params {:x :p/made}}}

     :with-a-misspelt-schema
     {:why "the answer 0.5" :refusals [undefined undefined]
      :required {:types {:p/made {:shema [:int {:min 0 :max 1}]}} :output :p/made}
      :provided {:types {:p/made {:shema :double}} :output :p/made}}

     :an-answer-without-values
     {:why "nothing is between 9 and 0" :refusals [nil {:reason :no-possible-end}]
      :required (answers high)
      :provided (answers [:int {:min 9 :max 0}])}

     :an-answer-whose-parts-exclude-each-other
     {:why "nothing is above 4 and below 2" :refusals [nil {:reason :no-possible-end}]
      :required (answers high)
      :provided (answers [:and [:int {:min 5}] [:int {:max 1}]])}

     :a-parameter-without-values
     {:why "there is no call" :refusals [{:reason :no-possible-call} nil]
      :required (side [:int {:min 9 :max 0}] true)
      :provided (side high true)}

     :a-field-named-by-a-type-of-malli
     {:why "Malli refuses the form" :refusals (no-field :int)
      :required (side [:map :int] (above :int))
      :provided (side [:map :int] (from-one :int))}

     :a-field-declared-twice
     {:why "the call x = {:n 0.5}" :refusals (no-field :n)
      :required (side [:map [:n :int] [:n :double]] (above :n))
      :provided (side [:map [:n :int] [:n :double]] (from-one :n))}

     :a-field-declared-twice-beside-a-title
     {:why "the call x = {:n 0.5}" :refusals (no-field :n)
      :required (side [:map {:title "t"} [:n :int] [:n :double]] (above :n))
      :provided (side [:map {:title "t"} [:n :int] [:n :double]] (from-one :n))}}))
