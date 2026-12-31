(ns hive-domain.compat-field-pairs
  "Contract pairs known by hand, as in `hive-domain.compat-pairs`, that read a
   field of something no type describes.")

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- v [x] [:var x])

(def without-a-type
  "Pair id -> a pair that does not fit, since 0.5 is above 0 and below 1.
   `:paths` are the fields read, `:halves` the halves that read one."
  (let [field [:get (v :x) :n]
        records [{:n 0.5} {:n 1}]
        rows {:p/rows {:schema [:enum {0 0.5 1 1} {0 1 1 1}]}}
        each (fn [op bound] [:every [:k 0 2] [op [:get (v :x) (v :k)] bound]])]
    {:in-the-precondition
     {:why "the call x = {:n 0.5}" :paths [[:x :n]] :halves #{:pre}
      :required {:params [:x] :pre [:> field 0]}
      :provided {:params [:x] :pre [:>= field 1]}
      :domain {:x records}}

     :in-the-postcondition
     {:why "the call x = {:n 0.5}" :paths [[:x :n]] :halves #{:pre :post}
      :required {:params [:x] :pre [:> field 0] :post [:>= field 1]}
      :provided {:params [:x]}
      :domain {:x records}}

     :in-the-answer
     {:why "the call x = {:n 0.5} answers 0.5" :paths [[:x :n]] :halves #{:pre :post}
      :required {:params [:x] :pre [:> field 0] :post [:>= (v :result) 1]}
      :provided {:params [:x] :post [:= (v :result) field]}
      :domain {:x records :result [0.5 1]}}

     :of-a-result-without-an-output
     {:why "the answer {:n 0.5}" :paths [[:result :n]] :halves #{:post}
      :required {:params [] :post [:>= [:get (v :result) :n] 1]}
      :provided {:params [] :post [:> [:get (v :result) :n] 0]}
      :domain {:result records}}

     :of-a-state-variable
     {:why "the provider leaves s = {:n 0.5}" :paths [[:s :n]] :halves #{:post}
      :required {:params [] :frame #{:s} :post [:>= [:get (v :s) :n] 1]}
      :provided {:params [] :frame #{:s} :post [:> [:get (v :s) :n] 0]}
      :domain {:s records}}

     :under-a-key-a-quantifier-binds
     {:why "the call x = {0 0.5, 1 1}" :paths [[:x 0] [:x 1]] :halves #{:pre}
      :required {:params [:x] :pre (each :> 0)}
      :provided {:params [:x] :pre (each :>= 1)}
      :domain {:x [{0 0.5 1 1}]}}

     :of-a-member-under-a-key-a-quantifier-binds
     {:why "the call x = {0 0.5, 1 1}, a member of its type"
      :paths [[:x 0] [:x 1]] :halves #{:pre}
      :required {:params {:x :p/rows} :types rows :pre (each :> 0)}
      :provided {:params {:x :p/rows} :types rows :pre (each :>= 1)}
      :domain {:x [{0 0.5 1 1}]}}

     :below-a-field
     {:why "the call x = {:a {:n 0.5}}" :paths [[:x :a :n]] :halves #{:pre}
      :required {:params [:x] :pre [:> [:get [:get (v :x) :a] :n] 0]}
      :provided {:params [:x] :pre [:>= [:get [:get (v :x) :a] :n] 1]}
      :domain {:x [{:a {:n 0.5}} {:a {:n 1}}]}}

     :of-a-state-variable-before-the-call
     {:why "s was {:n 0.5}" :paths [[:old/s :n]] :halves #{:post}
      :required {:params [] :frame #{:s} :post [:>= [:get (v :old/s) :n] 1]}
      :provided {:params [] :frame #{:s} :post [:> [:get (v :old/s) :n] 0]}
      :domain {:old/s records}}}))

(def with-a-type
  "Pair id -> a pair that fits and reads fields whose type says they are
   integers, with the `:bounds` of both halves."
  (let [positive [:int {:min 1}]
        row {:p/row {:schema [:map [:n :int]]}}
        short-entry {:p/short {:schema [:map :p/pos [:m :int]]} :p/pos {:schema positive}}
        each (fn [ks op bound] [:every [:k [:literal ks]] [op [:get (v :x) (v :k)] bound]])]
    {:typed-by-the-caller-alone
     {:bounds [{} {}]
      :required {:params {:x :p/row} :types row :pre [:> [:get (v :x) :n] 0]}
      :provided {:params [:x] :pre [:>= [:get (v :x) :n] 1]}}

     :of-the-result
     {:bounds [{} {}]
      :required {:post [:> [:get (v :result) :n] 0]}
      :provided {:output :p/row :types row :post [:>= [:get (v :result) :n] 1]}}

     :beside-an-entry-that-is-a-type-id-alone
     {:bounds [{} {}]
      :required {:params {:x :p/short} :types short-entry :pre [:> [:get (v :x) :m] 0]}
      :provided {:params {:x :p/short} :types short-entry :pre [:>= [:get (v :x) :m] 1]}}

     :of-an-entry-that-is-a-type-id-alone
     {:bounds [{[:x :p/pos] {:min 1}} {}]
      :required {:params {:x :p/short} :types short-entry}
      :provided {:params {:x :p/short} :types short-entry :pre [:> [:get (v :x) :p/pos] 0]}}

     :under-a-key-a-quantifier-binds
     {:bounds [{} {}]
      :required {:params {:x :p/two} :types {:p/two {:schema [:map [:n :int] [:m :int]]}}
                 :pre (each [:n :m] :> 0)}
      :provided {:params {:x :p/two} :pre (each [:n :m] :>= 1)}}

     :bounded-under-a-key-a-quantifier-binds
     {:bounds [{[:x :n] {:min 1} [:x :m] {:min 1}} {}]
      :required {:params {:x :p/two} :types {:p/two {:schema [:map [:n positive] [:m positive]]}}}
      :provided {:params {:x :p/two} :pre (each [:n :m] :>= 1)}}}))
