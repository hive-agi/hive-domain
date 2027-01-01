(ns hive-domain.compat-named-pairs
  "Contract pairs known by hand, as in `hive-domain.compat-pairs`, whose names
   have a namespace.

   The value of `:a/n` before the call is written `:old.a/n`, or `:old/n`, which
   is also the old value of a variable `:n`. The pairs of `misnamed` are wrong
   whichever of the two is meant."
  (:require [hive-domain.compat-pairs :as pairs]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- v [x] [:var x])

(def ^:private types
  (assoc pairs/types :p/high {:schema [:int {:min 2 :max 3}]}))

(defn- side [params & {:as more}]
  (merge {:params params :types types} more))

(defn- old-value-pairs
  "The pairs whose parameter `:a/n` the call changes; `old` is the name of its
   value before the call."
  [old]
  (let [caller (side {:a/n :p/mid} :pre [:>= (v :a/n) 2] :post [:>= (v :a/n) 2])
        one-less [:= (v :a/n) [:- (v old) 1]]
        domain {:a/n (range 0 4) old (range 0 5)}]
    {:decrement
     {:why "the call 2 leaves 1"
      :required caller
      :provided (side {:a/n :p/mid} :post one-less)
      :domain domain}

     :set-to-zero
     {:why "the call 2 leaves 0"
      :required caller
      :provided (side {:a/n :p/mid} :post [:and [:= (v :a/n) 0] [:>= (v old) 0]])
      :domain domain}

     :mapped-from-a-plain-name
     {:why "the call 2 leaves 1"
      :required (side {:n :p/mid} :pre [:>= (v :n) 2] :post [:>= (v :n) 2])
      :provided (side {:a/n :p/mid} :post one-less)
      :param-map {:n :a/n}
      :domain domain}

     :bounded-by-its-type
     {:why "the call 2 leaves 1"
      :required (side {:a/n :p/high} :post [:>= (v :a/n) 2])
      :provided (side {:a/n :p/high} :post one-less)
      :domain {:a/n [2 3] old [2 3 4]}}

     :old-value-only-the-caller-reads
     {:why "the caller speaks of a change, and the provider may leave 0"
      :required (side {:a/n :p/mid} :pre [:>= (v :a/n) 2]
                      :post [:and [:>= (v :a/n) 2] [:= (v old) (v old)]])
      :provided (side {:a/n :p/mid})
      :domain domain}}))

(defn- old-parameter-pairs
  "The pairs with a parameter called `old`, the name of the value of `state`
   before the call."
  [old state]
  (let [domain {old (range 0 4) state (range 0 4) :x (range 0 4)}
        set-to-it [:= (v state) (v old)]]
    {:parameter-named-like-an-old-value
     {:why "the call 2 while the state is 0 leaves 0"
      :required (side {old :p/mid} :frame #{state} :pre [:>= (v old) 2]
                      :post [:>= (v state) 2])
      :provided (side {old :p/mid} :frame #{state} :post set-to-it)
      :domain domain}

     :parameter-named-like-an-old-value-bounded-by-its-type
     {:why "the call 2 while the state is 0 leaves 0"
      :required (side {old :p/high} :frame #{state} :post [:>= (v state) 2])
      :provided (side {old :p/high} :frame #{state} :post set-to-it)
      :domain (assoc domain old [2 3])}

     :old-value-given-as-a-parameter
     {:why "the call x = 2 while the state is 0 leaves 0"
      :required (side {:x :p/mid} :frame #{state} :pre [:>= (v :x) 2] :post [:>= (v state) 2])
      :provided (side {old :p/mid} :frame #{state} :post set-to-it)
      :param-map {:x old}
      :domain domain}}))

(def misnamed
  "Pair id -> a pair no provider may stand in for. The namespace of the id is
   that of the old value."
  (into {}
        (for [[spelling found] [["old" (merge (old-value-pairs :old/n)
                                              (old-parameter-pairs :old/n :n))]
                                ["old.a" (merge (old-value-pairs :old.a/n)
                                                (old-parameter-pairs :old.a/n :a/n))]]
              [id pair] found]
          [(keyword spelling (name id)) pair])))

(def ^:private spellings
  "Spelling -> a variable and the name of its value before the call."
  {"plain" [:n :old/n] "full" [:a/n :old.a/n] "short" [:a/n :old/n]})

(defn- spelled
  "The pairs `pairs-of` makes of each spelling, the spelling as the namespace of
   the id."
  [pairs-of]
  (into {} (for [[spelling [n old]] spellings, [id pair] (pairs-of n old)]
             [(keyword spelling (name id)) pair])))

(defn- misplaced-pairs
  "The pairs with a state variable `n` that could be taken for a result."
  [n old]
  (let [wants-two {:params {} :post [:>= (v :result) 2]}
        grows [:>= (v n) (v old)]]
    {:state-the-provider-speaks-of
     {:why "the provider leaves n = 2 and answers 0"
      :required wants-two
      :provided {:params {} :post [:and grows [:>= (v n) 2]]}}

     :state-the-provider-counts-up
     {:why "the provider leaves n = 2 and answers 0"
      :required (side {:by :p/mid} :pre [:>= (v :by) 2] :post [:>= (v :result) 2])
      :provided (side {:by :p/mid} :post [:and [:>= (v old) 0] [:= (v n) [:+ (v old) (v :by)]]])
      :domain {:by (range 0 4) :result (range 0 4) n (range 0 4) old (range 0 4)}}

     :state-the-caller-speaks-of
     {:why "the provider answers 0 and leaves n = -1 where it was 0"
      :required {:params {} :post grows}
      :provided {:params {} :post [:>= (v :result) (v old)]}}

     :state-one-side-knows
     {:why "the caller speaks of the state n, the provider of its answer n"
      :required {:params {} :post grows}
      :provided {:params {} :post [:>= (v n) 0]}}

     :state-with-its-old-value-in-the-precondition
     {:why "the provider leaves n = 2 and answers 0"
      :required wants-two
      :provided {:params {} :pre [:= (v old) (v old)] :post [:>= (v n) 2]}}

     :state-with-its-old-value-in-the-map
     {:why "the provider leaves n = 2 and answers 0"
      :required wants-two
      :provided {:params {} :post [:>= (v n) 2]}
      :param-map {:old/z old}}

     :state-an-effect-assigns
     {:why "the provider leaves n = 2 and answers 0"
      :required wants-two
      :provided {:params {} :effect {n 2} :post [:>= (v n) 2]}}

     :state-an-effect-reads
     {:why "the provider finds n = 2 and answers 0"
      :required wants-two
      :provided {:params {} :effect {:z (v n)} :post [:>= (v n) 2]}}

     :state-under-another-name-with-the-old-value-of-this-one
     {:why "the provider leaves s = 0 where n was 0 and s was 1"
      :required {:params {} :frame #{n} :post grows}
      :provided {:params {} :frame #{:s} :post [:>= (v :s) (v old)]}
      :param-map {n :s}}}))

(def misplaced
  "Pair id -> a pair no provider may stand in for, where a name that is state, or
   may be, is the only one left to be the result."
  (assoc (spelled misplaced-pairs)
         :state-another-namespace-hides
         {:why "the caller changes n, and the provider may mean it by a/n"
          :required {:params {} :frame #{:n} :post [:>= (v :result) 2]}
          :provided {:params {} :post [:>= (v :a/n) 2]}}

         :two-names-left
         {:why "one of n and m is the answer, and nothing says which"
          :required {:params {} :post [:>= (v :result) 2]}
          :provided {:params {} :post [:and [:>= (v :n) 2] [:>= (v :m) 0]]}}

         :one-old-value-of-two-variables
         {:why "old/n is the value of a/n or of b/n"
          :required {:params {} :post [:>= (v :result) 2]}
          :provided {:params {} :post [:and [:>= (v :a/n) 2] [:>= (v :b/n) (v :old/n)]]}}))

(defn- placed-pairs
  "Compatible pairs whose names have one clear role each."
  [n old]
  (let [by (fn [post] (side {:by :p/mid} :post post))
        counts {:params {} :frame #{n} :post [:= (v n) [:+ (v old) 1]]}]
    {:state-on-both-sides
     {:required {:params {} :frame #{n} :post [:>= (v n) (v old)]} :provided counts}

     :state-under-two-names
     {:required {:params {} :frame #{:s} :post [:>= (v :s) (v :old/s)]}
      :provided counts :param-map {:s n :old/s old}}

     :result-of-that-name
     {:required (by [:>= (v :result) 0]) :provided (by [:= (v n) (v :by)])
      :domain {:by (range 0 4)}}

     :result-of-that-name-on-both-sides
     {:required (by [:>= (v n) 0]) :provided (by [:= (v n) (v :by)])
      :domain {:by (range 0 4)}}

     :result-beside-that-state
     {:required {:params {} :post [:>= (v :result) 2]}
      :provided {:params {} :post [:and [:= (v :result) 2] [:>= (v n) (v old)]]}}}))

(def compatible
  "Pair id -> a compatible pair near one of `misnamed` or `misplaced`."
  (assoc (spelled placed-pairs)
         :parameter-with-a-namespace
         {:required (side {:a/n :p/mid} :pre [:>= (v :a/n) 2] :post [:>= (v :result) 2])
          :provided (side {:a/n :p/mid} :post [:= (v :result) (v :a/n)])
          :domain {:a/n (range 0 4) :result (range 0 4)}}))

(def refused-although-compatible
  "Pair id -> a pair that fits when `:old/n` is the value of `:n`, and is refused
   with `:parameter-is-state`, because it may be that of the parameter `:a/n`."
  {:state-of-that-name-beside-it
   {:required (side {:a/n :p/mid} :frame #{:n} :pre [:>= (v :a/n) 2]
                    :post [:and [:>= (v :a/n) 2] [:>= (v :n) (v :old/n)]])
    :provided (side {:a/n :p/mid} :frame #{:n} :post [:= (v :n) [:+ (v :old/n) 1]])
    :domain {:a/n (range 0 4)}}

   :state-of-that-name-without-a-frame
   {:required (side {:a/n :p/mid} :pre [:>= (v :a/n) 2]
                    :post [:and [:>= (v :a/n) 2] [:>= (v :n) (v :old/n)]])
    :provided (side {:a/n :p/mid} :post [:= (v :n) (v :old/n)])
    :domain {:a/n (range 0 4)}}})
