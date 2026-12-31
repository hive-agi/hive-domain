(ns hive-domain.compat-pairs
  "Contract pairs whose compatibility is known by hand, as data, so the portable
   test and the kernel test judge the same ones.

   `:why` says what makes a pair of `incompatible` false: a call the caller may
   make and the provider does not take, or an answer the caller did not ask for.
   `:domain` is the bounded domain of the `:model` backend, keyed by the
   provider's names; it holds only values the source type admits.")

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- v [x] [:var x])

(def types
  "The type table both sides read, unless a pair gives a side its own."
  {:p/int {:schema :int}
   :p/low {:schema [:int {:min 0 :max 1}]}
   :p/mid {:schema [:int {:min 0 :max 3}]}
   :p/mid-too {:schema [:int {:min 0 :max 3}]}
   :p/nat {:schema 'nat-int?}
   :p/even {:schema [:and :int [:fn 'even?]]}
   :p/real {:schema :double}
   :p/any {:schema :any}
   :p/maybe-any {:schema [:maybe :any]}
   :p/text {:schema :string}
   :p/short {:schema [:string {:max 3}]}
   :p/maybe-mid {:schema [:maybe :p/mid]}
   :p/ab {:schema [:enum :a :b]}
   :p/abc {:schema [:enum :a :b :c]}
   :p/maybe-a {:schema [:maybe [:enum :a]]}
   :p/nil-first {:schema [:enum nil :a]}
   :p/nil-last {:schema [:enum :a nil]}
   :p/words {:schema [:enum "a" "b"]}
   :p/lows {:schema [:vector :p/low]}
   :p/mids {:schema [:vector :p/mid]}
   :p/rec-low {:schema [:map {:closed true} [:n :p/low]]}
   :p/rec-mid {:schema [:map {:closed true} [:n :p/mid]]}
   :p/rec-opt {:schema [:map {:closed true} [:n {:optional true} :p/mid]]}
   :p/rec-two {:schema [:map {:closed true} [:n :p/mid] [:m :p/mid]]}
   :p/rec-open {:schema [:map [:n :p/mid]]}
   :p/rec-default {:schema [:map {:closed true} [:n :int]
                            [:malli.core/default [:map-of :keyword :string]]]}
   :p/rec-m-opt {:schema [:map [:m {:optional true} :int]]}
   :p/tree {:schema [:map [:v :p/mid] [:next [:maybe :p/tree]]]}
   :p/tree-low {:schema [:map [:v :p/low] [:next [:maybe :p/tree-low]]]}
   :p/deep-low {:schema [:map {:closed true} [:in :p/rec-low]]}
   :p/deep-mid {:schema [:map {:closed true} [:in :p/rec-mid]]}})

(defn- side [params & {:as more}]
  (merge {:params params :types types} more))

(def incompatible
  "Pair id -> a pair no provider may stand in for."
  {:narrower-parameter
   {:why "the call x = 3"
    :required (side {:x :p/mid})
    :provided (side {:x :p/low} :pre [:<= (v :x) 1])
    :domain {:x (range 0 4)}}

   :two-names-on-one
   {:why "a = 0, b = 1"
    :required (side {:a :p/mid :b :p/mid} :post [:= (v :a) (v :b)])
    :provided (side {:x :p/mid})
    :param-map {:a :x :b :x}}

   :narrower-parameter-nobody-reads
   {:why "the call x = 3"
    :required (side {:x :p/mid})
    :provided (side {:x :p/low})
    :domain {:x (range 0 4)}}

   :one-type-id-two-schemas
   {:why "the call x = 3; :p/n is not the same type on both sides"
    :required {:params {:x :p/n} :types {:p/n {:schema [:int {:min 0 :max 3}]}}}
    :provided {:params {:x :p/n} :types {:p/n {:schema [:int {:min 0 :max 1}]}}}
    :domain {:x (range 0 4)}}

   :nested-id-two-schemas
   {:why "the call x = {:n 3}; the records are written alike, :p/n is not"
    :required {:params {:x :p/r} :types {:p/r {:schema [:map [:n :p/n]]}
                                         :p/n {:schema [:maybe :int]}}}
    :provided {:params {:x :p/r} :types {:p/r {:schema [:map [:n :p/n]]}
                                         :p/n {:schema :string}}}}

   :removed-case
   {:why "the call x = :c"
    :required (side {:x :p/abc})
    :provided (side {:x :p/ab})
    :domain {:x [:a :b :c]}}

   :enum-for-text
   {:why "a keyword is no string"
    :required (side {:x :p/ab})
    :provided (side {:x :p/text})}

   :text-for-enum
   {:why "the call x = \"z\""
    :required (side {:x :p/text})
    :provided (side {:x :p/words})}

   :longer-text
   {:why "the call x = \"long text\""
    :required (side {:x :p/text})
    :provided (side {:x :p/short})}

   :integer-for-text
   {:why "the call x = 1"
    :required (side {:x :p/int})
    :provided (side {:x :p/text})}

   :nil-not-taken
   {:why "the call x = nil"
    :required (side {:x :p/maybe-mid})
    :provided (side {:x :p/mid})}

   :condition-beyond-an-interval
   {:why "the call x = 1"
    :required (side {:x :p/int})
    :provided (side {:x :p/even})}

   :optional-field-becomes-required
   {:why "the call x = {}"
    :required (side {:x :p/rec-opt})
    :provided (side {:x :p/rec-mid})}

   :new-required-field
   {:why "the call x = {:n 1}"
    :required (side {:x :p/rec-mid})
    :provided (side {:x :p/rec-two})}

   :closed-against-open
   {:why "the call x = {:n 1 :other 2}"
    :required (side {:x :p/rec-open})
    :provided (side {:x :p/rec-mid})}

   :narrower-field
   {:why "the call x = {:n 3}"
    :required (side {:x :p/rec-mid})
    :provided (side {:x :p/rec-low})
    :domain {:x [{:n 0} {:n 3}]}}

   :narrower-field-two-deep
   {:why "the call x = {:in {:n 3}}"
    :required (side {:x :p/deep-mid})
    :provided (side {:x :p/deep-low})
    :domain {:x [{:in {:n 0}} {:in {:n 3}}]}}

   :narrower-element
   {:why "the call x = [3]"
    :required (side {:x :p/mids})
    :provided (side {:x :p/lows})}

   :reals-into-an-untyped-provider
   {:why "the call x = 0.5 meets x > 0 and not x >= 1"
    :required (side {:x :p/real} :pre [:> (v :x) 0])
    :provided {:params [:x] :pre [:>= (v :x) 1]}}

   :parameter-the-caller-never-gives
   {:why "the caller does not know y"
    :required (side {:x :p/mid})
    :provided (side {:x :p/mid :y :p/mid} :pre [:>= (v :y) 0])
    :domain {:x (range 0 4) :y (range 0 4)}}

   :parameter-the-provider-does-not-take
   {:why "the caller gives y"
    :required (side {:x :p/mid :y :p/mid})
    :provided (side {:x :p/mid})
    :domain {:x (range 0 4)}}

   :wider-output
   {:why "the answer 3"
    :required (side {} :output :p/low)
    :provided (side {} :output :p/mid)
    :domain {:result (range 0 4)}}

   :output-with-no-declared-type
   {:why "the provider does not say what it answers"
    :required (side {:x :p/mid} :output :p/ab)
    :provided (side {:x :p/mid})}

   :parameter-mapped-onto-the-result
   {:why "the answer 5 to the call a = 0"
    :required (side {:a :p/int} :post [:= (v :result) (v :a)])
    :provided {:post [:>= (v :result) 0]}
    :param-map {:a :result}}

   :result-mapped-onto-a-parameter
   {:why "the provider promises nothing of its result"
    :required (side {:x :p/mid} :post [:>= (v :result) 0])
    :provided (side {:x :p/mid} :post [:>= (v :x) 0])
    :param-map {:result :x}}

   :parameter-named-like-the-result
   {:why "the answer 1 to the call 0"
    :required (side {:result :p/mid} :pre [:>= (v :result) 0]
                    :post [:= (v :output) (v :result)])
    :provided (side {:result :p/mid} :pre [:>= (v :result) 0])
    :domain {:result (range 0 4)}}

   :old-value-is-not-the-result
   {:why "the caller speaks of the state before the call, the provider of its answer"
    :required {:params {} :post [:>= (v :old/n) 0]}
    :provided {:params {} :post [:>= (v :result) 0]}}

   :renamed-under-a-binder
   {:why "x = 0 is not at least every k below 3"
    :required (side {:x :p/mid} :post [:every [:k 0 3] [:<= (v :k) (v :x)]])
    :provided (side {:k :p/mid})
    :param-map {:x :k}
    :domain {:k (range 0 4)}}

   :output-named-among-the-parameters
   {:why "the answer 3; only as a parameter would a wider :output do no harm"
    :required (side {:output :p/low})
    :provided (side {:output :p/mid})}

   :caller-that-says-no-type
   {:why "the call x = 3"
    :required {:params [:x]}
    :provided (side {:x :p/low})
    :domain {:x (range 0 4)}}

   :state-is-not-the-result
   {:why "the caller speaks of the state n after the call, the provider of its answer"
    :required {:params [] :frame #{:n} :post [:>= (v :n) 0]}
    :provided {:params [] :frame #{:n} :post [:>= (v :result) 0]}}

   :parameter-mapped-onto-the-state
   {:why "the call a = -1 in the state n = 0"
    :required {:params [:a] :frame #{:n} :post [:>= (v :a) 0]}
    :provided {:params [] :frame #{:n} :post [:>= (v :n) 0]}
    :param-map {:a :n}}

   :frame-the-provider-leaves-out
   {:why "the provider does not say what it changes"
    :required {:params [] :frame #{}}
    :provided {:params []}}

   :wider-frame
   {:why "the provider changes n, the caller relies on it"
    :required {:params [] :frame #{}}
    :provided {:params [] :frame #{:n}}}

   ;; the two halves the module always stated
   :stronger-precondition
   {:why "the call x = 0"
    :required (side {:x :p/mid})
    :provided (side {:x :p/mid} :pre [:>= (v :x) 1])
    :domain {:x (range 0 4)}}

   :weaker-postcondition
   {:why "the answer 0"
    :required (side {:x :p/mid} :post [:>= (v :result) 1])
    :provided (side {:x :p/mid} :post [:>= (v :result) 0])
    :domain {:x (range 0 4) :result (range 0 4)}}})

(def compatible
  "Pair id -> a pair that is truly compatible."
  {:same-type
   {:required (side {:x :p/mid} :pre [:>= (v :x) 1] :post [:>= (v :result) 0])
    :provided (side {:x :p/mid} :pre [:>= (v :x) 0] :post [:>= (v :result) 1])
    :domain {:x (range 0 4)}}

   :wider-parameter
   {:required (side {:x :p/low})
    :provided (side {:x :p/mid} :pre [:<= (v :x) 3])
    :domain {:x (range 0 2)}}

   :parameter-the-precondition-narrows
   {:required (side {:x :p/mid} :pre [:<= (v :x) 1])
    :provided (side {:x :p/low} :pre [:<= (v :x) 1])
    :domain {:x (range 0 4)}}

   :caller-stays-in-its-own-type
   {:required (side {:x :p/low})
    :provided (side {:x :p/mid} :pre [:<= (v :x) 1])
    :domain {:x (range 0 2)}}

   :another-id-one-schema
   {:required (side {:x :p/mid})
    :provided (side {:x :p/mid-too} :pre [:<= (v :x) 3])
    :domain {:x (range 0 4)}}

   :two-names-on-two
   {:required (side {:a :p/mid :b :p/mid} :post [:= (v :a) (v :b)])
    :provided (side {:x :p/mid :y :p/mid} :post [:= (v :x) (v :y)])
    :param-map {:a :x :b :y}
    :domain {:x (range 0 4) :y (range 0 4)}}

   :swapped-names
   {:required (side {:a :p/mid :b :p/mid} :pre [:< (v :a) (v :b)])
    :provided (side {:a :p/mid :b :p/mid} :pre [:< (v :b) (v :a)])
    :param-map {:a :b :b :a}
    :domain {:a (range 0 4) :b (range 0 4)}}

   :more-cases
   {:required (side {:x :p/ab})
    :provided (side {:x :p/abc})
    :domain {:x [:a :b]}}

   :removed-case-the-caller-never-gives
   {:required (side {:x :p/abc} :pre [:not= (v :x) :c])
    :provided (side {:x :p/ab})
    :domain {:x [:a :b :c]}}

   :words-for-text
   {:required (side {:x :p/words})
    :provided (side {:x :p/text})}

   :natural-for-integer
   {:required (side {:x :p/nat})
    :provided (side {:x :p/int})
    :domain {:x (range 0 4)}}

   :nil-is-taken
   {:required (side {:x :p/mid})
    :provided (side {:x :p/maybe-mid})
    :domain {:x (range 0 4)}}

   :one-condition-on-both-sides
   {:required (side {:x :p/even})
    :provided (side {:x :p/even})}

   :required-field-becomes-optional
   {:required (side {:x :p/rec-mid})
    :provided (side {:x :p/rec-opt})}

   :wider-field
   {:required (side {:x :p/rec-low})
    :provided (side {:x :p/rec-mid})}

   :wider-element
   {:required (side {:x :p/lows})
    :provided (side {:x :p/mids})}

   :narrower-field-the-precondition-allows
   {:required (side {:x :p/rec-mid} :pre [:<= [:get (v :x) :n] 1])
    :provided (side {:x :p/rec-low})
    :domain {:x [{:n 0} {:n 3}]}}

   :narrower-parameter-the-postcondition-reads
   {:required (side {:x :p/mid} :pre [:<= (v :x) 1] :post [:<= (v :x) 1])
    :provided (side {:x :p/low})
    :domain {:x (range 0 2)}}

   :more-cases-the-provider-names
   {:required (side {:x :p/ab})
    :provided (side {:x :p/abc} :pre [:in (v :x) #{:a :b :c}])
    :domain {:x [:a :b]}}

   :case-only-the-provider-refuses
   {:required (side {:x :p/ab})
    :provided (side {:x :p/abc} :pre [:not= (v :x) :c])
    :domain {:x [:a :b]}}

   :answer-the-provider-never-gives
   {:required (side {:x :p/ab} :output :p/abc :post [:not= (v :result) :c])
    :provided (side {:x :p/abc} :output :p/ab :post [:or [:= (v :x) :c] [:= (v :result) :a]
                                                     [:= (v :result) :b]])
    :domain {:x [:a :b] :result [:a :b]}}

   :results-under-two-names
   {:required {:params [:x] :post [:>= (v :out) 0]}
    :provided {:params [:x] :post [:>= (v :ret) 1]}
    :param-map {:out :ret}}

   :narrower-output
   {:required (side {:x :p/mid} :output :p/mid)
    :provided (side {:x :p/mid} :output :p/low)
    :domain {:x (range 0 4) :result (range 0 2)}}

   :output-the-postcondition-narrows
   {:required (side {} :output :p/low)
    :provided (side {} :output :p/mid :post [:<= (v :output) 1])
    :domain {:result (range 0 4)}}

   :no-types-at-all
   {:required {:params [:x] :pre [:>= (v :x) 1] :post [:>= (v :result) 0]}
    :provided {:params [:x] :pre [:>= (v :x) 0] :post [:>= (v :result) 0]}}

   :types-on-one-side
   {:required {:params {:x :p/mid}}
    :provided (side {:x :p/mid} :pre [:<= (v :x) 3])
    :domain {:x (range 0 4)}}

   :narrower-frame
   {:required {:params [] :frame #{:n :m}}
    :provided {:params [] :frame #{:n}}}})

(def beyond-the-precondition
  "Pair id -> a pair that does not fit, where the caller's precondition speaks of
   something the call may change."
  {:state-the-call-changes
   {:why "n = 2 before the call, n = 0 after it"
    :required {:params [] :frame #{:n} :pre [:>= (v :n) 2] :post [:>= (v :n) 2]}
    :provided {:params [] :frame #{:n} :post [:>= (v :n) 0]}}

   :state-the-provider-has-no-frame-for
   {:why "without a frame the provider may change n"
    :required {:params [] :pre [:>= (v :n) 2] :post [:>= (v :n) (v :old/n)]}
    :provided {:params [] :post [:>= (v :n) 0]}}

   :parameter-only-beside-the-state
   {:why "x = 0, n = 2 before the call, n = 0 after it"
    :required (side {:x :p/mid} :frame #{:n} :pre [:>= [:+ (v :x) (v :n)] 2]
                    :post [:>= [:+ (v :x) (v :n)] 2])
    :provided (side {:x :p/mid} :frame #{:n} :post [:>= (v :n) 0])
    :domain {:x (range 0 4)}}})

(def misread
  "Pair id -> a pair no provider may stand in for, and that was once answered
   compatible because a side was read as saying less than it does. `:kind` is
   the letter of the fault in the review of round 2, `:mapped-result` for the one
   the property test found, `:right-before` for one that was always refused."
  {:untyped-caller-any-provider
   {:kind :B1 :why "the call x = 0.5"
    :required {:params [:x] :pre [:> (v :x) 0]}
    :provided (side {:x :p/any} :pre [:>= (v :x) 1])}

   :untyped-caller-maybe-any-provider
   {:kind :B1 :why "the call x = 0.5"
    :required {:params [:x] :pre [:> (v :x) 0]}
    :provided (side {:x :p/maybe-any} :pre [:>= (v :x) 1])}

   :changed-parameter
   {:kind :B2 :why "the provider leaves x = 3"
    :required (side {:x :p/low} :frame #{:x} :post [:<= (v :x) 1])
    :provided (side {:x :p/mid} :frame #{:x})
    :domain {:x (range 0 2)}}

   :changed-parameter-of-an-enum
   {:kind :B2 :why "the provider leaves x = :c"
    :required (side {:x :p/ab} :frame #{:x} :post [:not= (v :x) :c])
    :provided (side {:x :p/abc} :frame #{:x})
    :domain {:x [:a :b]}}

   :changed-parameter-told-by-its-old-value
   {:kind :B2 :why "the call x = 1 leaves x = 2"
    :required (side {:x :p/low} :post [:<= (v :x) 1])
    :provided (side {:x :p/mid} :post [:= (v :x) [:+ (v :old/x) 1]])
    :domain {:x (range 0 2)}}

   :parameter-that-is-state-on-the-other-side
   {:kind :B2 :why "the caller gives x and holds nothing of it; the provider changes it"
    :required (side {:x :p/low} :post [:<= (v :x) 1])
    :provided (side {:y :p/mid} :frame #{:y})
    :param-map {:x :y}
    :domain {:y (range 0 2)}}

   :old-value-of-a-real-parameter
   {:kind :F4 :why "n = 0.5 before the call"
    :required (side {:n :p/real} :frame #{:n} :post [:>= (v :old/n) 1])
    :provided (side {:n :p/real} :frame #{:n} :post [:> (v :old/n) 0])}

   :old-value-of-a-real-parameter-without-a-frame
   {:kind :F4 :why "n = 0.5 before the call"
    :required (side {:n :p/real} :post [:>= (v :old/n) 1])
    :provided (side {:n :p/real} :post [:> (v :old/n) 0])}

   :result-that-is-the-providers-state
   {:kind :F3 :why "the provider leaves n = -1 and answers 0"
    :required {:params [] :post [:>= (v :n) 0]}
    :provided {:params [] :frame #{:n} :post [:>= (v :result) 0]}}

   :result-mapped-onto-the-state
   {:kind :F3 :why "the provider leaves m = -1 and answers 0"
    :required {:params [] :post [:>= (v :n) 0]}
    :provided {:params [] :frame #{:m} :post [:>= (v :result) 0]}
    :param-map {:n :m}}

   :state-named-output
   {:kind :F3 :why "the provider leaves output = -1 and answers 0"
    :required {:params [] :frame #{:output} :post [:>= (v :output) 0]}
    :provided {:params [] :frame #{:output} :post [:>= (v :result) 0]}}

   :result-that-is-the-callers-state
   {:kind :F3 :why "the provider promises n >= 0, which the caller knows as state, and answers -1"
    :required {:params [] :frame #{:n} :post [:>= (v :result) 0]}
    :provided {:params [] :frame #{} :post [:>= (v :n) 0]}}

   :result-the-map-sends-elsewhere
   {:kind :mapped-result :why "the map says the caller's result is s; the provider leaves s = -1"
    :required {:params [] :post [:>= (v :result) 0]}
    :provided {:params [] :post [:>= (v :result) 0]}
    :param-map {:result :s}}

   :two-names-on-one-of-the-frame
   {:kind :F5 :why "the caller holds m; the provider changes s, which is m"
    :required {:params [] :frame #{:n} :pre [:>= (v :m) 0]}
    :provided {:params [] :frame #{:s} :pre [:>= (v :s) 0]}
    :param-map {:n :s :m :s}}

   :frame-name-onto-a-parameter
   {:kind :F5 :why "the caller holds x; the provider changes it"
    :required (side {:x :p/mid} :frame #{:n})
    :provided (side {:x :p/mid} :frame #{:x})
    :param-map {:n :x}}

   :two-names-on-one-by-their-old-values
   {:kind :F5 :why "the caller's a is 0 and b is 1 before the call; the provider has one s"
    :required {:params [] :pre [:>= (v :b) 1] :post [:>= (v :old/a) 1]}
    :provided {:params [] :pre [:>= (v :s) 1] :post [:>= (v :old/s) 1]}
    :param-map {:a :s :b :s :old/a :old/s}}

   :nil-before-the-members
   {:kind :F7 :why "the call x = nil; Malli reads a nil in the first place as no properties"
    :required (side {:x :p/maybe-a})
    :provided (side {:x :p/nil-first})
    :domain {:x [nil :a]}}

   :keys-under-a-default
   {:kind :F8 :why "the call x = {:n 1 :m \"z\"}"
    :required (side {:x :p/rec-default})
    :provided (side {:x :p/rec-m-opt})}

   :narrower-recursive-type
   {:kind :right-before :why "the call x = {:v 3 :next nil}"
    :required (side {:x :p/tree})
    :provided (side {:x :p/tree-low})}

   :result-that-depends-on-the-input
   {:kind :right-before :why "the call x = :b answers 2"
    :required (side {:x :p/ab} :output :p/low)
    :provided (side {:x :p/ab} :output :p/mid
                    :post [:and [:implies [:= (v :x) :a] [:<= (v :result) 1]]
                           [:implies [:= (v :x) :b] [:= (v :result) 2]]])
    :domain {:x [:a :b] :result (range 0 4)}}

   :field-of-any-value
   {:kind :right-before :why "the call x = {:n 0.5}"
    :required (side {:x :p/any} :pre [:> [:get (v :x) :n] 0])
    :provided (side {:x :p/any} :pre [:>= [:get (v :x) :n] 1])
    :domain {:x [{:n 0.5} {:n 1}]}}})

(def compatible-too
  "Pair id -> a compatible pair near one of `misread`."
  {:untyped-on-both-sides
   {:required {:params [:x] :pre [:> (v :x) 0]}
    :provided {:params [:x] :pre [:>= (v :x) 1]}}

   :parameter-nobody-changes
   {:required (side {:x :p/low} :post [:<= (v :x) 1])
    :provided (side {:x :p/mid})
    :domain {:x (range 0 2)}}

   :state-beside-a-parameter
   {:required (side {:x :p/low} :frame #{:n} :post [:>= (v :n) (v :old/n)])
    :provided (side {:x :p/mid} :frame #{:n} :post [:= (v :n) [:+ (v :old/n) 1]])
    :domain {:x (range 0 2)}}

   :state-under-two-names
   {:required {:params [] :frame #{:n} :post [:>= (v :n) (v :old/n)]}
    :provided {:params [] :frame #{:s} :post [:= (v :s) (v :old/s)]}
    :param-map {:n :s :old/n :old/s}}

   :nil-after-the-members
   {:required (side {:x :p/maybe-a})
    :provided (side {:x :p/nil-last})
    :domain {:x [nil :a]}}

   :one-recursive-type
   {:required (side {:x :p/tree})
    :provided (side {:x :p/tree})}

   :result-that-depends-on-the-input-and-fits
   {:required (side {:x :p/ab} :output :p/low)
    :provided (side {:x :p/ab} :output :p/mid
                    :post [:and [:implies [:= (v :x) :a] [:<= (v :result) 1]]
                           [:implies [:= (v :x) :b] [:= (v :result) 0]]])
    :domain {:x [:a :b] :result (range 0 4)}}

   :precondition-the-answer-rests-on
   {:required (side {:a :p/mid} :pre [:>= (v :a) 2] :post [:>= (v :result) 2])
    :provided (side {:x :p/mid} :post [:= (v :result) (v :x)])
    :param-map {:a :x}
    :domain {:x (range 0 4) :result (range 0 4)}}

   :precondition-through-another-parameter
   {:required (side {:x :p/int :y :p/int} :pre [:and [:>= (v :x) (v :y)] [:>= (v :y) 2]]
                    :post [:>= (v :result) 2])
    :provided (side {:x :p/int :y :p/int} :post [:= (v :result) (v :x)])}

   :precondition-beside-one-of-the-state
   {:required (side {:x :p/mid} :frame #{:n} :pre [:and [:>= (v :x) 2] [:>= (v :n) 5]]
                    :post [:>= (v :n) 2])
    :provided (side {:x :p/mid} :frame #{:n} :post [:= (v :n) (v :x)])
    :domain {:x (range 0 4)}}

   :bounds-of-a-field
   {:required (side {:x :p/rec-mid} :post [:>= [:get (v :x) :n] 0])
    :provided (side {:x :p/rec-mid})
    :domain {:x [{:n 0} {:n 3}]}}

   :record-into-any-map
   {:required (side {:x :p/rec-mid})
    :provided {:params {:x :p/map} :types {:p/map {:schema [:map]}}}}

   :field-of-a-typed-parameter
   {:required (side {:x :p/rec-mid} :pre [:> [:get (v :x) :n] 0])
    :provided (side {:x :p/rec-mid} :pre [:>= [:get (v :x) :n] 1])
    :domain {:x [{:n 0} {:n 1} {:n 3}]}}})

(def refused-although-compatible
  "Pair id -> a pair that fits and is refused all the same, with the `:reason`
   it is given. What a reader cannot tell apart from a pair of `misread`."
  {:changed-parameter-of-one-type
   {:reason :parameter-is-state
    :required (side {:x :p/low} :frame #{:x} :post [:<= (v :x) 1])
    :provided (side {:x :p/low} :frame #{:x})}

   :old-value-of-an-integer-parameter
   {:reason :parameter-is-state
    :required (side {:x :p/int} :post [:>= (v :x) (v :old/x)])
    :provided (side {:x :p/int} :post [:= (v :x) (v :old/x)])}

   :state-named-result-on-both-sides
   {:reason :state-named-like-the-result
    :required {:params [] :frame #{:result} :post [:>= (v :result) 0]}
    :provided {:params [] :frame #{:result} :post [:>= (v :result) 0]}}

   :untyped-caller-any-provider-that-asks-nothing
   {:reason :type-not-contained
    :required {:params [:x]}
    :provided (side {:x :p/any})}

   :one-member-behind-a-nil
   {:reason :type-not-contained
    :required (side {:x :p/nil-first})
    :provided (side {:x :p/ab})
    :domain {:x [:a]}}

   :recursive-into-a-wider-one
   {:reason :type-not-contained
    :required (side {:x :p/tree-low})
    :provided (side {:x :p/tree})}

   :caller-that-never-calls
   {:reason :no-possible-call
    :required (side {:x :p/mid} :pre false)
    :provided (side {:x :p/low})
    :domain {:x (range 0 4)}}

   :caller-outside-its-own-type
   {:reason :no-possible-call
    :required (side {:x :p/mid} :pre [:> (v :x) 3])
    :provided (side {:x :p/text})
    :domain {:x (range 0 4)}}

   :default-into-an-open-map
   {:reason :type-not-contained
    :required (side {:x :p/rec-default})
    :provided {:params {:x :p/n} :types {:p/n {:schema [:map [:n :int]]}}}}})
