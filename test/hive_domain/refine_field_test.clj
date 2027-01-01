(ns hive-domain.refine-field-test
  "Trees that write what they read out of a map or a vector. The value there can
   be missing, or be of another type than its name says in the domain. Such a
   tree is refused; a stamped function gives a value its postcondition allows."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.test.check.generators :as gen]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.examples.refine :as rf]
            [hive-domain.expr :as expr]
            [hive-domain.kernel-skip :as kernel]
            [hive-domain.lower.bounds :as bounds]
            [hive-domain.proof :as proof]
            [hive-domain.refine.lower :as lower]
            [hive-domain.tools :as tools]
            [malli.core :as m])
  (:import [java.io File]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- v [x] [:var x])
(def ^:private ret (v :refine/ret))
(def ^:private own {:registry {:t/one [:enum :p :q]}})

(def ^:private types
  {:t/one {:schema [:enum :p]}
   :t/status {:schema [:enum :open :done]}
   :t/flag {:schema :boolean}
   :t/small {:schema [:int {:min 0 :max 3}]}
   :t/count {:schema [:int {:min 0}]}
   :t/own-xs {:schema [:map own [:xs [:vector {:max 2} :t/one]]]}})

(defn- spec-with [more]
  {:domain/id :refine/field :domain/version "1" :types (merge types more)
   :laws {} :machines {} :operations {}})

(defn same "The function behind `:user/same`." [x] x)

(def ^:private open-or-done [:or [:= ret :open] [:= ret :done]])
(def ^:private a-flag [:or [:= ret true] [:= ret false]])
(def ^:private status [:get (v :a) :status])
(def ^:private flagged [:get (v :a) :ok])
(def ^:private xs [:get (v :a) :xs])

(defn- copied
  "`x` := `value`, nothing, then the result `x`."
  [post value]
  {:pre true :post post :frame #{:x} :result (v :x)
   :stmt [:seq [:assign {:x value}] true [:skip]]})

(defn- one
  "A tree over one argument `a` of the Malli form `schema`, called with `input`."
  ([schema x input triple] (one schema x input triple nil))
  ([schema x input triple more]
   (merge {:spec (spec-with {:t/a {:schema schema}}) :vars {:a :t/a :x x}
           :state {:a input} :triple triple}
          more)))

(def ^:private maybe-status [:map [:status {:optional true} :t/status]])

(def ^:private contracts
  {:user/mark {:params [:k] :pre true :frame #{:x} :effect {:x (v :k)}
               :post [:or [:= (v :x) :open] [:= (v :x) :done]]}
   :user/same {:params [:k] :pre true :frame #{} :result (v :k) :impl `same
               :post open-or-done}})

(defn- called [stmt]
  {:pre true :post open-or-done :frame #{:x} :result (v :x) :stmt stmt})

(def ^:private missing
  "Label -> a tree that reads what its legal input does not have."
  {:enum (one maybe-status :t/status {} (copied open-or-done status))
   :checked-on-values (one maybe-status :t/status {} (copied open-or-done status)
                           {:values {:a [{} {:status :open} {:status :done}] :x [:open :done]}})
   :boolean (one [:map [:ok {:optional true} :boolean]] :t/flag {} (copied a-flag flagged))
   :boolean-in-an-and (one [:map [:ok {:optional true} :boolean]] :t/flag {}
                           (copied a-flag [:and flagged true]))
   :more-properties (one [:map [:status {:optional true :title "s"} :t/status]] :t/status {}
                         (copied open-or-done status))
   :below-an-optional-field
   (one [:map [:in {:optional true} [:map [:status :t/status]]]] :t/status {}
        (copied open-or-done [:get [:get (v :a) :in] :status]))
   :below-a-required-field
   (one [:map [:in maybe-status]] :t/status {:in {}}
        (copied open-or-done [:get [:get (v :a) :in] :status]))
   :in-an-and (one [:and maybe-status [:map]] :t/status {} (copied open-or-done status))
   :in-a-branch (one maybe-status :t/status {}
                     (copied open-or-done [:if [:= 1 1] status :open]))
   :in-the-default-entry
   (one [:map [:malli.core/default [:map [:status :t/status]]]] :t/status {:status :open}
        (copied open-or-done [:get [:get (v :a) :malli.core/default] :status]))
   :parameter (one maybe-status :t/status {}
                   (called [:seq [:assign {:x :open}] true [:call :user/mark {:k status}]])
                   {:vars {:a :t/a :x :t/status :k :t/status}
                    :contracts (select-keys contracts [:user/mark])})
   :into (one maybe-status :t/status {} (called [:call :user/same {:k status} :into :x])
              {:vars {:a :t/a :x :t/status :k :t/status}
               :contracts (select-keys contracts [:user/same])})
   :arm (one maybe-status :t/status {}
             (called [:seq [:case [[:> (v :n) 0] [:assign {:x status}]]
                            [[:<= (v :n) 0] [:assign {:x :open}]]] true [:skip]])
             {:vars {:a :t/a :n :t/small :x :t/status} :state {:a {} :n 2}})
   :loop (one maybe-status :t/status {}
              {:pre true :post open-or-done :frame #{:x :i} :result (v :x)
               :stmt [:seq [:assign {:x :open :i (v :n)}] [:>= (v :i) 0]
                      [:loop {:guard [:> (v :i) 0] :inv [:>= (v :i) 0] :variant (v :i)
                              :body [:assign {:x status :i [:- (v :i) 1]}]}]]}
              {:vars {:a :t/a :n :t/small :i :t/small :x :t/status} :state {:a {} :n 2}})
   :a-case-on-it (one maybe-status :t/status {}
                      {:pre true :post [:>= ret 0] :frame #{:x :y} :result (v :y)
                       :stmt [:seq [:assign {:x status}] true
                              [:case [[:= (v :x) :open] [:assign {:y 1}]]
                               [[:= (v :x) :done] [:assign {:y 2}]]]]}
                      {:vars {:a :t/a :x :t/status :y :t/small}})
   :nth (one [:map [:xs {:optional true} [:vector {:max 2} :t/status]]] :t/status {}
             (copied open-or-done [:nth xs 0]))
   :quantifier (one [:map [:xs {:optional true} [:vector {:max 2} :t/status]]] :t/flag {}
                    (copied a-flag [:some [:e xs] [:= (v :e) :open]]))
   :count (one [:map [:xs {:optional true} [:vector {:max 2} :t/status]]] :t/count {}
               (copied [:>= ret 0] [:count xs]))
   :compared-in-order (one [:map [:n {:optional true} :int]] :t/flag {}
                           (copied a-flag [:< [:get (v :a) :n] 2]))
   :below-a-not (one [:map [:n {:optional true} :int]] :t/flag {}
                     (copied a-flag [:not [:< [:get (v :a) :n] 2]]))
   :below-an-equality (one [:map [:n {:optional true} :int]] :t/flag {}
                           (copied a-flag [:= [:< [:get (v :a) :n] 2] true]))
   :in-a-test (one [:map [:n {:optional true} :int]] :t/small {}
                   (copied [:<= ret 3] [:if [:< [:get (v :a) :n] 2] 1 3]))
   :below-a-quantifier (one [:map [:n {:optional true} :int]] :t/flag {}
                            (copied a-flag [:some [:k 0 2] [:not [:< [:get (v :a) :n] (v :k)]]]))
   :into-anything (one [:map [:n {:optional true} :int]] :any {}
                       (copied true [:+ [:get (v :a) :n] 1]))
   :a-nil-element (one [:vector {:max 2} [:maybe :int]] :t/flag [nil]
                       (copied a-flag [:some [:e (v :a)] [:< (v :e) 1]]))
   :a-field-of-an-element
   (one [:vector {:max 2} [:map [:xs {:optional true} [:vector {:max 2} :t/status]]]] :t/status [{}]
        (copied open-or-done [:nth [:get [:nth (v :a) 0] :xs] 0]))
   :a-field-of-a-local
   (one [:vector {:max 2} [:map [:n {:optional true} :int]]] :t/flag [{}]
        (copied a-flag [:some [:e (v :a)] [:< [:get (v :e) :n] 1]]))})

(def ^:private only-p [:= ret :p])

(def ^:private renamed
  "Label -> a tree that reads a value of a type whose name means another type
   there than in the domain."
  {:field (one [:map own [:f :t/one]] :t/one {:f :q} (copied only-p [:get (v :a) :f]))
   :deeper-field (one [:map [:in [:map own [:f :t/one]]]] :t/one {:in {:f :q}}
                      (copied only-p [:get [:get (v :a) :in] :f]))
   :nth (one [:map own [:xs [:vector {:max 2} :t/one]]] :t/one {:xs [:q]}
             (copied only-p [:nth xs 0]))
   :nth-of-the-argument (one [:vector {:max 2 :registry (:registry own)} :t/one] :t/one [:q]
                             (copied only-p [:nth (v :a) 0]))
   :deeper-nth (one [:map [:in [:map own [:xs [:vector {:max 2} :t/one]]]]] :t/one {:in {:xs [:q]}}
                    (copied only-p [:nth [:get [:get (v :a) :in] :xs] 0]))
   :nth-through-a-named-type (one [:map [:in :t/own-xs]] :t/one {:in {:xs [:q]}}
                                  (copied only-p [:nth [:get [:get (v :a) :in] :xs] 0]))
   :nth-in-a-branch (one [:map own [:xs [:vector {:max 2} :t/one]]] :t/one {:xs [:q]}
                         (copied only-p [:nth [:if [:= 1 1] xs xs] 0]))})

(def ^:private right
  "Label -> a tree whose read always has a value of the type written."
  {:required (one [:map [:status :t/status]] :t/status {:status :done} (copied open-or-done status))
   :not-optional (one [:map [:status {:optional false} :t/status]] :t/status {:status :done}
                      (copied open-or-done status))
   :nested (one [:map [:in [:map [:status :t/status]]]] :t/status {:in {:status :open}}
                (copied open-or-done [:get [:get (v :a) :in] :status]))
   :flag (one [:map [:ok :boolean]] :t/flag {:ok true} (copied a-flag [:and flagged true]))
   :another-field-is-optional
   (one [:map [:status :t/status] [:n {:optional true} :int]] :t/status {:status :open}
        (copied open-or-done status))
   :compared (one maybe-status :t/flag {} (copied a-flag [:= status :open]))
   :nth (one [:map [:xs [:vector {:max 2} :t/status]]] :t/status {:xs [:done]}
             (copied open-or-done [:nth xs 0]))
   :nth-of-the-argument (one [:vector {:max 2} :boolean] :t/flag [true]
                             (copied a-flag [:nth (v :a) 0]))
   :quantifier (one [:map [:xs [:vector {:max 2} :t/status]]] :t/flag {:xs [:done]}
                    (copied a-flag [:some [:e xs] [:= (v :e) :open]]))
   :nested-quantifier (one [:vector {:max 2} [:vector {:max 2} :boolean]] :t/flag [[true] []]
                           (copied a-flag [:some [:e (v :a)] [:some [:f (v :e)] [:= (v :f) true]]]))
   :compared-in-order (one [:map [:n :int]] :t/flag {:n 1} (copied a-flag [:< [:get (v :a) :n] 2]))
   :compared-in-a-test (one maybe-status :t/small {}
                            (copied [:<= ret 3] [:if [:not [:= status :open]] 1 3]))
   :local-of-a-vector (one [:vector {:max 2} :int] :t/flag [3]
                           (copied a-flag [:some [:e (v :a)] [:< (v :e) 1]]))
   :local-that-is-a-flag (one [:vector {:max 2} :boolean] :t/flag [false]
                              (copied a-flag [:every [:e (v :a)] (v :e)]))
   :local-of-a-range (one :t/small :t/flag 1 (copied a-flag [:some [:k 0 3] [:< (v :a) (v :k)]]))
   :local-of-a-literal (one :t/small :t/flag 1
                            (copied a-flag [:some [:e [:literal [1 2]]] [:< (v :a) (v :e)]]))
   :field-of-a-local (one [:vector {:max 2} [:map [:n :int]]] :t/flag [{:n 0}]
                          (copied a-flag [:some [:e (v :a)] [:< [:get (v :e) :n] 1]]))
   :count (one [:map [:xs [:vector {:max 2} :t/status]]] :t/count {:xs [:done]}
               (copied [:>= ret 0] [:count xs]))})

;; --------------------------------------------------------------- the runner

(defn- normal [spec] (:types (domain/normalize spec)))

(defn- legal? [{:keys [spec vars state]}]
  (let [options {:registry (merge (m/default-schemas) (update-vals (normal spec) :schema))}]
    (every? (fn [[x value]] (m/validate (get vars x) value options)) state)))

(defn- bundle-of
  "The bundle of a tree with what `backend` answers for each obligation."
  [backend {:keys [spec vars contracts triple]}]
  (let [obligations (rf/all-obligations (cond-> {:types (normal spec) :vars vars}
                                          contracts (assoc :contracts contracts))
                                        triple)]
    (evidence/bundle
     {:domain (domain/normalize spec) :machines {}
      :laws (update-vals obligations (constantly {:kind :refinement :params {} :assert true}))
      :proofs (into {} (map (fn [[id o]] [id (proof/attempt backend o)])) obligations)}
     {:module "refine-field"})))

(defn- lowered
  "`{:function :stamps}` of a tree whose obligations are put to `backend`, or
   its refusal."
  [backend options {:keys [spec vars contracts triple values] :as tree}]
  (try
    (let [{:keys [form stamps]}
          (lower/expansion 'field triple
                           (merge (cond-> {:domain spec :vars vars :bundle (bundle-of backend tree)}
                                    contracts (assoc :contracts contracts)
                                    values (assoc :values values))
                                  options))]
      {:stamps (set (map :status (vals stamps)))
       :function (eval (list* `fn (drop 2 (second form))))})
    (catch clojure.lang.ExceptionInfo e
      {:refused [(:reason (ex-data e)) (:reason (:refusal (ex-data e)))]})))

(defn- at
  "What `function` gives for the arguments `state`."
  [function state]
  (try (apply function (map state (sort (keys state))))
       (catch Exception e [:threw (ex-message e)])))

(defn- answer
  "`{:value :stamps}` of the function of a tree at its `:state`, or its refusal."
  [backend options tree]
  (let [{:keys [function stamps] :as given} (lowered backend options tree)]
    (if function {:stamps stamps :value (at function (:state tree))} given)))

(def ^:private believer
  "A backend that proves what it is asked: a refusal here is no kernel's."
  {:prove #(assoc (select-keys % [:theorem :params :prop]) :status :proven)
   :verify (constantly true)})

(def ^:private not-comparable
  {:refused [:refine-lower/refused-condition :value-not-comparable-with-type]})

(defn- allowed? [{:keys [triple state]} value]
  (true? (expr/evaluate (:post triple) (assoc state :refine/ret value))))

;; ---------------------------------------------------------------- the tests

(deftest a-read-that-can-give-another-value-is-refused
  (doseq [[group trees] {:missing missing :renamed renamed}
          [label tree] trees]
    (testing (str group " " label)
      (is (legal? tree))
      (is (= not-comparable (answer believer {} tree))))))

(deftest a-read-that-always-gives-its-type-is-stamped-and-right
  (doseq [[label tree] right
          :let [{:keys [stamps value] :as given} (answer believer {} tree)]]
    (testing label
      (is (legal? tree))
      (is (= #{:proven} stamps) (pr-str given))
      (is (allowed? tree value) (pr-str given)))))

(defn- returning
  "A tree over `a` that promises nothing of its result, the expression `result`."
  [schema input result]
  (one schema :t/status input {:pre true :post true :frame #{:x} :result result
                               :stmt [:assign {:x :open}]}))

(deftest a-result-that-can-be-nil-is-refused
  (let [n [:get (v :a) :n]
        opt-n [:map [:n {:optional true} :int]]]
    (doseq [[label tree]
            {:absent (returning maybe-status {} status)
             :in-a-branch (returning maybe-status {} [:if [:= 1 1] status :open])
             :in-an-and (returning [:map [:ok {:optional true} :boolean]] {} [:and flagged true])
             :compared-in-order (returning opt-n {} [:< n 2])
             :a-sum (returning opt-n {} [:+ n 1])
             :a-nil-element (returning [:vector {:max 2} [:maybe :int]] [nil] [:nth (v :a) 0])
             :a-sum-of-a-nil-element (returning [:vector {:max 2} [:maybe :int]] [nil]
                                                [:+ [:nth (v :a) 0] 1])
             :a-type-with-nil (returning [:maybe :int] nil (v :a))
             :anything (returning :any nil (v :a))
             :a-literal (returning :int 1 [:if [:= (v :a) 1] [:literal nil] 1])}]
      (testing label
        (is (legal? tree))
        (is (= {:refused [:refine-lower/refused-condition :result-can-be-nil]}
               (answer believer {} tree)))))
    (doseq [[label tree]
            {:required (returning [:map [:status :t/status]] {:status :done} status)
             :a-string (returning [:map [:name :string]] {:name "n"} [:get (v :a) :name])
             :compared (returning maybe-status {} [:= status :open])
             :not (returning maybe-status {} [:not [:= status :open]])
             :an-element (returning [:vector {:max 2} :string] ["n"] [:nth (v :a) 0])
             :a-sum (returning [:map [:n :int]] {:n 1} [:+ n 1])}]
      (testing label
        (is (legal? tree))
        (let [{:keys [stamps value] :as given} (answer believer {} tree)]
          (is (and (= #{:proven} stamps) (some? value) (not (vector? value))) (pr-str given)))))))

(deftest only-a-bundle-asks-for-a-result-that-is-not-nil
  (let [tree (returning maybe-status {} status)
        file (File/createTempFile "refine-field" ".edn")]
    (try
      (evidence/write! file (bundle-of believer tree))
      (testing "a bundle read from a file asks as well"
        (is (= {:refused [:refine-lower/refused-condition :result-can-be-nil]}
               (answer believer {:bundle nil :evidence-file (str file)} tree))))
      (testing "without a bundle nothing is stamped above :unproven"
        (is (= {:stamps #{:unproven} :value nil}
               (answer believer {:bundle nil :require-stamp :unproven} tree))))
      (finally (.delete file)))))

(deftest a-type-that-takes-a-name-of-malli-is-refused
  (let [tree {:spec (spec-with {:boolean {:schema [:enum :p]}
                                :t/truth {:schema [:enum true false]}
                                :t/a {:schema [:map [:ok :boolean]]}})
              :vars {:a :t/a :x :t/truth} :state {:a {:ok :p}} :triple (copied a-flag flagged)}]
    (is (legal? tree))
    (is (= {:refused [:refine-lower/vars-refused nil]} (answer believer {} tree)))))

(deftest no-law-is-stated-over-the-default-entry-of-a-map
  (let [types (normal (spec-with {:t/a {:schema [:map [:malli.core/default [:map [:n :int]]]]}}))
        path [:a :malli.core/default :n]]
    (is (= {:reason :path-not-an-integer :paths [path]}
           (bounds/type-refusal types {:a :t/a} {} [path])))))

(deftest ^:kernel no-function-the-kernel-stamps-gives-a-forbidden-value
  (let [store (.toFile (Files/createTempDirectory "refine-field" (make-array FileAttribute 0)))]
    (try
      (if-let [ports (tools/ansatz-ports store)]
        (doseq [[group trees] {:missing missing :renamed renamed :right right}
                [label tree] trees
                :let [given (answer (proof/ansatz-backend ports)
                                    {:require-stamp :proven
                                     :rules-proof {:rule-table-hash (lower/rule-table-hash)
                                                   :certificate lower/rules-certificate}}
                                    tree)]]
          (testing (str group " " label)
            (if (= :right group)
              (is (and (= #{:proven} (:stamps given)) (allowed? tree (:value given))) (pr-str given))
              (is (= not-comparable given)))))
        (kernel/skip! "no tree that reads a field was proven"))
      (finally (run! #(.delete ^File %) (reverse (file-seq store)))))))

;; ------------------------------------------------------------- random trees

(def ^:private records
  "Type of the argument -> its form and some of its values."
  (let [full (for [ok [true false] e [:p :q]] {:ok ok :e e :xs [e]})]
    {:t/rec [[:map [:ok :boolean] [:e :t/pq] [:xs [:vector {:min 1 :max 2} :t/pq]]] full]
     :t/opt [[:map [:ok {:optional true} :boolean] [:e {:optional true} :t/pq]
              [:xs {:optional true} [:vector {:min 1 :max 2} :t/pq]]]
             (into [{} {:ok true} {:e :q} {:xs [:p]}] full)]
     :t/own [[:map {:registry {:t/pq [:enum :p :q :z]}} [:ok :boolean] [:e :t/pq]
              [:xs [:vector {:min 1 :max 2} :t/pq]]]
             (into [{:ok true :e :z :xs [:z]}] full)]}))

(def ^:private random-spec
  (spec-with (into {:t/pq {:schema [:enum :p :q]}}
                   (map (fn [[id [schema]]] [id {:schema schema}])) records)))

(def ^:private gen-value
  {:t/pq (gen/elements [:p [:get (v :a) :e] [:nth xs 0]
                        [:if [:= (v :b) true] [:get (v :a) :e] :q]
                        [:if [:= (v :b) true] :p [:nth xs 0]]])
   :t/flag (gen/elements [true (v :b) flagged [:not flagged] [:and flagged (v :b)]
                          [:or (v :b) flagged] [:implies (v :b) flagged]
                          [:= [:get (v :a) :e] :p] [:some [:e xs] [:= (v :e) :p]]])})

(def ^:private gen-tree
  (gen/let [x (gen/elements [:t/pq :t/flag])
            a (gen/elements (keys records))
            value (gen-value x)
            other (gen-value x)
            shape (gen/elements [:assign :case :call])]
    (let [write [:assign {:x value}]
          post (if (= :t/pq x) [:in ret #{:p :q}] a-flag)]
      {:spec random-spec
       :contracts {:user/any {:params [:k] :pre true :frame #{} :result (v :k) :post true :impl `same}}
       :triple {:pre [:or (v :b) [:not (v :b)]] :post post :frame #{:x} :result (v :x)
                :stmt [:seq (case shape
                              :assign write
                              :case [:case [(v :b) write] [[:not (v :b)] [:assign {:x other}]]]
                              :call [:call :user/any {:k value} :into :x])
                       true [:skip]]}
       :vars (cond-> {:a a :b :t/flag :x x} (= :call shape) (assoc :k x))})))

(defn- reads-the-argument?
  "True when the statement of `tree` reads `a`; `:vars` may name no other."
  [tree]
  (boolean (some #{(v :a)} (tree-seq coll? seq (get-in tree [:triple :stmt])))))

(deftest no-random-tree-over-fields-gives-a-forbidden-value
  (let [answers (for [seed (range 400) :let [tree (gen/generate (gen/such-that reads-the-argument? gen-tree 100) 10 seed)]]
                  [tree (lowered believer {} tree)])
        accepted (filter (comp :function second) answers)]
    (doseq [[tree {:keys [function]}] accepted
            input (second (records (get-in tree [:vars :a])))
            b [true false]
            :let [state {:a input :b b} value (at function state)]]
      (is (allowed? (assoc tree :state state) value)
          (pr-str (select-keys tree [:triple :vars]) state value)))
    (is (= #{not-comparable} (set (remove :function (map second answers)))))
    (testing "the sample has both kinds of tree"
      (is (< 60 (count accepted)))
      (is (< 60 (count (remove (comp :function second) answers)))))))
