(ns hive-domain.core-test
  (:require [hive-domain.core :as domain]
            [hive-domain.expr :as expr]
            [hive-domain.examples.bazaar :as bazaar]
            [hive-domain.facet :as facet]
            [hive-domain.schema :as domain-schema]
            #?(:clj  [clojure.test :refer [deftest is testing]]
               :cljs [cljs.test :refer-macros [deftest is testing]])))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def compiled (delay (domain/compile-domain bazaar/spec)))

(def pending-parcela
  {:bazaar.parcela/due-cents 10000
   :bazaar.parcela/paid-cents 0
   :bazaar.parcela/status :pendente})

(deftest portable-expression-language-is-closed-and-executable
  (let [expression [:and
                    [:>= [:get [:var :state] :balance] 0]
                    [:in [:get [:var :state] :status] #{:open :paid}]]
        environment {:state {:balance 10 :status :open}}
        predicate (expr/compile-predicate expression)]
    (is (expr/expression? expression))
    (is (false? (expr/expression? [:+ 1])))
    (is (= #{:and :>= :get :var :in}
           (expr/operators-in expression)))
    (is (expr/ansatz-compatible? expression))
    (is (true? (expr/evaluate expression environment)))
    (is (predicate environment))))

(deftest conditional-laws-short-circuit
  (is (true?
       (expr/evaluate
        [:implies
         [:= [:get [:var :output] :kind] :applied]
         [:> [:get [:var :output] :missing] 0]]
        {:output {:kind :rejected}})))
  (is (false?
       (expr/evaluate
        [:and false [:> [:get [:var :state] :missing] 0]]
        {:state {}})))
  (is (true?
       (expr/evaluate
        [:or true [:> [:get [:var :state] :missing] 0]]
        {:state {}}))))

(deftest normalizes-and-validates-ergonomic-domain-input
  (let [input {:domain/id :tiny/v1
               :types {:tiny/value :string}
               :operations {}
               :laws
               {:tiny/nonblank
                {:kind :invariant
                 :params {:state :tiny/value}
                 :assert [:not= [:var :state] ""]}}
               :machines {}}
        normalized (domain/normalize input)]
    (is (= {:schema :string} (get-in normalized [:types :tiny/value])))
    (is (= #{:sample :ansatz :stateful :recife}
           (get-in normalized [:laws :tiny/nonblank :targets])))
    (is (domain-schema/valid? normalized))
    (is (= normalized (domain/validate! input)))))

(deftest temporal-law-declarations-keep-both-leads-to-operands
  (let [source {:domain/id :temporal/v1
                :laws {:temporal/response {:kind :leads-to :when [:and false true] :assert true}
                       :temporal/recurs {:kind :always-eventually :assert false}}}
        {:keys [laws]} (domain/compile-domain source)
        response (:temporal/response laws)
        recur-law (:temporal/recurs laws)
        path [:laws :temporal/response]]
    (is (= {:kind :leads-to :antecedent [:and false true] :expression true :targets #{:recife}}
           (select-keys response [:kind :antecedent :expression :targets])))
    (is (nil? (get-in response [:runtime :predicate])))
    (is (= {:kind :always-eventually :expression false :targets #{:recife}}
           (select-keys recur-law [:kind :expression :targets])))
    (is (false? ((get-in recur-law [:runtime :predicate]) {})))
    (is (true? ((domain/law-predicate (assoc-in source [:laws :temporal/recurs :when]
                                                [:and false true])
                                     :temporal/recurs)
                {})))
    (let [source (update source :laws update-vals #(assoc % :targets #{:sample :ansatz}))
          projected (vals (:laws (domain/compile-domain source)))]
      (is (every? #(nil? (:sample %)) projected))
      (is (every? #(= :unsupported (get-in % [:ansatz :status])) projected)))
    (is (false? (:valid? (domain/check (update-in source path dissoc :when)))))
    (is (false? (:valid? (domain/check (assoc-in source (conj path :kind) :unknown)))))
    (is (thrown? #?(:clj clojure.lang.ExceptionInfo :cljs cljs.core/ExceptionInfo)
                 (domain/law-predicate source :temporal/response)))))

(deftest compiles-bazaar-shapes-and-types
  (let [artifact @compiled
        parcela (get-in artifact [:types :bazaar/parcela])]
    (is ((get-in parcela [:runtime :validate]) pending-parcela))
    (is (map? (get-in parcela [:malli :json-schema])))
    (is (= 'typed.clojure/defalias
           (first (get-in parcela [:typed-clojure :defalias]))))
    (is (= 'bazaar/Parcela
           (second (get-in parcela [:typed-clojure :defalias]))))))

(deftest compiles-operation-contract-and-portable-law
  (let [artifact @compiled
        operation (get-in artifact [:operations :bazaar/apply-payment])
        input {:bazaar.payment/parcela pending-parcela
               :bazaar.payment/amount-cents 2500}
        output (bazaar/apply-payment input)]
    (is (= 2500 (:bazaar.parcela/paid-cents output)))
    (is (= :parcialmente-pago (:bazaar.parcela/status output)))
    (is ((get-in operation [:runtime :relation]) input output))
    (is (= 'hive-schemas.test/deftriad-from-schema
           (get-in operation [:hive-schemas :macro])))
    (is (= :ready-to-lower
           (get-in operation [:ansatz :status])))))

(deftest assurance-report-never-confuses-plans-with-results
  (let [report (:report @compiled)]
    (is (= :compiled (:status report)))
    (is (= [] (get-in report [:assurance :proven])))
    (is (= [] (get-in report [:assurance :model-checked])))
    (is (= #{:bazaar/payment-conserved :bazaar/nonnegative-balance}
           (set (get-in report [:assurance :proof-obligations]))))
    (is (= [:bazaar/parcela-machine]
           (get-in report [:assurance :model-plans])))
    (is (= :needs-components
           (get-in @compiled [:machines :bazaar/parcela-machine
                              :recife :status])))))

(deftest rejects-broken-references-before-projection
  (let [result (domain/check
                {:domain/id :broken/v1
                 :types {:broken/input :string}
                 :operations
                 {:broken/op {:input :broken/input
                              :output :broken/missing}}
                 :laws {}
                 :machines {}})]
    (is (false? (:valid? result)))
    (is (= :broken/missing
           (:reference
            (first (filter #(= :missing-reference (:kind %))
                           (:errors result))))))))

(deftest rejects-protobuf-number-collisions
  (let [result
        (domain/check
         {:domain/id :wire/v1
          :types
          {:wire/message
           {:schema [:map [:a :string] [:b :string]]
            :wire {:proto {:fields {:a 1 :b 1}}}}}
          :operations {}
          :laws {}
          :machines {}})]
    (is (false? (:valid? result)))
    (is (some #(= :duplicate-proto-field-number (:kind %))
              (:errors result)))))

(def dispatch-spec
  "Two tender types settle the same account: one operation, two methods."
  {:domain/id :dispatch/v1
   :domain/version "0.1.0"
   :types
   {:dispatch/account [:map {:closed true}
                       [:dispatch.account/balance-cents [:int {:min 0}]]]
    :dispatch/cash [:map {:closed true} [:dispatch.cash/cents [:int {:min 1}]]]
    :dispatch/credit [:map {:closed true} [:dispatch.credit/cents [:int {:min 1}]]]}
   :operations
   {:dispatch/settle
    {:doc "Settle an account against one tender."
     :methods
     [{:signature [:dispatch/account :dispatch/cash]
       :output :dispatch/account
       :handler 'dispatch.core/settle-cash
       :law :dispatch/cash-credited}
      {:signature [:dispatch/account :dispatch/credit]
       :output :dispatch/account
       :handler 'dispatch.core/settle-credit}]}}
   :laws
   {:dispatch/cash-credited
    {:kind :relation
     :params {:arg0 :dispatch/account
              :arg1 :dispatch/cash
              :output :dispatch/account}
     :assert
     [:= [:get [:var :output] :dispatch.account/balance-cents]
      [:+ [:get [:var :arg0] :dispatch.account/balance-cents]
       [:get [:var :arg1] :dispatch.cash/cents]]]
     :targets #{:sample :ansatz}}}
   :machines {}})

(deftest single-method-operations-keep-their-flat-shape
  (let [operation (get-in @compiled [:operations :bazaar/apply-payment])]
    (is (= :bazaar/payment-command (:input operation)))
    (is (= :bazaar/parcela (:output operation)))
    (is (= [[:bazaar/payment-command]] (:dispatch operation)))
    (is (= 1 (count (:methods operation))))
    (is (= 'apply-payment-triad (get-in operation [:hive-schemas :name])))
    (is (= :bazaar/payment-command
           (get-in operation [:hive-schemas :options :in])))))

(deftest ergonomic-operation-input-lowers-to-methods
  (let [normalized (domain/normalize
                    {:domain/id :lower/v1
                     :types {:lower/a :string :lower/b :string}
                     :operations
                     {:lower/unary {:input :lower/a :output :lower/b}
                      :lower/binary {:input [:lower/a :lower/b] :output :lower/a}}})]
    (is (= [{:signature [:lower/a] :output :lower/b}]
           (get-in normalized [:operations :lower/unary :methods])))
    (is (= [{:signature [:lower/a :lower/b] :output :lower/a}]
           (get-in normalized [:operations :lower/binary :methods])))
    (is (domain-schema/valid? normalized))
    (is (= normalized (domain/normalize normalized)))))

(deftest multiple-dispatch-compiles-one-method-set
  (let [artifact (domain/compile-domain dispatch-spec)
        operation (get-in artifact [:operations :dispatch/settle])
        [cash credit] (:methods operation)
        account {:dispatch.account/balance-cents 1000}
        tender {:dispatch.cash/cents 250}]
    (is (= [[:dispatch/account :dispatch/cash]
            [:dispatch/account :dispatch/credit]]
           (:dispatch operation)))
    (is (nil? (:input operation)))
    (is (= 'typed.clojure/IFn (first (get-in operation [:typed-clojure :type]))))
    (is (= ['settle-method-0-triad 'settle-method-1-triad]
           (mapv #(get-in % [:hive-schemas :name]) (:methods operation))))
    (is (= [:cat :dispatch/account :dispatch/cash]
           (get-in cash [:hive-schemas :options :in])))
    (is (= 'dispatch.core/settle-credit (get-in credit [:hive-schemas :subject])))
    (is (nil? (get-in credit [:runtime :relation])))
    (is (= 2 (get-in artifact [:report :coverage :operations :methods])))
    (is (= 1 (get-in artifact [:report :coverage :operations :declared])))
    (testing "two same-arity methods are not a malli :function, and say so
              instead of fabricating one"
      (is (= :per-method (get-in operation [:malli :status])))
      (is (nil? (get-in operation [:malli :function-schema])))
      (is (some? (get-in cash [:malli :function-schema]))))
    (testing "a multi-argument relation is called with the argument vector,
              the shape hive-schemas' contract schema applies for an arglist :in"
      (is ((get-in cash [:runtime :relation])
           [account tender]
           {:dispatch.account/balance-cents 1250}))
      (is (false? ((get-in cash [:runtime :relation])
                   [account tender]
                   {:dispatch.account/balance-cents 1000}))))))

(deftest distinct-arity-methods-become-one-malli-function-schema
  (let [artifact (domain/compile-domain
                  (assoc-in dispatch-spec [:operations :dispatch/settle :methods]
                            [{:signature [:dispatch/account]
                              :output :dispatch/account
                              :handler 'dispatch.core/settle-zero}
                             {:signature [:dispatch/account :dispatch/cash]
                              :output :dispatch/account
                              :handler 'dispatch.core/settle-cash}]))
        operation (get-in artifact [:operations :dispatch/settle])]
    (is (nil? (get-in operation [:malli :status])))
    (is (some? (get-in operation [:malli :function-schema])))))

(deftest a-project-selects-the-derivations-it-wants
  (let [artifact (domain/compile-domain dispatch-spec {:facets [:malli]})
        operation (get-in artifact [:operations :dispatch/settle])
        cash (first (:methods operation))
        law (get-in artifact [:laws :dispatch/cash-credited])]
    (is (= [:malli] (get-in artifact [:report :facets])))
    (testing "the selected facet still projects"
      (is (some? (get-in cash [:malli :function-schema])))
      (is (some? (get-in artifact [:types :dispatch/account :runtime :validate]))))
    (testing "an unselected facet contributes nothing rather than an empty shell"
      (is (nil? (:typed-clojure operation)))
      (is (nil? (:typed-clojure (get-in artifact [:types :dispatch/account]))))
      (is (nil? (:hive-schemas cash)))
      (is (nil? (:ansatz law)))
      (is (nil? (:sample law)))
      (is (nil? (:wire artifact))))
    (testing "and the report counts only what ran"
      (is (= {:malli 2}
             (get-in artifact [:report :coverage :operations :methods-by-facet])))
      (is (zero? (get-in artifact [:report :coverage :laws :ansatz-obligations]))))))

(deftest an-unknown-facet-is-refused
  (is (thrown? #?(:clj clojure.lang.ExceptionInfo :cljs cljs.core/ExceptionInfo)
               (domain/compile-domain dispatch-spec {:facets [:sql]}))))

(deftest a-law-keeps-its-own-say-over-provability
  (testing "a project widening its selection never grants a law a target it
            withheld — the effective set is the intersection"
    (let [artifact (domain/compile-domain
                    (assoc-in dispatch-spec
                              [:laws :dispatch/cash-credited :targets] #{:sample})
                    {:facets [:malli :sample :ansatz]})
          law (get-in artifact [:laws :dispatch/cash-credited])]
      (is (some? (:sample law)))
      (is (nil? (:ansatz law)))
      (is (= [:sample] (:facets law)))
      (is (nil? (:ansatz (first (get-in artifact [:operations :dispatch/settle
                                                  :methods]))))))))

(deftest the-dispatch-facet-picks-the-first-accepting-method
  (let [account {:dispatch.account/balance-cents 1000}
        opted (domain/compile-domain
               dispatch-spec
               {:facets (conj facet/default-selection :dispatch)})
        dispatch (get-in opted [:operations :dispatch/settle :runtime :dispatch])]
    (testing "it is opt-in, so the default selection has no dispatcher"
      (is (nil? (get-in (domain/compile-domain dispatch-spec)
                        [:operations :dispatch/settle :runtime :dispatch]))))
    (is (= 'dispatch.core/settle-cash
           (:handler (dispatch [account {:dispatch.cash/cents 250}]))))
    (is (= 'dispatch.core/settle-credit
           (:handler (dispatch [account {:dispatch.credit/cents 250}]))))
    (testing "no method accepts a wrong arity or an unknown tender"
      (is (nil? (dispatch [account])))
      (is (nil? (dispatch [account {:dispatch.cash/cents 0}]))))))

(deftest a-project-can-fold-in-a-facet-of-its-own
  (let [sql {:facet/id :sql
             :facet/type (fn [{id :type/id}] {:sql {:table (name id)}})}
        artifact (domain/compile-domain dispatch-spec
                                        {:facets [:malli :sql]
                                         :registry (assoc facet/defaults :sql sql)})]
    (is (= "account" (get-in artifact [:types :dispatch/account :sql :table])))
    (is (= {:malli 3 :sql 3}
           (get-in artifact [:report :coverage :types :by-facet])))))

(def ^:private membership-spec
  {:domain/id :member/v1
   :domain/version "0.1.0"
   :types {:member/tender [:map {:closed true}
                           [:member.tender/kind [:enum :cash :credit :cheque]]]}
   :operations {}
   :laws
   {:member/known-kind
    {:kind :invariant
     :params {:input :member/tender}
     :assert [:in [:get [:var :input] :member.tender/kind]
              [:literal #{:cash :credit}]]
     :targets #{:ansatz}}}
   :machines {}})

(deftest a-law-outside-the-lowerable-subset-is-reported-unsupported
  (testing ":in over a literal set expands to a finite disjunction"
    (is (expr/ansatz-compatible? [:in [:var :x] [:literal #{:cash :credit}]]))
    (testing "and a bare collection is a literal in this language"
      (is (expr/ansatz-compatible? [:in [:var :x] #{:cash :credit}])))
    (let [artifact (domain/compile-domain membership-spec)]
      (is (= :ready-to-lower
             (get-in artifact [:laws :member/known-kind :ansatz :status])))
      (is (= 1 (get-in artifact [:report :coverage :laws :ansatz-obligations])))))
  (testing "over a field that is any keyword there is no closed encoding to state it in"
    (let [artifact (domain/compile-domain
                    (assoc-in membership-spec [:types :member/tender]
                              [:map {:closed true} [:member.tender/kind :keyword]]))]
      (is (= {:status :unsupported
              :refusal {:reason :path-not-an-integer
                        :paths [[:input :member.tender/kind]]}}
             (select-keys (get-in artifact [:laws :member/known-kind :ansatz])
                          [:status :refusal])))))
  (testing ":in over a value known only at runtime has nothing to expand, so it
            is reported unsupported rather than claimed lowerable"
    (is (not (expr/ansatz-compatible? [:in [:var :x] [:var :members]])))
    (let [artifact (domain/compile-domain
                    (assoc-in membership-spec
                              [:laws :member/known-kind :assert]
                              [:in [:get [:var :input] :member.tender/kind]
                               [:var :allowed]]))]
      (is (= :unsupported
             (get-in artifact [:laws :member/known-kind :ansatz :status])))
      (is (zero? (get-in artifact [:report :coverage :laws :ansatz-obligations])))
      (is (= 1 (get-in artifact [:report :coverage :laws :ansatz-unsupported])))
      (is (= [:member/known-kind]
             (get-in artifact [:report :assurance :unsupported-proofs])))))
  (testing ":get names a field, so a runtime-computed key is not lowerable
            either"
    (is (expr/ansatz-compatible? [:get [:var :input] :member.tender/kind]))
    (is (not (expr/ansatz-compatible? [:get [:var :input] [:var :field]])))))

(deftest rejects-two-methods-sharing-a-signature
  (let [result (domain/check
                {:domain/id :ambiguous/v1
                 :types {:ambiguous/in :string :ambiguous/out :string}
                 :operations
                 {:ambiguous/op
                  {:methods [{:signature [:ambiguous/in] :output :ambiguous/out}
                             {:signature [:ambiguous/in] :output :ambiguous/out}]}}
                 :laws {}
                 :machines {}})]
    (is (false? (:valid? result)))
    (is (= [:ambiguous/in]
           (:signature (first (filter #(= :ambiguous-dispatch (:kind %))
                                      (:errors result))))))))

(deftest reports-missing-references-per-method
  (let [result (domain/check
                {:domain/id :broken-method/v1
                 :types {:broken-method/in :string}
                 :operations
                 {:broken-method/op
                  {:methods [{:signature [:broken-method/in :broken-method/missing]
                              :output :broken-method/in}]}}
                 :laws {}
                 :machines {}})]
    (is (false? (:valid? result)))
    (is (= [:operations :broken-method/op :methods 0 :signature 1]
           (:path (first (filter #(= :missing-reference (:kind %))
                                 (:errors result))))))))
