(ns hive-domain.compat-test
  "The required-versus-provided pair: a provider that honours the caller exactly
   as far as the caller asked is compatible; one that strengthens the
   precondition or weakens the postcondition is refuted, with the state that
   broke it. Parameter names are mapped, never assumed equal."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.test.check.generators :as gen]
            [hive-domain.compat :as compat]
            [hive-domain.compat-pairs :as pairs]
            [hive-domain.expr :as expr]
            [hive-domain.examples.refine :as rf]
            #?(:clj [hive-domain.proof :as proof])
            [hive-test.trifecta :refer [deftrifecta]]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def small "The bounded domain of the checks here; every constant lies in it."
  (range -2 3))

(defn- v [x] [:var x])

;; ------------------------------------------------------------------ shapes

(def caller
  "A caller that requires x >= 0 and, of its result, only r >= 0."
  {:name :caller
   :params {:x :compat/int}
   :pre [:>= (v :x) 0]
   :post [:>= (v :result) 0]})

(def provider
  "Honours the caller: accepts x >= 0, and promises r >= 0 and a little more."
  {:name :provider
   :params {:x :compat/int}
   :pre [:>= (v :x) 0]
   :post [:and [:>= (v :result) 0] [:< (v :result) 100]]})

(deftest the-pair-is-stated-in-the-proof-shape
  (let [obs (compat/compatibility-obligations caller provider)]
    (is (= 2 (count obs)))
    (testing "the pre obligation is required-pre implies provided-pre"
      (is (= [:implies [:>= (v :x) 0] [:>= (v :x) 0]] (:expression (first obs)))))
    (testing "the post obligation is provided-post implies required-post"
      (is (= [:implies [:and [:>= (v :result) 0] [:< (v :result) 100]]
              [:>= (v :result) 0]]
             (:expression (second obs)))))
    (testing "the pair is in role order, ready to lower, each side named"
      (is (= [:pre :post] (map :role obs)))
      (is (= [:ready-to-lower :ready-to-lower] (map :status obs)))
      (is (every? #(= :compatibility (:kind %)) obs))
      (is (= [:caller] (distinct (map :required obs))))
      (is (= [:provider] (distinct (map :provided obs)))))
    (testing "and both satisfy the declared Obligation schema"
      (is (every? #(m/validate compat/Obligation %) obs)))
    #?(:clj
       (testing "a proof/attempt takes one unchanged"
         (is (= :refuted (:status (proof/attempt
                                   {:prove (fn [_] {:status :refuted})} (first obs)))))))))

(deftest a-compatible-provider-discharges-cleanly
  (testing "on the bounded domain"
    (let [{:keys [compatible? open counterexamples] :as report}
          (compat/check-compatibility {:model small} caller provider)]
      (is (true? compatible?))
      (is (empty? open))
      (is (empty? counterexamples))
      (is (= [:proven :proven]
             (map #(get-in report [:results % :status]) (sort (keys (:results report)))))
          "each half is proven, keyed by its own obligation id")
      (is (true? (compat/compatible? {:model small} caller provider)))))
  (testing "through the lowering"
    (let [report (compat/check-compatibility {:lower true} caller provider)]
      (is (true? (:compatible? report)))
      (is (= [:lowered :lowered]
             (map #(get-in report [:results % :status]) (sort (keys (:results report))))))))
  #?(:clj
     (testing "through a proof backend that kernel-verifies"
       (let [backend {:prove (fn [lowered]
                               (assoc (select-keys lowered [:theorem :params :prop :tactics])
                                      :status :proven))
                      :verify (constantly true)}
             report (compat/check-compatibility backend caller provider)]
         (is (true? (:compatible? report)))
         (is (= [:proven :proven]
                (map #(get-in report [:results % :status]) (sort (keys (:results report))))))))))

(deftest a-provider-that-strengthens-its-precondition-is-refuted
  (let [greedy (assoc provider :name :greedy :pre [:>= (v :x) 1])
        [pre-id post-id] (map :law (compat/compatibility-obligations caller greedy))
        report (compat/check-compatibility {:model small} caller greedy)]
    (testing "the pre obligation is open, with the state that breaks it"
      (is (false? (:compatible? report)))
      (is (= [pre-id] (:open report)))
      (is (= {:x 0} (get-in report [:counterexamples pre-id])))
      (is (= :refuted (get-in report [:results pre-id :status]))))
    (testing "and the post half is untouched"
      (is (= :proven (get-in report [:results post-id :status]))))
    (testing "the failing obligation is named by role and by side"
      (is (= :pre (get-in report [:obligations pre-id :role])))
      (is (= :greedy (get-in report [:obligations pre-id :provided]))))
    (testing "compatible? is false"
      (is (false? (compat/compatible? {:model small} caller greedy))))))

(deftest a-provider-that-weakens-its-postcondition-is-refuted
  (let [vague (assoc provider :name :vague :post [:>= (v :result) -1])
        [pre-id post-id] (map :law (compat/compatibility-obligations caller vague))
        report (compat/check-compatibility {:model small} caller vague)]
    (testing "the post obligation is open, with the state that breaks it"
      (is (false? (:compatible? report)))
      (is (= [post-id] (:open report)))
      (is (= {:result -1} (get-in report [:counterexamples post-id])))
      (is (= :refuted (get-in report [:results post-id :status]))))
    (testing "the pre half still holds"
      (is (= :proven (get-in report [:results pre-id :status]))))
    (testing "and the failing obligation says which side is at fault"
      (is (= :post (get-in report [:obligations post-id :role])))
      (is (= :vague (get-in report [:obligations post-id :provided]))))))

(deftest both-halves-can-be-wrong-at-once
  (let [bad {:name :bad :params {:x :compat/int} :pre [:>= (v :x) 2] :post true}
        report (compat/check-compatibility {:model small} caller bad)]
    (is (false? (:compatible? report)))
    (is (= 2 (count (:open report))))
    (is (= [:pre :post] (map #(get-in report [:obligations % :role]) (:open report)))
        "open follows the pair's own order")
    (is (= 2 (count (:counterexamples report)))
        "each half is refuted on a state, and carries its own")))

(deftest a-stronger-postcondition-is-still-compatible
  (testing "a provider may promise more than the caller needs"
    (let [strict {:name :strict :params {:x :compat/int} :pre [:>= (v :x) 0]
                  :post [:= (v :result) 7]}]
      (is (true? (compat/compatible? {:model small} caller strict))))))

(deftest a-weaker-precondition-is-still-compatible
  (testing "a provider may accept more than the caller can make"
    (let [liberal {:name :liberal :params {:x :compat/int} :pre true
                   :post [:>= (v :result) 0]}]
      (is (true? (compat/compatible? {:model small} caller liberal))))))

;; --------------------------------------------------------- name mapping

(def keyed-caller
  "The caller names its parameter `a` and its result `out`."
  {:name :caller-keyed :params {:a :compat/int}
   :pre [:>= (v :a) 0]
   :post [:>= (v :out) 0]})

(def keyed-provider
  "The provider names the same two `b` and `:result`."
  {:name :provider-keyed :params {:b :compat/int}
   :pre [:>= (v :b) 0]
   :post [:and [:>= (v :result) 0] [:< (v :result) 100]]})

(deftest parameters-and-results-are-mapped-not-assumed-equal
  (testing "without a mapping the two sides do not meet"
    (let [[pre-id _] (map :law (compat/compatibility-obligations
                                keyed-caller keyed-provider))
          report (compat/check-compatibility {:model small} keyed-caller keyed-provider)]
      (is (false? (:compatible? report)))
      (is (= [pre-id] (:open report)) "a is free on the left, unconstrained on the right")
      (is (= [:a] (:unmapped report))
          "a has no partner; out is recognised as the result and needs none")))
  (testing "mapped, the requirement is renamed onto the provider's name"
    (let [obs (compat/compatibility-obligations keyed-caller keyed-provider {:a :b})]
      (is (= [:implies [:>= (v :b) 0] [:>= (v :b) 0]] (:expression (first obs)))
          "the required precondition now speaks of b")
      (is (= [:implies [:and [:>= (v :result) 0] [:< (v :result) 100]]
              [:>= (v :result) 0]]
             (:expression (second obs)))
          "the result is canonicalised on both sides with no mapping at all"))
    (let [report (compat/check-compatibility {:model small}
                                              keyed-caller keyed-provider {:a :b})]
      (is (true? (:compatible? report)))
      (is (empty? (:unmapped report)))))
  (testing "the required contract may carry the mapping itself"
    (let [carried (assoc keyed-caller :param-map {:a :b})]
      (is (true? (compat/compatible? {:model small} carried keyed-provider)))
      (is (empty? (:unmapped (compat/check-compatibility {:model small}
                                                          carried keyed-provider))))))
  (testing "and a mapped provider that strengthens is still caught"
    (let [greedy (assoc keyed-provider :pre [:>= (v :b) 1])
          report (compat/check-compatibility {:model small} keyed-caller greedy {:a :b})]
      (is (false? (:compatible? report)))
      (is (= {:b 0} (first (vals (:counterexamples report))))))))

(deftest substitution-is-simultaneous-and-leaves-literals-alone
  (is (= [:and [:= (v :y) (v :x)] [:literal (v :x)]]
         (compat/subst [:and [:= (v :x) (v :y)] [:literal (v :x)]]
                       {:x (v :y) :y (v :x)})))
  (is (= [:and [:= (v :b) (v :a)] [:literal (v :x)]]
         (compat/rename [:and [:= (v :x) (v :y)] [:literal (v :x)]]
                        {:x :b :y :a}))
      "a literal is a value, so a variable inside one is not renamed"))

(deftest an-unmapped-variable-is-reported
  (testing "a required name the provider never uses and nothing maps"
    (let [report (compat/check-compatibility {:model small} keyed-caller
                                              (dissoc keyed-provider :params))]
      (is (= [:a] (:unmapped report)))))
  (testing "a name both sides declare needs no mapping"
    (is (empty? (compat/unmapped caller provider)))))

(deftest a-mapping-onto-a-variable-nothing-binds-is-reported-not-proven
  ;; The regression: {:a :b} where the provider neither declares nor reads :b
  ;; renames the required demand onto a name nothing constrains, so the
  ;; implication holds for free and the whole check used to answer :proven.
  (let [provider* {:name :provider-unbound :params {:x :compat/int}
                   :pre [:>= (v :x) 0] :post [:>= (v :result) 0]}
        report (compat/check-compatibility {:model small} keyed-caller provider* {:a :b})
        [pre-id _] (map :law (compat/compatibility-obligations keyed-caller provider* {:a :b}))]
    (testing "the variable is named unmapped"
      (is (= [:a] (:unmapped report)))
      (is (= [:a] (compat/unmapped keyed-caller provider* {:a :b}))))
    (testing "and the obligation reading it is unsupported, never :proven"
      (is (false? (:compatible? report)))
      (is (= [pre-id] (:open report)))
      (is (= :unsupported (get-in report [:results pre-id :status])))
      (is (= :unbound-variable (get-in report [:results pre-id :reason])))
      (is (= {:reason :unbound-variable :variable :b}
             (get-in report [:obligations pre-id :refusal]))
          "the refusal names the PROVIDER-side target :b nothing binds"))
    (testing "a provider with no params at all is reported the same way"
      (let [bare {:name :bare-unbound :params {} :pre true :post [:>= (v :result) 0]}
            r (compat/check-compatibility {:model small} keyed-caller bare {:a :b})]
        (is (= [:a] (:unmapped r)))
        (is (false? (:compatible? r)))))
    (testing "a target the provider DOES read is covered"
      (let [reading (assoc provider* :pre [:>= (v :b) 0])]
        (is (empty? (compat/unmapped keyed-caller reading {:a :b})))
        (testing "but it takes x, which the caller never gives, and not b"
          (is (false? (compat/compatible? {:model small} keyed-caller reading {:a :b}))))
        (testing "and once it declares b instead, the check discharges"
          (is (true? (compat/compatible? {:model small} keyed-caller
                                         (assoc reading :params {:b :compat/int}) {:a :b}))))))))

(deftest a-vector-params-binder-is-typed-never-nil
  (testing "a side declaring names alone binds them untyped, with no bound"
    (let [names {:name :names :params [:n] :pre [:>= (v :n) 0]
                 :post [:>= (v :result) 0]}
          [pre post] (compat/compatibility-obligations names names)]
      (is (= {:n :hive-domain/untyped} (:binders pre)))
      (is (every? #(m/validate compat/Obligation %) [pre post])
          "a nil binder fails :qualified-keyword; untyped passes it")
      (is (= {} (:bounds pre)) "untyped names no schema, so it places no bound")
      (is (true? (compat/compatible? {:model small} names names)))))
  (testing "the refine layer's vector params still round-trip"
    (let [op {:params [:n] :pre [:>= (v :n) 0] :post [:= (v :refine/ret) (v :n)]
              :frame #{} :result (v :n)}]
      (is (m/validate rf/Contract op))
      (is (every? #(m/validate compat/Obligation %)
                  (compat/compatibility-obligations (assoc op :name :wants) op))))))

;; ----------------------------------------------------------- obligations

(deftest bounds-and-encodings-come-from-the-provider
  (let [typed (assoc provider :types {:compat/small {:schema [:int {:min 0 :max 3}]}
                                      :compat/kind {:schema [:enum :a :b]}}
                     :params {:x :compat/small :k :compat/kind})
        caller* (assoc caller :params {:x :compat/small :k :compat/kind}
                       :pre [:and [:>= (v :x) 0] [:= (v :k) :a]])
        [pre post] (compat/compatibility-obligations caller* typed)]
    (is (= {[:x] {:min 0 :max 3}} (:bounds pre)) "a bound comes from the provider's types")
    (is (= {[:k] [:a :b]} (:encodings pre)) "an enum path is encoded, keyed by path")
    (is (= {:k :compat/kind :x :compat/small} (:binders pre)))
    (is (= {} (:binders post)) "the post reads only the result")
    (testing "an obligation carrying :encodings still conforms to its own schema"
      (is (every? #(m/validate compat/Obligation %) [pre post])
          "the closed map declares :encodings, so the enum case is not an extra key")
      (is (nil? (m/explain compat/Obligation pre))))))

(deftest a-missing-side-assertion-is-true
  (testing "no :pre reads as `true`, so the caller demands nothing of the input"
    (let [nothing {:name :nothing :params {:x :compat/int}}
          lax {:name :lax :params {:x :compat/int} :post true}]
      (is (= [:implies true true]
             (:expression (first (compat/compatibility-obligations nothing lax)))))
      (is (true? (compat/compatible? {:model small} nothing lax)))))
  (testing "and no :post promises `true`, so only a caller wanting nothing is met"
    (let [bare {:name :bare :params {:x :compat/int} :pre [:>= (v :x) 0]}
          wants-nothing {:name :wants-nothing :params {:x :compat/int}
                         :pre [:>= (v :x) 0]}
          report (compat/check-compatibility {:model small} caller bare)]
      (is (= [:implies true true]
             (:expression (second (compat/compatibility-obligations wants-nothing bare)))))
      (is (true? (compat/compatible? {:model small} wants-nothing bare)))
      (testing "a caller that needs something of the result is refuted"
        (is (= [:implies true [:>= (v :result) 0]]
               (:expression (second (compat/compatibility-obligations caller bare)))))
        (is (false? (:compatible? report)))
        (is (= :post (get-in report [:obligations (first (:open report)) :role])))))))

(deftest an-expression-outside-the-subset-is-unsupported-not-approximated
  (let [nonlinear (assoc provider :name :nonlinear
                         :post [:>= [:* (v :result) (v :x)] 0])
        [pre post] (compat/compatibility-obligations caller nonlinear)]
    (is (= :ready-to-lower (:status pre)))
    (is (= :unsupported (:status post)))
    (is (= :outside-the-ansatz-subset (:reason post)))
    (is (= {:reason :nonlinear-product :operator :*} (:refusal post)))
    (testing "and it is never counted as discharged"
      (let [report (compat/check-compatibility {:lower true} caller nonlinear)]
        (is (false? (:compatible? report)))
        (is (= [(:law post)] (:open report)))))))

(deftest the-model-backend-does-not-prove-an-unsupported-lowering
  ;; The regression: enumeration found no failing state, so the whole check
  ;; answered :proven / :compatible? true, though nothing lowered the law.
  (let [nonlinear-pre (assoc provider :name :nonlinear-pre
                             :pre [:>= [:* (v :x) (v :x)] 0])
        [pre-id post-id] (map :law (compat/compatibility-obligations
                                    caller nonlinear-pre))
        report (compat/check-compatibility {:model small} caller nonlinear-pre)]
    (testing "the nonlinear pre stays unsupported and open"
      (is (= :unsupported (:status (first (compat/compatibility-obligations
                                           caller nonlinear-pre)))))
      (is (false? (:compatible? report)))
      (is (= [pre-id] (:open report)))
      (is (= :unsupported (get-in report [:results pre-id :status])))
      (is (= :nonlinear-product (get-in report [:results pre-id :reason]))
          "the result carries the precise cause, not just the bucket")
      (is (= {:reason :nonlinear-product :operator :*}
             (get-in report [:results pre-id :refusal])))
      (is (false? (compat/compatible? {:model small} caller nonlinear-pre))))
    (testing "the supported half is still discharged on its own"
      (is (= :proven (get-in report [:results post-id :status]))))
    (testing "a breaking state is kept as a counterexample beside the unsupported status"
      (let [wrong (assoc nonlinear-pre :pre [:< [:* (v :x) (v :x)] -1])
            [p _] (map :law (compat/compatibility-obligations caller wrong))
            r (compat/check-compatibility {:model small} caller wrong)]
        (is (= :unsupported (get-in r [:results p :status]))
            "a refutation is sound, a proof is not: the status stays unsupported")
        (is (= {:x 0} (get-in r [:counterexamples p])))))))

(deftest a-backend-keeps-the-precise-reason-of-a-refused-statement
  ;; A statement that already refused the law keeps its precise cause whatever
  ;; the backend. The proof path used to flatten `:unbound-variable` into a
  ;; lowering refusal, which is the bucket under another name.
  (let [unbound {:name :provider-unbound :params {:x :compat/int}
                 :pre [:>= (v :x) 0] :post [:>= (v :result) 0]}
        [pre-id _] (map :law (compat/compatibility-obligations
                              keyed-caller unbound {:a :b}))]
    (testing "a prove backend is not asked to lower what the statement refused"
      (let [backend {:prove (fn [lowered]
                              (assoc (select-keys lowered [:theorem :params :prop :tactics])
                                     :status :proven))
                     :verify (constantly true)}
            report (compat/check-compatibility backend keyed-caller unbound {:a :b})]
        (is (= :unsupported (get-in report [:results pre-id :status])))
        (is (= :unbound-variable (get-in report [:results pre-id :reason])))
        (is (= {:reason :unbound-variable :variable :b}
               (get-in report [:results pre-id :refusal])))
        (is (false? (:compatible? report)))))
    (testing "and so is the lowering alone"
      (let [report (compat/check-compatibility {:lower true} keyed-caller unbound {:a :b})]
        (is (= :unsupported (get-in report [:results pre-id :status])))
        (is (= :unbound-variable (get-in report [:results pre-id :reason])))))
    (testing "a no-backend report says no backend, having refused nothing further"
      (let [report (compat/check-compatibility nil keyed-caller unbound {:a :b})]
        (is (= :unsupported (get-in report [:results pre-id :status])))
        (is (= :unbound-variable (get-in report [:results pre-id :reason])))))))

(deftest an-invalid-contract-is-reported-not-guessed
  (testing "an assertion that is not an expression names the side that broke"
    (let [bad (compat/compatibility-obligations (assoc caller :pre ["nope"]) provider)]
      (is (= :invalid-contract (:error bad)))
      (is (= :required (:which bad)))
      (is (some? (:explain bad)))))
  (testing "and check-compatibility answers no verdict rather than true"
    (is (false? (:compatible? (compat/check-compatibility
                               {:model small} (assoc caller :pre ["nope"]) provider)))))
  (testing "a contract conforms to its own schema, and an open map passes with an extra"
    (is (m/validate compat/Contract caller))
    (is (m/validate compat/Contract (assoc caller :nope 1)))
    (is (m/validate compat/Contract {}))
    (is (not (m/validate compat/Contract (assoc caller :pre ["nope"]))))))

(deftest the-obligation-ids-name-the-role-and-both-sides
  (let [[pre post] (compat/compatibility-obligations caller provider)]
    (is (= "pre-caller--provider" (name (:law pre))))
    (is (= "post-caller--provider" (name (:law post))))
    (is (= "hive-domain.compat" (namespace (:law pre)))))
  (testing "unnamed sides get a stable fallback"
    (let [[pre] (compat/compatibility-obligations {} {})]
      (is (= "pre-required--provided" (name (:law pre)))))))

(deftest no-backend-discharges-nothing
  (let [report (compat/check-compatibility nil caller provider)]
    (is (false? (:compatible? report)))
    (is (= 2 (count (:open report))))
    (is (every? #(= :no-backend (get-in report [:results % :reason]))
                (:open report)))))

;; ----------------------------------------------- what the signatures say

(defn- enumerated
  "The report on `pair` through the `:model` backend over its own domain."
  [{:keys [required provided param-map domain]}]
  (compat/check-compatibility {:model domain} required provided param-map))

(deftest an-incompatible-pair-is-never-compatible
  (doseq [[id {:keys [why] :as pair}] pairs/incompatible]
    (testing (str id ": " why)
      (let [report (enumerated pair)]
        (is (false? (:compatible? report)))
        (is (seq (:open report)))
        (is (every? #(m/validate compat/Obligation %) (vals (:obligations report))))))))

(deftest a-compatible-pair-stays-compatible
  (doseq [[id pair] pairs/compatible]
    (testing id
      (let [report (enumerated pair)]
        (is (true? (:compatible? report)) (pr-str (:results report)))
        (is (every? #(m/validate compat/Obligation %) (vals (:obligations report))))))))

(deftest a-pair-once-misread-is-never-compatible
  (doseq [[id {:keys [kind why] :as pair}] pairs/misread]
    (testing (str kind " " id ": " why)
      (let [report (enumerated pair)]
        (is (false? (:compatible? report)))
        (is (seq (:open report)))
        (is (every? #(m/validate compat/Obligation %) (vals (:obligations report))))))))

(deftest a-compatible-pair-near-a-misread-one-stays-compatible
  (doseq [[id pair] pairs/compatible-too]
    (testing id
      (let [report (enumerated pair)]
        (is (true? (:compatible? report)) (pr-str (:results report)))))))

(deftest a-pair-that-fits-and-is-refused-says-why
  (doseq [[id {:keys [reason] :as pair}] pairs/refused-although-compatible]
    (testing id
      (let [report (enumerated pair)]
        (is (false? (:compatible? report)))
        (is (contains? (into #{} (map (comp :reason :refusal)) (vals (:results report)))
                       reason))))))

(deftest a-type-id-no-table-defines-is-reported
  (let [undefined {:params {:x :q/real} :pre [:> (v :x) 0]}
        defined (assoc undefined :types {:q/real {:schema :int}})]
    (is (= [:q/real] (:undefined-types (compat/check-compatibility {:model small} undefined undefined))))
    (testing "of a result as of a parameter, each once and in order"
      (is (= [:q/answer :q/real]
             (:undefined-types (compat/check-compatibility
                                {:model small} (assoc undefined :output :q/answer)
                                (assoc undefined :output :q/answer))))))
    (testing "not one a side defines, nor a parameter without a type"
      (is (not (contains? (compat/check-compatibility {:model small} undefined defined)
                          :undefined-types)))
      (is (not (contains? (compat/check-compatibility {:model small} {:params [:x]} {:params [:x]})
                          :undefined-types))))))

(defn- refusals [id]
  (let [{:keys [required provided param-map]} (get pairs/incompatible id)]
    (mapv :refusal (compat/compatibility-obligations required provided param-map))))

(deftest a-refusal-names-what-parts-the-signatures
  (is (= {:reason :names-mapped-together :names [:a :b] :onto :x}
         (first (refusals :two-names-on-one))))
  (is (= [{:reason :type-not-contained :parameter :x :required :p/rec-opt :provided :p/rec-mid} nil]
         (refusals :optional-field-becomes-required)))
  (is (= [{:reason :parameter-not-given :parameter :y} nil]
         (refusals :parameter-the-caller-never-gives)))
  (is (= [nil {:reason :frame-not-contained :variables [:n]}] (refusals :wider-frame))))

(deftest a-narrower-type-is-an-obligation-on-the-caller
  (let [{:keys [required provided]} (:narrower-parameter pairs/incompatible)
        [pre] (compat/compatibility-obligations required provided)]
    (is (= [:implies true [:and [:<= (v :x) 1] [:<= (v :x) 1]]] (:expression pre)))
    (is (= {[:x] {:min 0 :max 3}} (:bounds pre)) "stated for every x the caller may give")
    (is (= {:x 2} (first (vals (:counterexamples
                                (enumerated (:narrower-parameter pairs/incompatible)))))))))

;; ------------------------------------------------------------ properties

(def gen-assertion
  "A closed integer assertion over x, r and the constants of `small`."
  (gen/let [op (gen/elements [:< :<= :>= :> :=])
            a (gen/elements [(v :x) (v :result)])
            b (gen/elements (concat [(v :x) (v :result)] small))]
    [op a b]))

(defn- contract-of
  "A contract over {:x} with the result in :post, from `pre` and `post`."
  [pre post]
  {:name :generated :params {:x :compat/int} :pre pre :post post})

(deftest a-provider-differing-in-an-incompatible-way-is-caught
  (doseq [i (range 30)
          :let [pre (gen/generate gen-assertion 20 i)
                post (gen/generate gen-assertion 20 (+ i 1000))
                required (contract-of pre post)
                tighter (gen/generate gen-assertion 20 (+ i 2000))
                wider (gen/generate gen-assertion 20 (+ i 3000))]]
    (testing (pr-str [pre post tighter wider])
      (testing "an identical provider is always compatible"
        (is (true? (compat/compatible? {:model small} required (contract-of pre post)))))
      (testing "a strengthened provider pre is refuted or already implied"
        (let [strengthened (contract-of [:and pre tighter] post)
              [pre-id _] (map :law (compat/compatibility-obligations required strengthened))
              r (compat/check-compatibility {:model small} required strengthened)]
          (if (:compatible? r)
            (is (empty? (:open r)))
            (is (contains? (:counterexamples r) pre-id)))))
      (testing "a weakened provider post is refuted or already implied"
        (let [weakened (contract-of pre [:or post wider])
              [_ post-id] (map :law (compat/compatibility-obligations required weakened))
              r (compat/check-compatibility {:model small} required weakened)]
          (if (:compatible? r)
            (is (empty? (:open r)))
            (is (contains? (:counterexamples r) post-id)))
          (testing "and a refutation is honest: the state really breaks it"
            (when-let [state (get-in r [:counterexamples post-id])]
              (is (not (true? (expr/evaluate [:implies [:or post wider] post] state)))))))))))

(deftest a-stronger-provider-on-both-sides-stays-compatible
  (doseq [i (range 20)
          :let [pre (gen/generate gen-assertion 20 i)
                post (gen/generate gen-assertion 20 (+ i 500))
                c (contract-of pre post)
                narrow (contract-of [:and pre (gen/generate gen-assertion 20 i)] post)
                strong (contract-of pre [:and post (gen/generate gen-assertion 20 i)])]]
    (testing (pr-str [pre post])
      (is (true? (compat/compatible? {:model small} c c)) "reflexive")
      (is (true? (compat/compatible? {:model small} c narrow)) "a stronger pre is compatible")
      (is (true? (compat/compatible? {:model small} c strong)) "a stronger post is compatible"))))

;; ------------------------------------------------ refine and trifecta wiring

(deftest a-refinement-contract-pair-round-trips
  (testing "compat speaks the same expression language as the refinement layer"
    (let [op {:params [:n] :pre [:>= (v :n) 0]
              :post [:= [:var :refine/ret] [:+ [:var :old/x] (v :n)]] :frame #{:x}
              :effect {:x [:+ (v :x) (v :n)]} :result [:+ (v :x) (v :n)]}
          caller* (assoc op :name :wants)]
      (is (m/validate rf/Contract op))
      (is (true? (compat/compatible? {:model (range 0 3)} caller* op)))))
  (testing "a caller that demands a constant result is refuted"
    (let [op {:params [:n] :pre true :post [:= [:var :refine/ret] (v :n)] :frame #{}}
          caller* (assoc op :name :wants :post [:= [:var :refine/ret] 3])]
      (is (false? (compat/compatible? {:model [0 1 2 3]} caller* op))))))

(defn statements?
  "The obligations of `[required provided param-map]` are both stated, in role
   order, and conform. The trifecta's `:pred` over the obligations."
  [[required provided param-map]]
  (let [obs (compat/compatibility-obligations required provided param-map)]
    (boolean (and (vector? obs) (= [:pre :post] (map :role obs))
                  (every? #(m/validate compat/Obligation %) obs)))))

(def pair-triples
  "The compatible pair, the two refutable ones, and the mapped pair, each as
   the argument vector `compatibility-obligations` takes."
  [[caller provider nil]
   [caller (assoc provider :pre [:>= (v :x) 1]) nil]
   [caller (assoc provider :post [:>= (v :result) -1]) nil]
   [keyed-caller keyed-provider {:a :b}]])

(deftrifecta compatibility-obligation-pair
  compat/compatibility-obligations
  {:golden-path "test/hive_domain/golden/compat-pair.edn"
   :cases (into (sorted-map) (map-indexed (fn [i t] [(str "pair-" i) t]) pair-triples))
   :gen (gen/elements pair-triples)
   :apply? true
   :xf (fn [obs] (mapv #(select-keys % [:law :role :status :expression]) obs))
   :pred statements?
   :mutations [["pre-never-implied" (fn [[_ p m]] [(assoc caller :pre [:>= (v :x) 2]) p m])]
               ["post-never-implied" (fn [[r p m]] [r (assoc p :post [:= (v :result) 99]) m])]
               ["role-swap" (fn [[r p m]] [p r m])]]})
(deftest a-refuting-backend-refutes-both-halves-and-names-the-obligation
  #?(:clj
     (let [backend {:prove (fn [lowered] {:status :refuted
                                          :counterexample {:theorem (:theorem lowered)}})
                    :verify (constantly true)}
           report (compat/check-compatibility backend caller provider)]
       (is (false? (:compatible? report)))
       (is (= ["hive_domain_compat_pre_caller__provider"
               "hive_domain_compat_post_caller__provider"]
              (map #(name (get-in report [:counterexamples % :theorem])) (:open report)))
           "the lowered theorem name of each half, in the pair's order"))))
