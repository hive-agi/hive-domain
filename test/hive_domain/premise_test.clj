(ns hive-domain.premise-test
  "A premise that holds nowhere makes its law vacuous. No law kind may carry
   one in silence: false by its form it is refused, false by evaluation it is
   named and earns no evidence, and where nothing can be evaluated the answer
   is unknown."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.certificate :as certificate]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.proof :as proof]
            [hive-domain.premise :as premise]
            [hive-domain.expr :as expr]
            [hive-domain.machine :as machine]
            [hive-domain.workspace :as workspace]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private flag [:get [:var :state] :flag])
(def ^:private raised [:= flag true])
(def ^:private contradiction [:and raised [:not raised]])

(def ^:private roles
  "Every way a law takes a premise. The variables of a method's law are typed by
   its signature, or by the law's own `:params` as well."
  [:invariant :liveness :leads-to :always-eventually :step :method :typed-method :free])

(def ^:private method? #{:method :typed-method})

(defn- law-of [role premise]
  (cond-> {:kind (if (#{:step :method :typed-method :free} role) :relation role)
           :params {:state :flag/state} :when premise :assert raised}
    (= :step role) (assoc :checked-on {:transition :flag/never})
    (method? role) (assoc :params (if (= :typed-method role)
                                    {:input :flag/state :output :flag/state}
                                    {})
                          :assert [:= [:get [:var :output] :flag] [:get [:var :output] :flag]])))

(defn- flag-spec
  "A flag set and cleared in turn, with `:flag/law` in `role` under `premise`.
   `:flag/never` is a transition no state enables: a step law must cover its
   guard, so only there can a valid one have a premise that holds nowhere."
  [role premise]
  (let [step (fn [id guard value]
               {:id id :state :flag/state :input :flag/input :input-domain [:go]
                :guard guard :updates {:flag value}})]
    {:domain/id :flag/v1
     :types {:flag/state [:map {:closed true} [:flag :boolean]]
             :flag/input [:enum :go]}
     :operations (if (method? role)
                   {:flag/flip {:input :flag/state :output :flag/state :law :flag/law}}
                   {})
     :laws {:flag/law (law-of role premise)}
     :machines {:flag/machine
                {:state :flag/state :initial {:flag false}
                 :invariants (if (= :invariant role) [:flag/law] [])
                 :liveness (if (#{:liveness :leads-to :always-eventually} role) [:flag/law] [])
                 :transitions {:flag/set (step :flag/set [:= flag false] true)
                               :flag/clear (step :flag/clear raised false)
                               :flag/never (step :flag/never contradiction false)}}}}))

(def ^:private by-input
  "`contradiction` of a method's input."
  [:and [:= [:get [:var :input] :flag] true] [:not [:= [:get [:var :input] :flag] true]]])

(def ^:private agreeable
  "A backend that proves whatever it is asked."
  {:prove #(assoc (select-keys % [:theorem :params :prop]) :status :proven)
   :verify (constantly true)})

(defn- bundle-of [compile spec data]
  (evidence/bundle (proof/prove! (compile spec) agreeable) (merge {:module "flag"} data)))

(defn- contradiction-for [role] (if (method? role) by-input contradiction))

(defn- satisfiable-for [role]
  (if (method? role) [:= [:get [:var :input] :flag] true] raised))

(deftest a-premise-false-by-its-form-is-refused-for-every-law-kind
  (doseq [role roles
          premise [nil false [:literal nil] [:literal false]]
          :let [spec (flag-spec role premise)
                {:keys [valid? errors]} (domain/check spec)]]
    (testing (pr-str role premise)
      (is (false? valid?))
      (is (= [{:kind :law :subject [:law :flag/law :when] :reason :premise-never-holds
               :when premise}]
             (filter #(= :premise-never-holds (:reason %)) errors)))
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"premise-never-holds"
                            (domain/compile-domain spec))))))

(deftest a-premise-no-valuation-satisfies-is-named-for-every-law-kind
  (doseq [role roles
          premise [(contradiction-for role) [:and nil true]]
          :let [{:keys [valid? vacuous-premises unknown-premises machines]}
                (domain/check (flag-spec role premise))
                on-machine (get-in machines [:flag/machine :vacuous-premises])]]
    (testing (pr-str role premise)
      (is (true? valid?))
      (is (= [:flag/law] vacuous-premises))
      (is (nil? unknown-premises))
      (is (= (if (#{:method :typed-method :free} role) [] [:flag/law]) on-machine)))))

(deftest a-premise-some-valuation-satisfies-is-not-named
  (doseq [role (remove #{:step} roles)
          :let [checked (domain/check (flag-spec role (satisfiable-for role)))]]
    (testing (pr-str role)
      (is (:valid? checked))
      (is (= {} (select-keys checked [:vacuous-premises :unknown-premises])))
      (is (= [] (get-in checked [:machines :flag/machine :vacuous-premises])))))
  (testing "a step law named because its transition never fires has a premise that holds"
    (let [checked (domain/check (flag-spec :step raised))]
      (is (= [:flag/law] (get-in checked [:machines :flag/machine :vacuous-premises])))
      (is (not (contains? checked :vacuous-premises))))))

(defn- unbounded
  "`spec` with a state type no enumeration covers."
  [spec]
  (-> spec
      (assoc-in [:types :flag/state] [:map {:closed true} [:flag :boolean] [:note :string]])
      (assoc-in [:machines :flag/machine :initial] {:flag false :note ""})
      (assoc-in [:machines :flag/machine :transitions] {})))

(deftest a-premise-nothing-can-evaluate-is-unknown-and-not-fine
  (doseq [role (remove #{:step} roles)
          premise [(contradiction-for role) (satisfiable-for role)]
          :let [checked (domain/check (unbounded (flag-spec role premise)))]]
    (testing (pr-str role premise)
      (is (:valid? checked))
      (is (= {:flag/law {:reason :unbounded-string :field :note}} (:unknown-premises checked)))
      (is (not (contains? checked :vacuous-premises)))))
  (testing "a premise that reads nothing needs no domain"
    (let [checked (domain/check (unbounded (flag-spec :invariant [:and nil true])))]
      (is (= [:flag/law] (:vacuous-premises checked)))
      (is (not (contains? checked :unknown-premises)))))
  (testing "a variable no declaration types is unknown too"
    (let [spec (assoc-in (flag-spec :free [:= [:var :other] 1]) [:laws :flag/law :params] {})]
      (is (= {:flag/law {:reason :untyped-variable :variable :other}}
             (:unknown-premises (domain/check spec)))))))

(deftest never-is-said-only-after-every-valuation-was-evaluated
  (let [pair (fn [premise]
               (-> (flag-spec :free premise)
                   (assoc-in [:types :flag/number] [:int {:min 0 :max 400}])
                   (assoc-in [:laws :flag/law :params] {:a :flag/number :b :flag/number})
                   domain/check
                   (select-keys [:vacuous-premises :unknown-premises])))]
    (is (= {:unknown-premises {:flag/law {:reason :budget
                                          :limit premise/valuation-budget}}}
           (pair [:< [:+ [:var :a] [:var :b]] 0])))
    (is (= {} (pair [:= [:+ [:var :a] [:var :b]] 3])) "found before the limit"))
  (testing "a valuation that raises decides nothing"
    (is (= {:flag/law {:reason :evaluation-raised}}
           (:unknown-premises (domain/check (flag-spec :free [:< flag 1])))))))

(deftest a-premise-is-judged-over-every-use-of-its-law
  (let [sliced (assoc-in (flag-spec :invariant raised)
                         [:machines :flag/machine :transitions] {})
        off-only (assoc-in sliced [:machines :flag/machine :state-domain] [{:flag false}])
        both (assoc-in off-only [:machines :flag/other]
                       (get-in sliced [:machines :flag/machine]))
        named (fn [checked]
                [(:vacuous-premises checked)
                 (get-in checked [:machines :flag/machine :vacuous-premises])
                 (get-in checked [:machines :flag/other :vacuous-premises])])]
    (testing "a declared state domain is what the premise is evaluated over"
      (is (= [[:flag/law] [:flag/law] nil] (named (domain/check off-only)))))
    (testing "vacuous on one machine and not on the other"
      (is (= [nil [:flag/law] []] (named (domain/check both)))))
    (testing "and the machine where it is vacuous earns nothing for it"
      (let [checked {:verdict :ok :distinct-states 2 :laws [:flag/law]}
            bundle (bundle-of domain/compile-domain both
                              {:model-checks {:flag/machine checked :flag/other checked}})]
        (is (= [:unproven :model-checked]
               (map #(get-in bundle [:machines % :invariants :flag/law :status])
                    [:flag/machine :flag/other])))))))

;; --- which states an invariant's premise is judged over ----------------------------

(defn- sliced-spec
  "A machine whose own `:state-domain` is narrower than its transitions'. The
   premise holds at `{:flag true}`, which only the transitions declare and
   which is reachable."
  []
  (let [wide [{:flag false} {:flag true}]
        step (fn [id from to]
               {:id id :state :flag/state :input :flag/input :input-domain [:go]
                :state-domain wide :guard [:= flag from] :updates {:flag to}})]
    {:domain/id :flag/v1
     :types {:flag/state [:map {:closed true} [:flag :boolean]] :flag/input [:enum :go]}
     :laws {:flag/law {:kind :invariant :params {:state :flag/state} :targets #{:ansatz}
                       :when raised :assert raised}}
     :machines {:flag/machine
                {:state :flag/state :initial {:flag false} :state-domain [{:flag false}]
                 :invariants [:flag/law]
                 :transitions {:flag/set (step :flag/set false true)
                               :flag/clear (step :flag/clear true false)}}}}))

;; --- evidence ---------------------------------------------------------------------

(def ^:private run-data
  {:module "flag"
   :model-checks {:flag/machine {:verdict :ok :distinct-states 2 :laws [:flag/law]}}
   :tests {:flag/law {:seeds [1] :trials 100}}})

(defn- statuses [bundle]
  (into #{} (keep identity)
        [(get-in bundle [:laws :flag/law :status])
         (get-in bundle [:machines :flag/machine :invariants :flag/law :status])
         (get-in bundle [:machines :flag/machine :liveness :flag/law :status])]))

(defn- named-premises [checked]
  (merge (select-keys checked [:vacuous-premises :unknown-premises])
         (when-let [here (seq (get-in checked [:machines :flag/machine :vacuous-premises]))]
           {:on-machine (vec here)})))

(deftest an-invariant-is-judged-over-every-state-its-machine-declares
  (testing "the transitions declare a state the machine's own domain leaves out"
    (let [spec (sliced-spec)
          bundle (bundle-of domain/compile-domain spec {})]
      (is (= {} (named-premises (domain/check spec))))
      (is (= #{:proven} (statuses bundle)))
      (is (= :verified (evidence/run-verdict bundle)))))
  (testing "a law that is false at that state is not called vacuous either"
    (is (= {} (named-premises
               (domain/check (assoc-in (sliced-spec) [:laws :flag/law :assert] [:= flag false]))))))
  (testing "a counter whose premise holds past the machine's slice"
    (let [n [:get [:var :state] :n]
          states (fn [from to] (mapv #(hash-map :n %) (range from to)))
          step (fn [id guard value]
                 {:id id :state :flag/state :input :flag/input :input-domain [:go]
                  :state-domain (states 0 4) :guard guard :updates {:n value}})
          spec (-> (sliced-spec)
                   (assoc-in [:types :flag/state] [:map {:closed true} [:n [:int {:min 0 :max 3}]]])
                   (update-in [:laws :flag/law] assoc :when [:>= n 2] :assert [:<= n 3])
                   (update-in [:machines :flag/machine] assoc
                              :initial {:n 0} :state-domain (states 0 2)
                              :transitions {:flag/up (step :flag/up [:< n 3] [:+ n 1])
                                            :flag/reset (step :flag/reset [:= n 3] 0)}))]
      (is (= {} (named-premises (domain/check spec))))
      (is (= #{:proven} (statuses (bundle-of domain/compile-domain spec {}))))))
  (testing "a premise true in none of the declared states is still named"
    (is (= {:vacuous-premises [:flag/law] :on-machine [:flag/law]}
           (named-premises
            (domain/check (assoc-in (sliced-spec) [:laws :flag/law :when] contradiction)))))))

(deftest a-state-only-the-machine-declares-counts
  (let [spec (-> (sliced-spec)
                 (assoc-in [:machines :flag/machine :state-domain] [{:flag false} {:flag true}])
                 (assoc-in [:machines :flag/machine :transitions] {}))]
    (is (= {} (named-premises (domain/check spec))))))

(deftest check-answers-no-key-of-its-own-making
  (is (= [] (filter namespace (keys (domain/check (sliced-spec)))))))

(deftest an-incomplete-enumeration-is-never-called-vacuous
  (let [state (fn [value] {:flag value :note ""})
        noted (fn [premise]
                (let [spec (-> (sliced-spec)
                               (assoc-in [:types :flag/state]
                                         [:map {:closed true} [:flag :boolean] [:note :string]])
                               (assoc-in [:laws :flag/law :when] premise)
                               (assoc-in [:machines :flag/machine :initial] (state false))
                               (update-in [:machines :flag/machine] dissoc :state-domain)
                               (update-in [:machines :flag/machine :transitions] update-vals
                                          #(assoc % :state-domain [(state false) (state true)])))]
                  (select-keys (domain/check spec) [:vacuous-premises :unknown-premises])))]
    (is (= {} (noted raised)) "a declared state satisfies it, whatever the type holds")
    (is (= {:unknown-premises {:flag/law {:reason :unbounded-string :field :note}}}
           (noted contradiction)))))

(def ^:private dispatched-with-default
  "`{:k :c}` is a value of it, through the default branch."
  [:multi {:dispatch :k}
   [:a [:map {:closed true} [:k [:= :a]]]]
   [:malli.core/default [:map {:closed true} [:k [:enum :b :c]]]]])

(deftest a-dispatch-with-a-default-branch-is-unknown
  (let [k [:get [:var :input] :k]
        spec {:domain/id :flag/v1
              :types {:flag/state dispatched-with-default}
              :operations {:flag/op {:input :flag/state :output :flag/state :law :flag/law}}
              :laws {:flag/law {:kind :relation :when [:= k :c] :assert [:= k k]}}}
        checked (domain/check spec)
        bundle (bundle-of domain/compile-domain spec
                          {:tests {:flag/law {:seeds [1] :trials 100}}})]
    (is (not (contains? checked :vacuous-premises)))
    (is (= :multi-default (get-in checked [:unknown-premises :flag/law :reason])))
    (is (= #{:tested} (statuses bundle)))
    (is (= :verified (evidence/run-verdict bundle)))))

;; --- one budget for every premise -----------------------------------------------------

(defn- never-holding
  "`laws` laws checked on the one transition of each of `machines` machines,
   each premise false under all of its 100000 valuations: 10000 states by 10
   inputs. The transition is never enabled, so no premise is too narrow for
   its guard."
  [laws machines]
  (let [law-id #(keyword "flag" (str "law" %))
        a [:get [:var :state] :a]]
    {:domain/id :flag/v1
     :types {:flag/state [:map {:closed true} [:a [:int {:min 0 :max 9999}]]]
             :flag/x [:int {:min 0 :max 9}]}
     :laws (into {} (for [i (range laws)]
                      [(law-id i) {:kind :relation :params {:state :flag/state}
                                   :checked-on {:transition :flag/stay}
                                   :when [:< [:+ a [:var :input]] (- -1 i)] :assert [:>= a 0]}]))
     :machines (into {} (for [m (range machines)]
                          [(keyword "flag" (str "machine" m))
                           {:state :flag/state :initial {:a 0} :invariants [] :liveness []
                            :terminal true
                            :transitions {:flag/stay {:id :flag/stay :state :flag/state
                                                      :input :flag/x :input-domain (vec (range 10))
                                                      :guard false :updates {}}}}]))}))

(defn- evaluations
  "How often a premise of `spec` is evaluated while `f` runs on it."
  [f spec]
  (let [premises (set (map :when (vals (:laws spec))))
        calls (atom 0)
        compiled expr/compile-predicate]
    (with-redefs [expr/compile-predicate
                  (fn [expression]
                    (let [holds? (compiled expression)]
                      (if (contains? premises expression)
                        (fn [environment] (swap! calls inc) (holds? environment))
                        holds?)))]
      (f spec))
    @calls))

(deftest an-unrelated-large-law-does-not-change-a-stamp
  (let [both (never-holding 2 1)
        alone (update both :laws dissoc :flag/law0)
        entry #(get-in (bundle-of domain/compile-domain %
                                  {:tests {:flag/law1 {:seeds [1] :trials 1}}})
                       [:laws :flag/law1 :status])]
    (is (= [:unproven :unproven] (mapv entry [alone both])))))

(deftest each-distinct-premise-spends-at-most-its-own-budget
  (let [spec (never-holding 2 2)]
    (is (= [200000 200000]
           (mapv #(evaluations % spec) [domain/check domain/compile-domain])))
    (is (= [:flag/law0 :flag/law1] (:vacuous-premises (domain/check spec))))
    (with-redefs [premise/valuation-budget 3]
      (is (= 6 (evaluations domain/check spec)))
      (is (= #{:flag/law0 :flag/law1} (set (keys (:unknown-premises (domain/check spec)))))))))

(deftest each-distinct-premise-is-probed-before-any-long-pass
  (let [spec (never-holding 2 1)
        premises (set (map :when (vals (:laws spec))))
        seen (atom [])
        compile expr/compile-predicate]
    (with-redefs [premise/valuation-budget 10
                  expr/compile-predicate
                  (fn [expression]
                    (let [predicate (compile expression)]
                      (if (premises expression)
                        (fn [env] (swap! seen conj expression) (predicate env))
                        predicate)))]
      (premise/report (domain/normalize spec)))
    (is (= premises (set (take 8 @seen))))
    (is (= #{10} (set (vals (frequencies @seen)))))))

(deftest the-initial-state-can-witness-an-unbounded-premise
  (let [n [:get [:var :state] :n]
        spec {:domain/id :flag/v1
              :types {:flag/state [:map {:closed true} [:n :int]]}
              :laws {:flag/law {:kind :invariant :params {:state :flag/state}
                                :when [:= n 7] :assert true}}
              :machines {:flag/machine {:state :flag/state :initial {:n 7}
                                        :invariants [:flag/law] :terminal true}}}]
    (is (= {} (select-keys (premise/findings (premise/report (domain/normalize spec)))
                           [:unknown-premises :vacuous-premises])))
    (is (some? (get-in (premise/report (domain/normalize
                                      (assoc-in spec [:machines :flag/machine :initial :n] 8)))
                      [:unknown :flag/law])))))

(deftest a-method-parameter-mismatch-is-not-vacuity
  (let [spec (-> (flag-spec :typed-method by-input)
                 (assoc-in [:types :flag/narrow] [:map {:closed true} [:flag [:= false]]])
                 (assoc-in [:laws :flag/law :params :input] :flag/narrow))
        checked (domain/check spec)]
    (is (false? (:valid? checked)))
    (is (some #(= {:reason :law-param-type-differs :role :input
                   :expected :flag/state :declared :flag/narrow}
                 (select-keys % [:reason :role :expected :declared]))
              (:errors checked)))
    (is (not (contains? checked :vacuous-premises)))))

(deftest a-law-vacuous-on-one-machine-is-not-tested-there
  (let [spec (-> (flag-spec :invariant raised)
                 (assoc-in [:machines :flag/machine :transitions] {}))
        spec (-> spec
                 (assoc-in [:machines :flag/other] (get-in spec [:machines :flag/machine]))
                 (assoc-in [:machines :flag/machine :state-domain] [{:flag false}])
                 (assoc-in [:laws :flag/law :targets] #{:sample}))
        bundle (evidence/bundle (domain/compile-domain spec)
                                {:module "flag" :tests {:flag/law {:seeds [1] :trials 100}}})]
    (is (= [:unproven :tested]
           (map #(get-in bundle [:machines % :invariants :flag/law :status])
                [:flag/machine :flag/other])))
    (is (= :unproven (get-in bundle [:laws :flag/law :status])) "the weakest machine decides")
    (is (= [] (evidence/audit bundle)))))

(deftest a-method-law-reads-its-first-argument-under-both-names
  (let [differ [:not= [:var :input] [:var :arg0]]
        checked #(domain/check (assoc-in (flag-spec % differ) [:laws :flag/law :assert] true))]
    (is (= [[:flag/law] [:flag/law]]
           (map (comp :vacuous-premises checked) [:method :typed-method])))))

(deftest a-false-antecedent-stays-false
  (doseq [antecedent [nil false]]
    (is (= {:antecedent antecedent}
           (-> (flag-spec :leads-to antecedent) domain/normalize domain/compile-unchecked
               (get-in [:laws :flag/law]) (select-keys [:antecedent]))))))

(deftest a-law-whose-premise-never-holds-earns-no-evidence
  (doseq [role roles
          data [{} run-data]
          :let [vacuous (bundle-of domain/compile-domain
                                   (flag-spec role (contradiction-for role)) data)]]
    (testing (pr-str role (boolean (seq data)))
      (is (= #{:unproven} (statuses vacuous)))
      (is (= {} (:certificates vacuous)))
      (is (= [] (evidence/audit vacuous)))
      (is (= :nothing-established (evidence/run-verdict vacuous)))))
  (testing "the same runs establish the law when its premise can hold"
    (doseq [[role data expected] [[:invariant {} #{:proven}] [:invariant run-data #{:proven}]
                                  [:free {} #{:proven}] [:typed-method {} #{:proven}]
                                  [:method (dissoc run-data :model-checks) #{:tested}]
                                  [:leads-to run-data #{:model-checked}]
                                  [:always-eventually run-data #{:model-checked}]]
            :let [bundle (bundle-of domain/compile-domain
                                    (flag-spec role (satisfiable-for role)) data)]]
      (testing (pr-str role (boolean (seq data)))
        (is (= expected (statuses bundle)))
        (is (= :verified (evidence/run-verdict bundle))))))
  (testing "compiled without check, a premise false by its form earns nothing either"
    (doseq [premise [nil false [:literal nil] [:literal false]]
            :let [bundle (bundle-of (comp domain/compile-unchecked domain/normalize)
                                    (flag-spec :invariant premise) run-data)]]
      (is (= #{:unproven} (statuses bundle)) (pr-str premise))
      (is (= :nothing-established (evidence/run-verdict bundle)) (pr-str premise))))
  (testing "the compile report names it"
    (is (= [:flag/law] (get-in (domain/compile-domain (flag-spec :free contradiction))
                               [:report :vacuous-premises])))))

(deftest bundle-records-premise-findings-without-changing-the-verdict-api
  (let [spec (-> (flag-spec :free contradiction)
                 (assoc-in [:types :flag/n] :int)
                 (assoc-in [:laws :flag/unknown]
                           {:kind :relation :params {:n :flag/n}
                            :when [:>= [:var :n] 0] :assert true :targets #{:sample}}))
        bundle (bundle-of domain/compile-domain spec
                          {:tests {:flag/unknown {:seeds [1] :trials 100}}})]
    (is (= {:flag/law {:reason :vacuous-premise}} (:vacuous-premises bundle)))
    (is (= (get-in (domain/check spec) [:unknown-premises :flag/unknown])
           (get-in bundle [:unknown-premises :flag/unknown])))
    (is (some? (get-in bundle [:unknown-premises :flag/unknown])))
    (is (= :verified (evidence/run-verdict bundle)))))

(deftest the-single-law-stamp-and-legacy-reader-keep-premise-uncertainty
  (let [spec {:domain/id :flag/v1
              :types {:flag/n :int}
              :operations {:flag/op {:input :flag/n :output :flag/n :law :flag/law}}
              :laws {:flag/law {:kind :relation :when [:>= [:var :input] 0]
                                :assert [:= [:var :output] [:var :input]]}}}
        declaration {:domain spec :operation :flag/op :expr [:var :input]}
        normalized (machine/declaration-spec declaration)
        bundle (bundle-of domain/compile-domain normalized
                          {:tests {:flag/law {:seeds [1] :trials 1}}})
        legacy (dissoc bundle :unknown-premises :vacuous-premises)
        mark #(get-in (machine/proof-stamp declaration %) [:laws :flag/law :unknown-premise])]
    (is (= {:reason :unbounded-integer} (mark bundle)))
    (is (evidence/valid? legacy))
    (is (= {:reason :not-judged} (mark legacy)))
    (is (= {:verdict :replay-required :vacuous-premises :not-judged :unknown-premises :not-judged}
           (evidence/run-verdict-report legacy)))))

(deftest check-warns-of-each-premise-it-could-not-judge
  (let [warnings #(filter (comp #{:unknown-premise} :reason) (:warnings (domain/check %)))]
    (is (= [{:kind :law :subject [:law :flag/law :when] :reason :unknown-premise
             :why {:reason :unbounded-string :field :note}}]
           (warnings (unbounded (flag-spec :invariant raised)))))
    (is (= [] (warnings (flag-spec :invariant raised))))
    (is (= [] (warnings (flag-spec :invariant contradiction))) "vacuous is not unknown")))

(deftest a-stored-proof-of-a-law-now-judged-vacuous-is-refused-with-its-spec
  (doseq [role [:free :invariant]
          :let [spec (flag-spec role contradiction)
                artifact (domain/compile-domain spec)
                stored (dissoc (with-redefs [premise/valuation-budget 1]
                                 (bundle-of domain/compile-domain spec {}))
                               :vacuous-premises :unknown-premises)]]
    (testing (pr-str role)
      (is (= #{:proven} (statuses stored)))
      (is (evidence/valid? stored))
      (is (= {:verdict :unsupported :vacuous-premises :not-judged :unknown-premises :not-judged}
             (evidence/run-verdict-report (:domain artifact) stored)))
      (is (= :unsupported (:reason (evidence/verify artifact agreeable stored)))))))

(deftest the-prove-report-prints-both-findings-and-their-counts
  (let [result {:module "flag" :verdict :verified
                :vacuous-premises {:flag/empty {:reason :vacuous-premise}}
                :unknown-premises {:flag/unknown {:reason :unbounded-integer}}}
        text (with-out-str
               (#'workspace/print-prove-result result)
               (#'workspace/print-prove-verdict [result]))]
    (is (str/includes? text "Empty law: :flag/empty {:reason :vacuous-premise}"))
    (is (str/includes? text "Premise not judged: :flag/unknown {:reason :unbounded-integer}"))
    (is (str/includes? text "1 laws are empty, 1 premises not judged")))
  (testing "the closing line is silent only when both lists are there and empty"
    (let [closing (fn [findings]
                    (str/trim (with-out-str
                                (#'workspace/print-prove-verdict
                                 [{:module "flag" :verdict :verified :vacuous-premises findings
                                   :unknown-premises findings}]))))]
      (is (= "OK 1 module(s) verified" (closing {})))
      (is (= "OK 1 module(s) verified; 1 module(s) without a premise record"
             (closing :not-judged))))))

(def ^:private gated (atom nil))
(defn gated-spec "The spec the gate reads, named by symbol." [] @gated)

(deftest the-certificate-gate-says-which-premises-never-hold
  (let [out (str (java.io.File/createTempFile "hive-domain-premise" ".edn"))
        printed (fn [premise]
                  (reset! gated (flag-spec :invariant premise))
                  (with-out-str (certificate/regenerate! {:spec `gated-spec :machine :flag/machine
                                                          :out out :mutants? false})))]
    (is (str/includes? (printed contradiction) "premises that never hold: [:flag/law]"))
    (is (not (str/includes? (printed raised) "premises")))))
