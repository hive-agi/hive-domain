(ns hive-domain.falsy-laws-test
  "A field declared as nil or false is declared: every reader of a law's
   `:when` and `:assert` and of a transition's `:guard` agrees on that."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.test.check.clojure-test :refer [defspec]]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]
            [hive-domain.case-export :as cases]
            [hive-domain.certificate :as certificate]
            [hive-domain.core :as domain]
            [hive-domain.examples.refine :as refine]
            [hive-domain.expr :as expr]
            [hive-domain.mutate :as mutate]
            [hive-domain.mutate.negate :as negate]
            [hive-domain.mutate.redundancy :as redundancy]
            [hive-domain.proto.behaviour :as behaviour]
            [hive-domain.transition :as transition]
            [hive-domain.lower.inductive :as inductive]
            [clojure.java.io :as io]
            [hive-domain.check-machine :as check-machine]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private flag [:get [:var :state] :flag])
(def ^:private off {:flag false})
(def ^:private on {:flag true})

(defn- with-field
  "`m` declaring `k` as `value`, or not at all for `::absent`."
  [m k value]
  (if (= ::absent value) (dissoc m k) (assoc m k value)))

(defn- flag-spec
  "A flag that `:flag/set` raises and `:flag/clear` lowers. `role` is
   `:relation` (the law is a step law of set) or `:invariant`."
  [role {:keys [premise assertion guard] :or {guard [:= flag false]}}]
  (let [step {:state :flag/state :input :flag/input :input-domain [:go]}]
    {:domain/id :flag/v1
     :types {:flag/state [:map {:closed true} [:flag :boolean]]
             :flag/input [:enum :go]}
     :laws {:flag/law (-> {:kind role :params {:state :flag/state}}
                          (cond-> (= :relation role)
                            (assoc :checked-on {:transition :flag/set}))
                          (with-field :when premise)
                          (with-field :assert assertion))}
     :machines {:flag/machine
                {:state :flag/state :initial off :state-domain [off on]
                 :invariants (if (= :invariant role) [:flag/law] [])
                 :transitions
                 {:flag/set (with-field (assoc step :id :flag/set :updates {:flag true})
                              :guard guard)
                  :flag/clear (assoc step :id :flag/clear :updates {:flag false}
                                     :guard [:= flag true])}}}}))

(defn- lowered [spec] (domain/compile-unchecked (domain/normalize spec)))
(defn- machine-of [artifact] (get-in artifact [:machines :flag/machine]))
(defn- set-of [artifact] (get-in artifact [:machines :flag/machine :transitions :flag/set]))
(defn- reasons [spec] (set (map #(:reason % (:kind %)) (:errors (domain/check spec)))))

(defn- machine-reasons
  "What check-machine alone refuses `spec` for, before any check of the form of
   a premise."
  [spec]
  (set (map :reason (check-machine/violations (domain/normalize spec)))))

(defn- witness
  "The witness refuting the machine of `spec`, or nil when it certifies."
  [spec]
  (try (certificate/generate (certificate/machine-view spec :flag/machine) {:mutants? false})
       nil
       (catch clojure.lang.ExceptionInfo e (:witness (ex-data e)))))

;; --- one regression per site ---------------------------------------------------

(def ^:private never-holding [nil [:literal nil] false [:literal false]])

(deftest a-step-law-under-a-premise-that-never-holds-is-refused
  (let [spec #(flag-spec :relation {:premise % :assertion [:= flag true]})
        predicate #(domain/relation-predicate (spec %) :flag/law)
        broken #(mapv :state (:relation-violations
                              (mutate/check-mutant nil (machine-of (lowered (spec %))))))
        ;; dropping set's guard adds the move from `on`; only a law false
        ;; there can kill that mutant
        survivors (fn [premise]
                    (let [machine (machine-of
                                   (lowered (flag-spec :relation {:premise premise
                                                                  :assertion [:= flag false]})))]
                      (set (map :transition (mutate/unjustified machine)))))]
    (testing "no premise: the law is enforced at every step and kills the mutant"
      (is (= #{:step-violates-law} (reasons (spec ::absent))))
      (is (= [] (get-in (check-machine/report (domain/normalize (spec ::absent)))
                        [:flag/machine :vacuous-premises])))
      (is (false? ((get-in (lowered (spec ::absent)) [:laws :flag/law :runtime :predicate])
                   {:state off :input :go})))
      (is (= [off] (broken ::absent)))
      (is (= #{:flag/clear} (survivors ::absent))))
    (testing "a premise that never holds enforces nothing, so check refuses it"
      (doseq [premise (conj never-holding [:and nil true])]
        (testing (pr-str premise)
          (is (= #{:law-premise-narrower-than-guard} (machine-reasons (spec premise))))
          (is (= (if (= [:and nil true] premise)
                   #{:law-premise-narrower-than-guard}
                   #{:premise-never-holds})
                 (reasons (spec premise))))
          (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Invalid DomainSpec"
                                (predicate premise)))
          (is (= [] (broken premise)))
          (is (= #{:flag/set :flag/clear} (survivors premise))))))))

(deftest an-invariant-that-asserts-nil-is-refused
  (doseq [assertion never-holding]
    (is (= #{:initial-violates-invariant}
           (reasons (flag-spec :invariant {:premise ::absent :assertion assertion})))
        (pr-str assertion))))

(deftest a-certificate-reads-a-nil-premise-as-core-does
  (doseq [role [:relation :invariant]
          premise never-holding
          :let [spec (flag-spec role {:premise premise :assertion false})
                view (certificate/machine-view spec :flag/machine)]]
    (is (= [:implies premise false]
           (get-in (lowered spec) [:laws :flag/law :expression])
           (if (= :relation role)
             (get-in view [:relations :flag/law :expression])
             (get-in view [:invariants :flag/law])))
        (pr-str role premise))
    (is (nil? (witness spec)))))

(deftest a-certificate-does-not-invent-a-guard
  (let [guard-entry #(-> (flag-spec :relation {:premise ::absent :assertion true :guard %})
                         (certificate/machine-view :flag/machine)
                         (get-in [:transitions :flag/set])
                         (find :guard))]
    (is (nil? (guard-entry ::absent)))
    (is (= [:guard nil] (guard-entry nil)))))

(def ^:private gated (atom nil))

(defn gated-spec
  "The spec the certificate gate is run on, named to it by symbol."
  []
  @gated)

(deftest the-certificate-gate-refuses-what-check-refuses
  (let [dir (.toFile (java.nio.file.Files/createTempDirectory
                      "hive-domain-gate" (make-array java.nio.file.attribute.FileAttribute 0)))
        opts {:spec `gated-spec :machine :flag/machine}
        quietly (fn [f args]
                  (try (binding [*out* (java.io.StringWriter.)] (f args) :passed)
                       (catch clojure.lang.ExceptionInfo e (ex-data e))))
        gate (fn [spec file]
               (reset! gated spec)
               (let [stored (certificate/generate (certificate/machine-view spec :flag/machine))
                     counts (frequencies (map :verdict (:mutants stored)))
                     fresh (io/file dir (str "new-" (.getName ^java.io.File file)))]
                 (certificate/write! file stored)
                 {:regenerate (quietly certificate/regenerate! (assoc opts :out (str fresh)))
                  :written? (.exists fresh)
                  :check (quietly certificate/check!
                                  (assoc opts :file (str file)
                                         :expect {:killed (:killed counts 0)
                                                  :survived (:survived counts 0)}))
                  :compare (quietly certificate/compare! (assoc opts :file (str file)))}))]
    (testing "a premise that never holds, in every spelling"
      (doseq [[index premise] (map-indexed vector never-holding)
              :let [answers (gate (flag-spec :relation {:premise premise :assertion [:= flag true]})
                                  (io/file dir (str index ".edn")))]]
        (testing (pr-str premise)
          (is (false? (:written? answers)))
          (doseq [entry-point [:regenerate :check :compare]
                  :let [{:keys [error errors]} (get answers entry-point)]]
            (is (= :hive-domain/invalid error) (str entry-point))
            (is (= (:errors (domain/check (gated-spec))) errors) (str entry-point))))))
    (testing "a spec check accepts passes all three"
      (is (= {:regenerate :passed :written? true :check :passed :compare :passed}
             (gate (flag-spec :relation {:premise [:= flag false] :assertion [:= flag false]})
                   (io/file dir "sound.edn")))))))

(deftest a-false-guard-names-its-refusal
  (doseq [guard never-holding]
    (is (= :refuse/set (cases/refusal-of {:guard guard} [:refuse/set] off :go)) (pr-str guard)))
  (is (nil? (cases/refusal-of {:guard true} [:refuse/set] off :go)))
  (is (nil? (cases/refusal-of {:guard false} nil off :go))))

(deftest a-refusal-table-lines-up-with-the-declared-conjuncts
  (let [exported (fn [guard]
                   (try (-> (lowered (flag-spec :relation {:premise ::absent :assertion true
                                                           :guard guard}))
                            (assoc-in [:machines :flag/machine :initial] off)
                            (cases/export-cases :flag/machine
                                                {:refusals {:flag/set [:refuse/set]}})
                            (get :cases)
                            (->> (filter #(= :flag/set (:transition %))) (map :refusal)))
                        (catch clojure.lang.ExceptionInfo e
                          (select-keys (ex-data e) [:error :conjuncts]))))]
    (doseq [guard never-holding]
      (is (= [:refuse/set] (exported guard)) (pr-str guard)))
    (is (= {:error :hive-domain.case-export/refusal-arity-mismatch :conjuncts 0}
           (exported ::absent)))))

(deftest state-validity-reads-a-declared-law-under-its-premise
  (let [spec (flag-spec :invariant {:premise [:= flag true] :assertion false})]
    (is (= [{:state off :valid? true} {:state on :valid? false}]
           (cases/state-validity spec :flag/machine)
           (cases/state-validity (lowered spec) :flag/machine)))))

(deftest negating-a-disabled-guard-enables-the-transition
  (doseq [guard never-holding
          :let [artifact (lowered (flag-spec :relation {:premise ::absent :assertion true
                                                        :guard guard}))
                mutant (first (filter #(= :flag/set (:transition %))
                                      (negate/negate-mutants (machine-of artifact))))]]
    (is (= guard (:negated mutant)))
    (is (= [:not guard] (get-in mutant [:machine :transitions :flag/set :guard])))
    (is (true? (transition/enabled? (get-in mutant [:machine :transitions :flag/set]) off :go))))
  (testing "a nil guard is not the constant true guard"
    (let [machine {:initial off
                   :transitions {:flag/set {:state-domain [off on] :input-domain [:go]
                                            :guard nil :updates {:flag true}}}}
          drop {:transition :flag/set :dropped true :machine machine}]
      (is (= [] (:equivalent (negate/classify machine [drop])))))))

(deftest an-inductive-step-takes-a-nil-guard-as-a-hypothesis
  (let [invariant [:= flag true]
        step (fn [guard]
               (let [transition (with-field {:input-domain [:go] :updates {:flag true}} :guard guard)
                     obligations (inductive/obligations
                                  {:flag/state {:schema [:map {:closed true} [:flag :boolean]]}}
                                  :flag/machine
                                  {:state :flag/state :initial on :invariants [:flag/law]
                                   :transitions {:flag/set transition}}
                                  {:flag/law {:kind :invariant :expression invariant}})]
                 (first (filter #(= :inductive-step (:kind %)) (vals obligations)))))]
    (testing "bare or wrapped, nil lies outside the kernel fragment"
      (doseq [guard [nil [:literal nil]]]
        (is (= [:unsupported {:reason :non-propositional-literal :value nil}]
               ((juxt :status :refusal) (step guard)))
            (pr-str guard))))
    (is (= :ready-to-lower (:status (step false))))
    (testing "a guard nobody declared adds no hypothesis"
      (is (= (:expression (step true)) (:expression (step ::absent)))))))

(defn- enumerated
  "The states `:invariant-states` names under the one invariant `law`."
  [law]
  (-> (domain/normalize (flag-spec :invariant {:premise ::absent :assertion true}))
      (assoc-in [:laws :flag/law] (merge {:kind :invariant :params {:state :flag/state}} law))
      (assoc-in [:machines :flag/machine :state-domain] :invariant-states)
      behaviour/resolve-domains
      (get-in [:machines :flag/machine :state-domain])
      set))

(deftest invariant-states-reads-the-premise-and-no-fault-as-kept
  (testing "a state outside the premise keeps the invariant"
    (is (= #{off} (enumerated {:when [:= flag true] :assert false})))
    (is (= #{off on} (enumerated {:when nil :assert false}))))
  (testing "an invariant reading what no state binds keeps no state"
    (is (expr/fault? (expr/evaluate [:= [:var :output] 1] {:state off})))
    (is (= #{} (enumerated {:assert [:= [:var :output] 1]})))))

(deftest a-falsy-contract-result-is-a-result
  (doseq [result [false nil]
          :let [contracts {:op/reset {:params [] :pre true :frame #{} :effect {}
                                      :post [:= [:var :refine/ret] [:literal result]]
                                      :result result}}
                call [:call :op/reset {} :into :x]
                triple {:pre true :post [:= [:var :x] [:literal result]] :frame #{:x} :stmt call}]]
    (testing (pr-str result)
      (is (= {:x result} (refine/run call {:x true} {:contracts contracts})))
      (is (not-any? :refusal (refine/side-conditions triple {:contracts contracts})))
      (is (= [:implies true [:= result [:literal result]]]
             (:expression (refine/effect-condition :op/reset (:op/reset contracts)))))
      (testing "as the result of a triple"
        (let [returned {:pre true :post [:= [:var :refine/ret] 1] :frame #{} :stmt [:skip]
                        :result result}]
          (is (= [:= result 1] (refine/post-of returned)))
          (is (= #{} (refine/reserved-names returned)))))))
  (testing "a contract without a result still has none"
    (let [contracts {:op/reset {:params [] :pre true :post true :frame #{} :effect {}}}
          call [:call :op/reset {} :into :x]]
      (is (= {:refine/fault :no-result} (refine/run call {:x true} {:contracts contracts}))))))

;; --- the readers agree, over generated laws --------------------------------------

(defn- holds-at? [expression state]
  (expr/holds? expression {:state state :input :go}))

(defn- claimed?
  "The reference reading, by key alone: outside a declared premise nothing is
   claimed; elsewhere the assertion is."
  [{:keys [premise assertion]} state]
  (or (and (not= ::absent premise) (not (holds-at? premise state)))
      (holds-at? assertion state)))

(def ^:private field-gen
  (gen/elements [::absent nil [:literal nil] false [:literal false] true
                 [:= flag true] [:= flag false] [:and nil true] [:and]
                 ;; undecided, false over nothing, true over nothing, and one
                 ;; whose falsy elements decide it differently in each state
                 [:every [:x [:literal [true nil]]] [:var :x]]
                 [:some [:x [:literal []]] true]
                 [:every [:k 0 0] nil]
                 [:some [:x [:literal [nil false]]] [:= flag [:var :x]]]]))

(def ^:private law-gen
  (gen/hash-map :premise field-gen :assertion field-gen :guard field-gen))

(defn- guard-disagreements
  "The readers of set's `guard` that do not read it by key."
  [{:keys [guard]} spec artifact enabled]
  (let [machine (machine-of artifact)
        step (set-of artifact)
        declared? (not= ::absent guard)
        terms (if declared? (mutate/conjuncts guard) [])
        names (mapv #(keyword "refuse" (str "c" %)) (range (count terms)))
        of-set (fn [mutants] (filter #(= :flag/set (:transition %)) mutants))
        negated (of-set (negate/negate-mutants machine))
        negation-enables (fn [mutant]
                           (filterv #(transition/enabled?
                                      (get-in mutant [:machine :transitions :flag/set]) % :go)
                                    [off on]))
        view (certificate/machine-view spec :flag/machine)]
    (cond-> []
      (not= enabled (filterv #(transition/enabled? step % :go) [off on]))
      (conj :evaluator)
      ;; an absent guard has no conjunct a refusal could name
      (not= (if declared? enabled [off on])
            (filterv #(nil? (cases/refusal-of step names % :go)) [off on]))
      (conj :case-export)
      (not= terms (mapv :dropped (of-set (mutate/guard-mutants machine))))
      (conj :guard-mutants)
      (not= terms (mapv :removed (sort-by :conjunct
                                          (of-set (vals (redundancy/obligations
                                                         artifact :flag/machine))))))
      (conj :redundancy)
      (not= (if declared? [guard] []) (mapv :negated negated))
      (conj :negate-mutants)
      (not (every? #(= (remove (set enabled) [off on]) (negation-enables %)) negated))
      (conj :negated-guard)
      (not= declared? (contains? (get-in view [:transitions :flag/set]) :guard))
      (conj :certificate-guard))))

(defn- step-law-disagreements
  "The readers of a step law that do not read `:when` and `:assert` by key."
  [{:keys [premise] :as law} spec artifact enabled]
  (let [expression (get-in artifact [:laws :flag/law :expression])
        predicate (get-in artifact [:laws :flag/law :runtime :predicate])
        reached (if (some #{off} enabled) enabled [])
        broken (remove #(claimed? law %) reached)
        narrow? (and (not= ::absent premise) (not-every? #(holds-at? premise %) enabled))]
    (cond-> []
      (not= (map #(claimed? law %) [off on]) (map #(predicate {:state %}) [off on]))
      (conj :compiled-law)
      (not= narrow? (contains? (machine-reasons spec) :law-premise-narrower-than-guard))
      (conj :check)
      (not= (contains? (set never-holding) premise)
            (contains? (reasons spec) :premise-never-holds))
      (conj :check-premise-form)
      (not= (set broken)
            (set (map :state (:relation-violations
                              (mutate/check-mutant nil (machine-of artifact))))))
      (conj :mutants)
      (not= expression (get-in (certificate/machine-view spec :flag/machine)
                               [:relations :flag/law :expression]))
      (conj :certificate-law)
      (not= (boolean (seq broken)) (= :relation (:kind (witness spec))))
      (conj :certificate))))

(defn- invariant-disagreements
  "The readers of an invariant that do not read `:when` and `:assert` by key."
  [law]
  (let [spec (flag-spec :invariant (dissoc law :guard))
        artifact (lowered spec)
        kept (filter #(claimed? law %) [off on])
        valid (fn [compiled]
                (map :state (filter :valid? (cases/state-validity compiled :flag/machine))))
        certified (get-in (certificate/machine-view spec :flag/machine) [:invariants :flag/law])
        predicate (get-in artifact [:laws :flag/law :runtime :predicate])]
    (cond-> []
      (not= kept (filter #(predicate {:state %}) [off on])) (conj :compiled-invariant)
      (not= kept (valid artifact)) (conj :state-validity)
      (not= kept (valid spec)) (conj :declared-state-validity)
      (not= kept (filter #(holds-at? certified %) [off on])) (conj :certificate-invariant)
      (not= (set kept) (enumerated (get-in spec [:laws :flag/law]))) (conj :invariant-states)
      (not= (claimed? law off)
            (not (contains? (machine-reasons spec) :initial-violates-invariant)))
      (conj :check-invariant))))

(defn- disagreements
  [{:keys [assertion guard] :as law}]
  (let [spec (flag-spec :relation law)
        refused? (contains? (reasons spec) :domain-spec)
        incomplete? (boolean (some #{::absent} [assertion guard]))
        enabled (if (= ::absent guard) [] (filterv #(holds-at? guard %) [off on]))]
    (cond-> []
      ;; a law must assert and a transition must have a guard; nil is both
      (not= incomplete? refused?) (conj :check-shape)
      (not= ::absent assertion)
      (into (let [artifact (lowered spec)]
              (concat (guard-disagreements law spec artifact enabled)
                      (when-not incomplete?
                        (step-law-disagreements law spec artifact enabled))
                      (invariant-disagreements law)))))))

(defspec every-reader-agrees-on-which-fields-a-law-declares 300
  (prop/for-all [law law-gen]
    (= [] (disagreements law))))

(deftest every-combination-of-falsy-and-absent-fields-is-read-alike
  ;; the generated property may miss a corner; these are all the corners
  (doseq [premise [::absent nil false] assertion [::absent nil false] guard [::absent nil false]
          :let [law {:premise premise :assertion assertion :guard guard}]]
    (is (= [] (disagreements law)) (pr-str law))))
