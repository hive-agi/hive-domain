(ns hive-domain.check-machine-test
  "A machine declaration that contradicts its own types is refused by name."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.check-machine :as check-machine]
            [hive-domain.core :as domain]
            [hive-domain.expr :as expr]
            [hive-domain.examples.bazaar :as bazaar]
            [hive-domain.examples.caixa :as caixa]
            [hive-domain.examples.outbound :as outbound]
            [hive-domain.examples.parcela :as parcela]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private status [:get [:var :state] :status])
(def ^:private n [:get [:var :state] :n])

(def counter
  "A small correct machine: an open counter counts to 2, then closes."
  {:domain/id :counter/v1
   :types {:counter/status [:enum :open :closed]
           :counter/state [:map {:closed true}
                           [:status :counter/status]
                           [:n [:int {:min 0 :max 2}]]]
           :counter/step [:map {:closed true} [:by [:int {:min 1 :max 1}]]]}
   :laws {:counter/bounded {:kind :invariant :params {:state :counter/state}
                            :assert [:<= n 2]}
          :counter/eventually-closed {:kind :leads-to :params {:state :counter/state}
                                      :when [:= status :open]
                                      :assert [:= status :closed]}}
   :machines {:counter/machine
              {:state :counter/state
               :initial {:status :open :n 0}
               :invariants [:counter/bounded]
               :liveness [:counter/eventually-closed]
               ;; closed is the declared end: close may fire before n reaches 2
               :terminal [:= status :closed]
               :transitions
               {:counter/bump {:id :counter/bump :state :counter/state
                               :input :counter/step :input-domain [{:by 1}]
                               :guard [:and [:= status :open] [:< n 2]]
                               :updates {:n [:+ n [:get [:var :input] :by]]}}
                :counter/close {:id :counter/close :state :counter/state
                                :input :counter/step :input-domain [{:by 1}]
                                :guard [:= status :open]
                                :updates {:status :closed}}}}}})

(def ^:private machine [:machines :counter/machine])
(def ^:private bump (conj machine :transitions :counter/bump))

(defn- refusals
  "`[subject reason]` of every check-machine error `spec` compiles to."
  [spec]
  (let [{:keys [valid? errors]} (domain/check spec)]
    (when-not valid?
      (mapv (juxt :subject :reason) errors))))

(deftest the-counter-is-a-correct-machine
  (is (nil? (refusals counter)))
  (is (map? (domain/compile-domain counter))))

(deftest terminal-is-a-typed-state-predicate
  ;; `:terminal` is typed like a guard over the state alone. It is refused
  ;; by name, once, also when the state type is unbounded and when the
  ;; machine has no transitions: nothing is evaluated to find out.
  (let [unbounded (assoc-in counter [:types :counter/state]
                            [:map {:closed true} [:status :counter/status] [:n :int]])
        specs {:bounded counter
               :unbounded unbounded
               :unbounded-without-transitions (assoc-in unbounded (conj machine :transitions) {})}]
    (testing "a boolean over state fields is accepted"
      ;; typed by check-machine alone: `false` is typed fine and now leaves the
      ;; closed states as undeclared dead ends, which the deadlock rule names
      (doseq [[label spec] specs
              terminal [true false [:= status :closed] [:and [:= status :closed] [:>= n 0]]]
              ;; `true` on the bounded counter, which moves, is typed fine and
              ;; refused by :terminal-coverage instead (see
              ;; a-terminal-that-covers-every-reachable-state-of-a-moving-machine-is-refused)
              :when (not (and (= :bounded label) (true? terminal)))]
        (is (= [] (check-machine/violations (domain/normalize
                                             (assoc-in spec (conj machine :terminal) terminal))
                                            check-machine/checks))
            (pr-str label terminal))))
    (testing "anything else is refused by name, once"
      (doseq [[label spec] specs
              [terminal reason] [[nil :terminal-not-boolean]
                                 ["yes" :terminal-not-boolean]
                                 [:done :terminal-not-boolean]
                                 [1 :terminal-not-boolean]
                                 [[:+ n 1] :terminal-not-boolean]
                                 ;; true at run time: [:and true 1] is 1 in Clojure
                                 [[:and [:> n 0] n] :type-mismatch]
                                 [[:= n :open] :type-mismatch]
                                 [[:= [:get [:var :state] :zz] 1] :unknown-field]
                                 [[:= [:get [:var :input] :by] 1] :unknown-variable]]]
        (is (= [[[:counter/machine :terminal] reason]]
               (refusals (assoc-in spec (conj machine :terminal) terminal)))
            (pr-str label terminal))))))

(deftest an-initial-state-that-is-terminal-and-stuck-is-accepted
  ;; A declared end with no move is an accepted end on both
  ;; paths. No check-machine refusal (:transition-dead or other) may
  ;; contradict it: a transition never enabled is not dead.
  (let [spec (-> counter
                 (assoc-in (conj machine :initial) {:status :closed :n 0})
                 ;; the whole domain is the initial state: no transition is
                 ;; enabled anywhere the bounded checks look
                 (assoc-in (conj machine :state-domain) [{:status :closed :n 0}])
                 (assoc-in (conj machine :terminal) [:= status :closed]))
        {:keys [errors machines undeclared-dead-ends]} (domain/check spec)]
    (is (= [] errors))
    (is (= [] (check-machine/violations (domain/normalize spec))))
    (is (= :ran (get-in machines [:counter/machine :bounded-checks :status])))
    (is (= [] (get-in undeclared-dead-ends [:counter/machine :states])))))

(deftest the-report-names-the-bounded-checks-that-ran
  (let [bounded (mapv :id (filter :units check-machine/checks))
        static (filterv (complement :units) check-machine/checks)
        status #(get-in (domain/check %1 {:machine-checks %2})
                        [:machines :counter/machine :bounded-checks])]
    (testing "the default table: every bounded row ran, by name"
      (is (= {:status :ran :ran bounded} (status counter check-machine/checks))))
    (testing "a table without bounded rows does not claim that one ran"
      (is (= {:status :none-ran :ran []} (status counter [])))
      (is (= {:status :none-ran :ran []} (status counter static))))))

(defn- table-refusal
  "The ex-data of the refusal of check `table`, through `domain/check` and
   through `check-machine/violations`, or nil when either accepted it."
  [table]
  (let [refused (fn [f] (try (f) nil (catch clojure.lang.ExceptionInfo e (ex-data e))))
        via-check (refused #(domain/check counter {:machine-checks table}))
        via-violations (refused #(check-machine/violations (:domain (domain/check counter)) table))]
    (when (= via-check via-violations)
      (select-keys via-check [:error :check :key]))))

(deftest an-unbound-path-in-a-checked-position-is-false
  ;; A fault is not a value: where a check asks whether something holds, an
  ;; unbound path is false, as base read its nil. `:missing` names nothing.
  (let [fault [:> [:var :missing] 0]]
    (is (expr/fault? (expr/evaluate fault {:state {:status :open :n 0}}))
        "the expression is a fault, not false: the rule belongs to the boundary")
    (testing "the guard-position rule is false"
      (is (false? (#'check-machine/holds? fault {:state {:status :open :n 0}})))
      (is (true? (#'check-machine/holds? [:and true [:>= n 0]] {:state {:n 0}}))))
    (testing "so no state keeps an invariant that reads one"
      (let [spec (assoc-in counter [:laws :counter/bounded :assert] fault)
            domain (domain/normalize spec)
            ctx (check-machine/context domain :counter/machine
                                       (get-in domain machine))]
        (is (= [] (#'check-machine/invariant-states ctx (:states ctx))))
        (testing "and the initial state is refused for failing it, not passed"
          (is (= [[[:counter/machine :initial :counter/bounded]
                   :initial-violates-invariant]]
                 (mapv (juxt :subject :reason)
                       (check-machine/violations
                        domain (filterv #(= :initial (:id %)) check-machine/checks))))))
        (testing "though the default checks name the variable before any state is read"
          (is (= [[[:counter/machine :law :counter/bounded :assert] :unknown-variable]]
                 (refusals spec))))
        (testing "while an update carrying the fault keeps the fault as the value"
          (is (= {:status :open :n {:hive-domain/fault :unbound-variable
                                    :variable :missing}}
                 (#'check-machine/next-state {:updates {:n fault}}
                                             {:status :open :n 0} {:by 1}))))))))

(deftest a-check-table-row-with-a-bad-stage-is-refused-by-name
  (let [restage (fn [id f] (mapv #(if (= id (:id %)) (f %) %) check-machine/checks))]
    (testing "an unknown stage is a programming error naming the row and the key"
      (is (= {:error :hive-domain/invalid-check-table :check :dead-transitions :key :stage}
             (table-refusal (restage :dead-transitions #(assoc % :stage :step))))))
    (testing "a missing stage is refused by name too"
      (is (= {:error :hive-domain/invalid-check-table :check :dead-transitions :key :stage}
             (table-refusal (restage :dead-transitions #(dissoc % :stage))))))
    (testing "a table of one row of an unknown stage never reports that it ran"
      (is (= {:error :hive-domain/invalid-check-table :check :x :key :stage}
             (table-refusal [{:id :x :stage :step :violations (constantly [])}]))))
    (testing "a key the row shape does not know is refused by name"
      (is (= {:error :hive-domain/invalid-check-table :check :guards :key :units}
             (table-refusal (restage :guards #(assoc % :units (constantly [])))))))))

(deftest the-report-never-lists-a-bounded-row-that-did-not-run
  (let [skipped-row {:id :x :stage :steps
                     :units (fn [_] [{:subject [:counter/machine :transition :counter/bump] :states nil}])
                     :check (fn [_ _] nil)}
        status #(get-in (domain/check counter {:machine-checks %})
                        [:machines :counter/machine :bounded-checks])]
    (testing "a bounded row whose every unit was skipped is not listed as run"
      (is (= {:status :none-ran :ran []
              :skipped [{:check :x :subject [:counter/machine :transition :counter/bump]}]}
             (status [skipped-row]))))
    (testing "beside rows that ran, it is named as skipped, not as run"
      (is (= {:status :ran :ran [:dead-transitions]
              :skipped [{:check :x :subject [:counter/machine :transition :counter/bump]}]}
             (status [(first (filter #(= :dead-transitions (:id %)) check-machine/checks))
                      skipped-row]))))))

(deftest an-option-of-check-outside-its-shape-is-refused-by-name
  (let [refusal (fn [options]
                  (try (domain/check counter options) nil
                       (catch clojure.lang.ExceptionInfo e (select-keys (ex-data e) [:error :key]))))]
    (testing ":exploration-limit is a positive integer: anything else is refused by name"
      (doseq [v [nil "5" 0 -1 1.5]]
        (is (= {:error :hive-domain/invalid-check-options :key :exploration-limit}
               (refusal {:exploration-limit v}))
            (pr-str v))))
    (testing "an option check does not know is refused by name: the option map is closed"
      (is (= {:error :hive-domain/invalid-check-options :key :exploration-limt}
             (refusal {:exploration-limt 5}))))
    (testing "an option map that is not a map is refused"
      (is (= {:error :hive-domain/invalid-check-options :key nil}
             (refusal [:exploration-limit 5]))))
    (testing "the valid shapes are accepted, nil options meaning the defaults"
      (is (nil? (refusal nil)))
      (is (nil? (refusal {})))
      (is (nil? (refusal {:exploration-limit 1 :machine-checks check-machine/checks}))))
    (testing ":machine-checks is validated by the same entry check as a table"
      (is (= {:error :hive-domain/invalid-check-table}
             (select-keys (refusal {:machine-checks [{:id :x}]}) [:error]))))))

(deftest a-removed-key-is-refused-once-under-its-own-name
  (let [path [:machines :counter/machine :terminates?]
        summary (fn [errors]
                  (mapv (fn [{:keys [kind] :as e}]
                          [kind (if (= :domain-spec kind)
                                  (mapv :in (get-in e [:explanation :errors]))
                                  (:path e))])
                        errors))]
    (testing "a removed key alone is one error, not a schema error beside it"
      (doseq [v [true false]]
        (is (= [[:terminates-removed path]]
               (summary (:errors (domain/check (assoc-in counter path v)))))))
      (doseq [[k {:keys [kind]}] @#'domain/removed-machine-keys
              :let [p [:machines :counter/machine k]]]
        (is (= [[kind p]] (summary (:errors (domain/check (assoc-in counter p true)))))
            (str "every removed key owns its path: " k))))
    (testing "an unrelated schema error in the same spec still appears, under its own path"
      (is (= [[:terminates-removed path]
              [:domain-spec [[:machines :counter/machine :frobnicate]]]]
             (summary (:errors (domain/check
                                (-> counter
                                    (assoc-in path true)
                                    (assoc-in [:machines :counter/machine :frobnicate] 1))))))))
    (testing "compile-domain names the one refusal, with nothing more"
      (is (= "Invalid DomainSpec: :terminates-removed"
             (try (domain/compile-domain (assoc-in counter path true)) nil
                  (catch clojure.lang.ExceptionInfo e (ex-message e))))))))

(deftest checked-inputs-can-be-false-or-nil
  (let [spec (-> counter
                 (assoc-in [:types :counter/flag] [:enum false nil true])
                 (update-in (conj machine :transitions :counter/close)
                            assoc :input :counter/flag :input-domain [false nil])
                 (assoc-in [:laws :counter/close-stays]
                           {:kind :relation :params {:state :counter/state}
                            :assert [:>= n 0] :targets #{:sample}
                            :checked-on {:transition :counter/close}}))
        check #(refusals (assoc-in spec [:laws :counter/close-stays :checked-on :input] %))]
    (is (nil? (check false)))
    (is (nil? (check nil)))
    (is (= [[[:counter/machine :law :counter/close-stays :checked-on] :unknown-input]]
           (check true)))))

(deftest an-unknown-input-is-refused-without-any-finite-domain
  ;; :checked-inputs must run in a stage that always runs: the machine has no
  ;; finite state domain and :counter/close has none of its own, so every
  ;; bounded unit is skipped, and the unknown input is still refused.
  (let [spec (-> counter
                 (assoc-in [:types :counter/state]
                           [:map {:closed true} [:status :counter/status] [:n :int] [:note :string]])
                 (assoc-in (conj machine :initial) {:status :open :n 0 :note ""})
                 (update-in machine dissoc :invariants)
                 (update :laws dissoc :counter/bounded)
                 (assoc-in [:laws :counter/close-stays]
                           {:kind :relation :params {:state :counter/state}
                            :assert [:>= n 0] :targets #{:sample}
                            :checked-on {:transition :counter/close :input {:by 7}}}))]
    (testing "the machine has no finite domain at all, so every :steps row is skipped"
      (is (not (contains? (get-in spec machine) :state-domain)))
      (is (not-any? :state-domain (vals (get-in spec (conj machine :transitions)))))
      (let [bounded (get-in (domain/check (update-in spec [:laws :counter/close-stays :checked-on]
                                                     dissoc :input))
                            [:machines :counter/machine :bounded-checks])]
        (is (= :skipped (:status bounded)))
        (is (not (contains? bounded :ran)))))
    (testing "the unknown input is refused all the same: its row runs in a stage that always runs"
      (is (some #{[[:counter/machine :law :counter/close-stays :checked-on] :unknown-input]}
                (refusals spec)))
      (is (= [[[:counter/machine :law :counter/close-stays :checked-on] :unknown-input]]
             (refusals spec))))))

(deftest a-row-that-throws-is-named-with-its-check-and-machine
  (doseq [row [{:id :boom :stage :static
                :violations (fn [_] (throw (ex-info "row blew" {:x 1})))}
               {:id :boom :stage :steps
                :units (fn [ctx] [{:subject [(:machine-id ctx) :initial] :states [{}]}])
                :check (fn [_ _] (throw (ex-info "row blew" {:x 1})))}]]
    (let [e (try (domain/check counter {:machine-checks (conj check-machine/checks row)})
                 nil
                 (catch clojure.lang.ExceptionInfo e e))]
      (is (= {:error :hive-domain/check-threw :check :boom :machine :counter/machine}
             (select-keys (ex-data e) [:error :check :machine]))
          (pr-str (:stage row)))
      (is (= {:x 1} (some-> e ex-cause ex-data)) "the cause is kept"))))

(deftest named-refusals-replace-a-generic-one
  (testing "M2: a law reading an unknown field is refused before any state is enumerated"
    (is (= [[[:counter/machine :law :counter/bounded :assert] :unknown-field]]
           (refusals (assoc-in counter [:laws :counter/bounded :assert]
                               [:<= [:get [:var :state] :nope] 2])))))
  (testing "M2: the refusal message names what is wrong, not only Invalid DomainSpec"
    (doseq [[spec named] [[(assoc-in counter (conj machine :invariants) [:counter/nope])
                           ":counter/nope"]
                          [(assoc-in counter (conj bump :guard) [:= status 42])
                           ":type-mismatch"]]]
      (is (re-find (re-pattern named)
                   (try (domain/compile-domain spec) ""
                        (catch clojure.lang.ExceptionInfo e (ex-message e))))
          named)))
  (testing "M2: an unknown invariant or liveness id is named"
    (doseq [bucket [:invariants :liveness]]
      (is (= [{:kind :missing-reference :path [:machines :counter/machine bucket]
               :reference :counter/nope :expected :law}]
             (:errors (domain/check (assoc-in counter (conj machine bucket)
                                              [:counter/nope])))))))
  (testing "M2: a missing initial state is refused at check time"
    (is (= [[[:counter/machine :initial] :initial-outside-type]]
           (refusals (assoc-in counter (conj machine :initial) nil)))))
  (testing "a transition enabled somewhere whose step never stays in the type is
            dead, and its enabled step from the initial state leaves the domain"
    (is (= [[[:counter/machine :transition :counter/bump] :transition-dead]
            [[:counter/machine :transition :counter/bump]
             :enabled-transition-leaves-finite-state-domain]]
           (refusals (assoc-in counter (conj bump :updates :n) [:+ n 5]))))))

(deftest compile-domain-throws-the-violations-as-data
  (let [error (try (domain/compile-domain (assoc-in counter (conj bump :guard) [:= status 42]))
                   nil
                   (catch clojure.lang.ExceptionInfo e (ex-data e)))]
    (is (= :hive-domain/invalid (:error error)))
    (is (every? #(m/validate check-machine/Violation %) (:errors error)))
    (is (= [:type-mismatch] (map :reason (:errors error))))))

(deftest initial-states-can-be-false-or-nil
  (let [check (fn [initial]
                (refusals {:domain/id :flag/v1
                           :types {:flag/state [:enum false nil true]}
                           :machines {:flag/machine {:state :flag/state :initial initial
                                                    :state-domain [false nil] :transitions {}}}}))]
    (is (nil? (check false)))
    (is (nil? (check nil)))
    (is (= [[[:flag/machine :initial] :initial-not-in-domain]] (check true)))))

(deftest the-initial-state-and-the-domains-are-checked
  (testing "e: initial outside the type, violating an invariant, missing keys"
    (let [bounded (assoc-in counter [:laws :counter/bounded :assert] [:<= n 1])]
      (is (= [[[:counter/machine :initial] :initial-outside-type]]
             (refusals (assoc-in counter (conj machine :initial) {:status :open :n 7}))))
      (is (= [[[:counter/machine :initial :counter/bounded] :initial-violates-invariant]]
             (refusals (assoc-in bounded (conj machine :initial) {:status :open :n 2}))))
      (is (= [[[:counter/machine :initial] :initial-outside-type]]
             (refusals (assoc-in counter (conj machine :initial) {:status :open}))))))
  (testing "f: an input domain whose elements are not of the input type"
    (is (= [[[:counter/machine :transition :counter/bump :input-domain]
             :input-domain-outside-type]]
           (refusals (assoc-in counter (conj bump :input-domain) [{:amount 5}])))))
  (testing "g: a literal state domain outside the type, or without the initial state"
    (is (= [[[:counter/machine :state-domain] :state-domain-outside-type]]
           (refusals (assoc-in counter (conj machine :state-domain)
                               [{:status :open :n 0} {:status :weird :n 0}]))))
    (is (= [[[:counter/machine :initial] :initial-not-in-domain]]
           (refusals (assoc-in counter (conj machine :state-domain)
                               [{:status :open :n 1} {:status :open :n 2}
                                {:status :closed :n 1} {:status :closed :n 2}])))))
  (testing "h: a liveness entry naming an invariant law"
    (is (= [[[:counter/machine :liveness :counter/bounded] :liveness-names-invariant]]
           (refusals (assoc-in counter (conj machine :liveness) [:counter/bounded]))))))

(deftest expressions-are-checked-against-the-types
  (testing "a: a guard reading a state field or input field that does not exist"
    (is (= [[[:counter/machine :transition :counter/bump :guard] :unknown-field]]
           (refusals (assoc-in counter (conj bump :guard)
                               [:= [:get [:var :state] :no-such-field] 1]))))
    (is (= [[[:counter/machine :transition :counter/bump :guard] :unknown-field]]
           (refusals (assoc-in counter (conj bump :guard)
                               [:= [:get [:var :input] :nope] 1])))))
  (testing "b: a guard of the wrong type, and a guard that is not boolean"
    (is (= [[[:counter/machine :transition :counter/bump :guard] :type-mismatch]]
           (refusals (assoc-in counter (conj bump :guard) [:= status 42]))))
    (is (= [[[:counter/machine :transition :counter/bump :guard] :guard-not-boolean]]
           (refusals (assoc-in counter (conj bump :guard) [:+ n 1])))))
  (testing "c: an update writing an unknown field"
    (is (= [[[:counter/machine :transition :counter/bump :updates :ghost]
             :update-unknown-field]]
           (refusals (assoc-in counter (conj bump :updates :ghost) 1)))))
  (testing "d: an update leaving the field type, or naming a missing enum value"
    (is (= [[[:counter/machine :transition :counter/bump :updates :n]
             :update-outside-type]]
           (refusals (assoc-in counter (conj bump :updates :n) 99))))
    (is (= [[[:counter/machine :transition :counter/close :updates :status]
             :update-outside-type]]
           (refusals (assoc-in counter (conj machine :transitions :counter/close
                                             :updates :status)
                               :exploded))))))

(def ^:private examples
  {:caixa (caixa/spec) :parcela (parcela/spec) :outbound outbound/spec :bazaar bazaar/spec})

(defn- unlinked-relations
  "Ids of the :relation laws of `spec` that carry no :checked-on."
  [spec]
  (->> (:laws (domain/normalize spec))
       (keep (fn [[id law]] (when (and (= :relation (:kind law)) (not (:checked-on law))) id)))
       sort vec))

(deftest no-step-law-loses-its-transition-unnoticed
  ;; bazaar's payment-conserved is the relation of an operation method, not
  ;; a step of a machine: it claims nothing about a transition.
  (is (= {:caixa [] :parcela [] :outbound [] :bazaar [:bazaar/payment-conserved]}
         (update-vals examples unlinked-relations))))

(deftest what-check-reports-of-the-examples-is-pinned
  (let [machines (update-vals examples #(:machines (domain/check %)))
        disabled (fn [report] (into {} (for [[m {:keys [implicitly-disabled]}] report
                                             [t {:keys [count]}] implicitly-disabled
                                             :when (pos? count)]
                                         [[m t] count])))]
    (testing "no correct example has a step its type silently disables"
      (is (= {:caixa {} :parcela {} :outbound {} :bazaar {}} (update-vals machines disabled))))
    (testing "the double post is refused: both applies leave the state type from
              a reachable state, and the laws against it are broken"
      (is (= [[[:caixa/machine :transition :caixa/apply-r1]
               :enabled-transition-leaves-finite-state-domain]
              [[:caixa/machine :transition :caixa/apply-r2]
               :enabled-transition-leaves-finite-state-domain]
              [[:caixa/machine :invariants :caixa/applied-once-1] :reachable-violates-invariant]
              [[:caixa/machine :invariants :caixa/applied-once-2] :reachable-violates-invariant]
              [[:caixa/machine :invariants :caixa/total-in-range-1] :reachable-violates-invariant]
              [[:caixa/machine :law :caixa/applied-is-final-1.apply-r1.1 :checked-on]
               :step-violates-law]
              [[:caixa/machine :law :caixa/applied-is-final-1.apply-r1.2 :checked-on]
               :step-violates-law]
              [[:caixa/machine :law :caixa/applied-is-final-2.apply-r2.1 :checked-on]
               :step-violates-law]
              [[:caixa/machine :law :caixa/applied-is-final-2.apply-r2.2 :checked-on]
               :step-violates-law]]
             (refusals (caixa/defective-spec)))))
    (testing "the report of the double post still counts the steps its type disables"
      (is (= {[:caixa/machine :caixa/apply-r1] 4 [:caixa/machine :caixa/apply-r2] 9}
             (disabled (check-machine/report (domain/normalize (caixa/defective-spec)))))))
    (testing "no step law of an example has a premise no state satisfies"
      (is (= {:caixa [] :parcela [] :outbound [] :bazaar []}
             (update-vals machines #(vec (mapcat :vacuous-premises (vals %)))))))))

(def ^:private noted
  "The counter with an unbounded :note field: its state type has no finite
   domain, so only the checks that enumerate nothing can run. Its one dead
   end, open at n 2, is the declared end."
  (-> counter
      (assoc-in [:types :counter/state]
                [:map {:closed true} [:status :counter/status]
                 [:n [:int {:min 0 :max 2}]] [:note :string]])
      (assoc-in (conj machine :terminal) [:= n 2])
      (assoc-in (conj machine :initial) {:status :open :n 0 :note ""})
      (update-in (conj machine :transitions) dissoc :counter/close)
      (assoc-in (conj bump :state-domain) [{:status :open :n 0 :note ""}
                                           {:status :open :n 1 :note ""}
                                           {:status :open :n 2 :note ""}])))

(deftest without-a-finite-domain-the-checks-that-need-none-still-run
  (testing "the machine itself compiles, and check says what it skipped"
    (is (nil? (refusals noted)))
    (is (= :skipped (get-in (domain/check noted)
                            [:machines :counter/machine :bounded-checks :status]))))
  (testing "an initial state outside the state type"
    (is (= [[[:counter/machine :initial] :initial-outside-type]]
           (refusals (assoc-in noted (conj machine :initial) {:status :open :n 7 :note ""})))))
  (testing "an initial state that violates an invariant"
    (is (= [[[:counter/machine :initial :counter/bounded] :initial-violates-invariant]]
           (refusals (-> noted
                         (assoc-in [:laws :counter/bounded :assert] [:<= n 1])
                         (assoc-in (conj machine :initial) {:status :open :n 2 :note ""}))))))
  (testing "an input domain outside its type"
    (is (= [[[:counter/machine :transition :counter/bump :input-domain]
             :input-domain-outside-type]]
           (refusals (assoc-in noted (conj bump :input-domain) [{:amount 5}]))))))

(def ^:private stays
  "A step law checked on the counter's bump."
  {:kind :relation :params {:state :counter/state}
   :assert [:<= n 2] :checked-on {:transition :counter/bump}})

(def ^:private noted-two
  "`noted` with a second transition that declares no state domain of its
   own, and a step law on each transition."
  (-> noted
      (assoc-in (conj machine :transitions :counter/close)
                {:id :counter/close :state :counter/state
                 :input :counter/step :input-domain [{:by 1}]
                 :guard [:= status :open] :updates {:status :closed}})
      (assoc-in [:laws :counter/bump-stays] stays)
      (assoc-in [:laws :counter/close-stays]
                (assoc stays :checked-on {:transition :counter/close}))))

(deftest without-a-finite-domain-no-check-is-silently-skipped
  (testing "an input a law is checked on that the transition does not take"
    (is (= [[[:counter/machine :law :counter/bump-stays :checked-on] :unknown-input]]
           (refusals (assoc-in noted [:laws :counter/bump-stays]
                               (assoc-in stays [:checked-on :input] {:by 9}))))))
  (testing "a transition with its own finite domain is checked for being dead
            and for leaving that domain"
    (is (= [[[:counter/machine :transition :counter/bump] :transition-dead]
            [[:counter/machine :transition :counter/bump]
             :enabled-transition-leaves-finite-state-domain]]
           (refusals (assoc-in noted (conj bump :updates :n) [:+ n 5])))))
  (testing "a law on a transition with its own finite domain has its premise checked"
    (is (= [[[:counter/machine :law :counter/bump-stays :checked-on]
             :law-premise-narrower-than-guard]]
           (refusals (assoc-in noted [:laws :counter/bump-stays]
                               (assoc stays :when [:= n 0]))))))
  (testing "check names every check it skipped, for which subject, and why.
            Reachability is the machine's: one transition without finite
            states skips the domain exits of every transition"
    (is (= {:status :skipped
            :reason {:reason :unbounded-string :field :note}
            :skipped [{:check :initial-in-domain :subject [:counter/machine :initial]}
                      {:check :dead-transitions
                       :subject [:counter/machine :transition :counter/close]}
                      {:check :domain-exits
                       :subject [:counter/machine :transition :counter/bump]}
                      {:check :domain-exits
                       :subject [:counter/machine :transition :counter/close]}
                      {:check :law-premises
                       :subject [:counter/machine :law :counter/bump-stays :checked-on]}
                      {:check :law-premises
                       :subject [:counter/machine :law :counter/close-stays :checked-on]}
                      {:check :terminal-coverage
                       :subject [:counter/machine :terminal]}
                      {:check :reached-laws
                       :subject [:counter/machine :invariants :counter/bounded]}
                      {:check :reached-laws
                       :subject [:counter/machine :law :counter/bump-stays :checked-on]}
                      {:check :reached-laws
                       :subject [:counter/machine :law :counter/close-stays :checked-on]}]}
           (get-in (domain/check noted-two) [:machines :counter/machine :bounded-checks]))))
  (testing "compile-domain carries the same report"
    (is (= {:status :skipped
            :reason {:reason :unbounded-string :field :note}
            :skipped [{:check :initial-in-domain :subject [:counter/machine :initial]}]}
           (get-in (domain/compile-domain noted)
                   [:report :machine-checks :counter/machine :bounded-checks])))
    (is (= {:status :ran
            :ran [:initial-in-domain :dead-transitions :domain-exits :law-premises
                   :terminal-coverage :reached-laws]}
           (get-in (domain/compile-domain counter)
                   [:report :machine-checks :counter/machine :bounded-checks])))))

(deftest a-bare-map-child-names-a-type-and-is-checked-not-thrown-on
  ;; In Malli a bare keyword child of a :map, `[:map :a/b]`, is the field
  ;; :a/b whose schema is the registered type :a/b.
  (let [by-input [:get [:var :input] :counter/by]
        by-ref (-> counter
                   (assoc-in [:types :counter/by] [:int {:min 1 :max 1}])
                   (assoc-in [:types :counter/step] [:map {:closed true} :counter/by])
                   (assoc-in (conj bump :input-domain) [{:counter/by 1}])
                   (assoc-in (conj bump :updates) {:n [:+ n by-input]})
                   (assoc-in (conj machine :transitions :counter/close :input-domain)
                             [{:counter/by 1}]))
        note-state (-> counter
                       (assoc-in [:types :counter/note] [:enum :x])
                       (assoc-in [:types :counter/state]
                                 [:map {:closed true}
                                  [:status :counter/status]
                                  [:n [:int {:min 0 :max 2}]]
                                  :counter/note])
                       (assoc-in (conj machine :initial)
                                 {:status :open :n 0 :counter/note :x}))
        note [:get [:var :state] :counter/note]]
    (testing "in an input type: the field has the type it names"
      (is (nil? (refusals by-ref)))
      (is (= [[[:counter/machine :transition :counter/bump :guard] :type-mismatch]]
             (refusals (assoc-in by-ref (conj bump :guard) [:= by-input :open])))))
    (testing "in the state type: the domain is derived and the field is typed"
      (is (nil? (refusals note-state)))
      (is (= {:status :ran
              :ran [:initial-in-domain :dead-transitions :domain-exits :law-premises
                   :terminal-coverage :reached-laws]}
             (get-in (domain/check note-state)
                     [:machines :counter/machine :bounded-checks])))
      (is (= [[[:counter/machine :transition :counter/bump :guard] :type-mismatch]]
             (refusals (assoc-in note-state (conj bump :guard)
                                 [:and [:= note 1] [:= status :open] [:< n 2]])))))
    (testing "a bare child naming no declared type is refused by name"
      (is (= [[[:counter/machine :transition :counter/bump :input-domain]
               :input-domain-outside-type]
              [[:counter/machine :transition :counter/close :input-domain]
               :input-domain-outside-type]]
             (refusals (update by-ref :types dissoc :counter/by))))
      (is (= [[[:counter/machine :initial] :initial-outside-type]]
             (refusals (update note-state :types dissoc :counter/note)))))))

(deftest a-state-type-without-fields-is-refused-by-name-not-thrown-on
  ;; Malli's form of [:map] and [:map {}] is the bare keyword :map.
  (doseq [state-type [[:map] [:map {}] :map [:map {:closed true}]]]
    (let [spec (assoc-in counter [:types :counter/state] state-type)
          reasons (set (map second (refusals spec)))]
      (is (seq reasons) (pr-str state-type))
      (is (contains? reasons :unknown-field) (pr-str state-type))))
  (testing "the domain is answered invalid, as for the closed empty map"
    (is (false? (:valid? (domain/check (assoc-in counter [:types :counter/state] [:map])))))
    (is (= (refusals (assoc-in counter [:types :counter/state] [:map {:closed true}]))
           (refusals (assoc-in counter [:types :counter/state] [:map]))))))

(deftest an-invariant-with-when-is-checked-at-initial-only-where-its-when-holds
  ;; An :invariant law's :when is its premise,
  ;; read as [:implies when assert], as `domain/law-predicate` reads it on a
  ;; step. Before, :initial evaluated the :assert alone, and the refusal did
  ;; not say that a :when was there.
  (let [claim {:kind :invariant :params {:state :counter/state} :assert [:= n 2]}
        spec (fn [law initial]
               (-> counter
                   (assoc-in [:laws :counter/bounded] law)
                   (assoc-in (conj machine :initial) initial)))
        premised (assoc claim :when [:= status :closed])]
    (testing "the :when is false at the initial state: no violation there, only
              at the first closed state a step reaches"
      (is (= [[[:counter/machine :invariants :counter/bounded] :reachable-violates-invariant]]
             (refusals (spec premised {:status :open :n 0})))))
    (testing "the :when holds at the initial state and the claim does not: refused"
      (is (= [[[:counter/machine :initial :counter/bounded] :initial-violates-invariant]]
             (refusals (spec premised {:status :closed :n 0})))))
    (testing "the refusal names the :when it read"
      (is (= [:= status :closed]
             (:when (first (:errors (domain/check (spec premised {:status :closed :n 0}))))))))
    (testing "the :when holds and so does the claim: accepted"
      (is (nil? (refusals (spec premised {:status :closed :n 2})))))
    (testing "a law without :when is checked as before; its refusal carries no :when"
      (let [error (first (:errors (domain/check (spec claim {:status :open :n 0}))))]
        (is (= :initial-violates-invariant (:reason error)))
        (is (not (contains? error :when)))))))

(deftest a-terminal-that-covers-every-reachable-state-of-a-moving-machine-is-refused
  ;; `:terminal true` on a machine with
  ;; transitions declares every state an accepted end, so the deadlock check
  ;; is off by declaration. It is refused, naming a reachable state that
  ;; moves and the transitions enabled there.
  (doseq [terminal [true [:>= n 0]]]
    (let [errors (:errors (domain/check (assoc-in counter (conj machine :terminal) terminal)))]
      (is (= [[[:counter/machine :terminal] :terminal-covers-every-state]]
             (mapv (juxt :subject :reason) errors))
          (pr-str terminal))
      (is (= {:state {:status :open :n 0} :transitions [:counter/bump :counter/close]}
             (select-keys (first errors) [:state :transitions]))
          (pr-str terminal))))
  (testing "a terminal that holds only where the machine may stop is accepted,
            also when a move is still enabled in a terminal state"
    (is (nil? (refusals (assoc-in counter (conj machine :terminal) [:= status :closed]))))
    ;; holds in every dead end and also in the moving {open 1} and {open 2}
    (is (nil? (refusals (assoc-in counter (conj machine :terminal)
                                  [:or [:= status :closed] [:>= n 1]]))))
    (testing "a terminal that misses a dead end is the undeclared dead end"
      (is (= [[[:counter/machine :dead-end] :undeclared-dead-end]]
             (refusals (assoc-in counter (conj machine :terminal) [:>= n 1]))))))
  (testing "a terminal that holds everywhere on a machine that cannot move is accepted"
    (is (nil? (refusals (-> counter
                            (assoc-in (conj machine :initial) {:status :closed :n 0})
                            (assoc-in (conj machine :state-domain) [{:status :closed :n 0}])
                            (assoc-in (conj machine :terminal) true)))))))

(defn- erroring-row
  "A :steps row whose check throws `error` on its one unit."
  [error]
  {:id :boom :stage :steps
   :units (fn [ctx] [{:subject [(:machine-id ctx) :initial] :states [{}]}])
   :check (fn [_ _] (throw error))})

(deftest a-steps-row-that-throws-an-error-is-a-named-refusal
  ;; An Error was rethrown raw, with neither
  ;; the check nor the machine. It is now a refusal of the unit it was
  ;; checking, so the domain fails closed, naming the check.
  (let [{:keys [valid? errors]}
        (domain/check counter {:machine-checks (conj check-machine/checks
                                                     (erroring-row (AssertionError. "assert blew")))})]
    (is (false? valid?))
    (is (= [{:kind :machine :subject [:counter/machine :initial] :reason :check-raised-error
             :check :boom :error "java.lang.AssertionError" :message "assert blew"}]
           errors)))
  (testing "a VirtualMachineError is a resource failure: never data, it propagates"
    (doseq [error [(StackOverflowError. "deep") (OutOfMemoryError. "full")]]
      (is (identical? error
                      (try (domain/check counter {:machine-checks (conj check-machine/checks
                                                                        (erroring-row error))})
                           nil
                           (catch VirtualMachineError e e)))
          (pr-str (class error))))))

(defn- rogue-violations
  "A check that answers a reason outside the closed set."
  [{:keys [machine-id]}]
  [{:subject [machine-id :initial] :reason :not-a-reason}])

(defn- map-subject-violations
  "A check whose subject tail holds a map, which a findings fingerprint cannot read."
  [{:keys [machine-id]}]
  [{:subject [machine-id :initial {:n 1}] :reason :initial-outside-type}])

(defn- list-subject-violations
  "A check whose subject is a list, not a vector."
  [{:keys [machine-id]}]
  [{:subject (list machine-id :initial) :reason :initial-outside-type}])

(defn- lazy-subject-violations
  "A check whose subject is a lazy seq, not a vector."
  [{:keys [machine-id]}]
  [{:subject (map identity [machine-id :initial]) :reason :initial-outside-type}])

(deftest a-violation-outside-the-schema-is-a-programming-error
  (doseq [[entry wanted] [[rogue-violations :not-a-reason]
                          [map-subject-violations {:n 1}]
                          [list-subject-violations :initial]
                          [lazy-subject-violations :initial]]]
    (let [table (conj check-machine/checks {:id :rogue :stage :static :violations entry})
          error (try (domain/check counter {:machine-checks table}) nil
                     (catch clojure.lang.ExceptionInfo e (ex-data e)))]
      (is (= :hive-domain/invalid-violation (:error error)) (pr-str entry))
      (is (= [:rogue :counter/machine] [(:check error) (:machine error)]))
      (is (some #{wanted} (flatten (seq (:violation error))))
          (pr-str error)))))
