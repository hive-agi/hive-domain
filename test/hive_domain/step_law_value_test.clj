(ns hive-domain.step-law-value-test
  "A step law that has no value at a step, because it compares a field that is
   absent there, is refused by name: by `check` where the machine takes the
   step, and by the certificate and the mutant check wherever they read it."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.certificate :as certificate]
            [hive-domain.core :as domain]
            [hive-domain.mutate :as mutate]
            [hive-domain.mutate.negate :as negate]
            [hive-domain.prove :as prove]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private n [:get [:var :state] :n])
(def ^:private open [:= [:get [:var :state] :done] false])
(def ^:private present [:not= n nil])
(def ^:private at-most-two [:<= n 2])

(defn- spec
  "A machine that sets the optional field `:n` when it is absent, and finishes
   under `guard`. The law `law` is checked on the finishing step."
  [initial guard law]
  {:domain/id :o/v1
   :types {:o/state [:map {:closed true}
                     [:n {:optional true} [:int {:min 0 :max 3}]]
                     [:done :boolean]]
           :o/in [:enum :go]}
   :laws {:o/law (merge {:kind :relation :params {} :checked-on {:transition :o/finish}} law)}
   :machines {:o/m {:state :o/state :initial initial :invariants [] :liveness []
                    ;; an optional field has no derived domain
                    :state-domain (vec (for [done [false true]
                                             field [{} {:n 0} {:n 1} {:n 2} {:n 3}]]
                                         (assoc field :done done)))
                    :terminal [:= [:get [:var :state] :done] true]
                    :transitions
                    {:o/set {:id :o/set :state :o/state :input :o/in :input-domain [:go]
                             :guard [:and open [:= n nil]] :updates {:n 1}}
                     :o/finish {:id :o/finish :state :o/state :input :o/in :input-domain [:go]
                                :guard guard :updates {:done true}}}}}})

(def ^:private absent-there
  "The step at which the law has no value."
  {:transition :o/finish :state {:done false} :input :go :nil-paths [[:state :n]]})

(defn- refusals [spec]
  (mapv #(dissoc % :kind) (:errors (domain/check spec))))

(defn- outcome
  "What `f` answers, the data of the ex-info it throws, or the class of
   anything else it throws."
  [f]
  (try (f)
       (catch clojure.lang.ExceptionInfo e (ex-data e))
       (catch Throwable e (class e))))

(defn- certified [spec]
  (let [answer (outcome #(certificate/generate (certificate/machine-view spec :o/m)))]
    (if (:certificate/format answer) :certified answer)))

(defn- mutated
  "The two mutant reports a `prove` run asks for."
  [spec]
  (let [machine (get-in (domain/compile-unchecked (domain/normalize spec)) [:machines :o/m])]
    [(outcome #(do (mutate/unjustified machine) :judged))
     (outcome #(do (negate/negated machine) :judged))]))

(def ^:private named
  (merge {:error :hive-domain/law-not-evaluable :law :o/law} absent-there))

(deftest a-step-law-without-a-value-at-a-step-is-refused-by-check
  (let [refused [(merge {:subject [:o/m :law :o/law :checked-on] :reason :law-not-evaluable}
                        absent-there)]]
    (testing "in the assertion, and in the premise"
      (is (= refused (refusals (spec {:done false} open {:assert at-most-two}))))
      (is (= refused (refusals (spec {:done false} open {:when [:<= n 3] :assert true})))))
    (testing "on the one input the law names"
      (is (= refused (refusals (spec {:done false} open
                                     {:assert at-most-two
                                      :checked-on {:transition :o/finish :input :go}})))))
    (testing "compile-domain refuses it with the same error"
      (is (= :hive-domain/invalid
             (:error (outcome #(domain/compile-domain
                                (spec {:done false} open {:assert at-most-two})))))))))

(deftest a-law-that-names-one-input-is-asked-at-that-input-alone
  (let [law {:assert [:or [:= [:var :input] :go] at-most-two]}
        two-inputs (fn [law]
                     (-> (spec {:done false} open law)
                         (assoc-in [:types :o/in] [:enum :go :stop])
                         (assoc-in [:machines :o/m :transitions :o/finish :input-domain]
                                   [:go :stop])))
        on (fn [input] (assoc law :checked-on {:transition :o/finish :input input}))
        refused [(merge {:subject [:o/m :law :o/law :checked-on] :reason :law-not-evaluable}
                        absent-there {:input :stop})]]
    (is (= [] (refusals (two-inputs (on :go)))))
    (is (= refused (refusals (two-inputs (on :stop)))))
    (is (= refused (refusals (two-inputs law))) "a law that names none is asked at each")))

(deftest without-the-reachable-states-the-assertion-is-not-asked-and-check-says-so
  ;; The transition :o/set has no finite states, so what is reachable is unknown.
  (let [partial-spec (fn [law]
                       (let [states [{:done false} {:done true} {:n 1 :done false} {:n 1 :done true}]]
                         (-> (spec {:done false} open law)
                             (assoc-in [:types :o/state 2] [:n {:optional true} :int])
                             (update-in [:machines :o/m] dissoc :state-domain)
                             (assoc-in [:machines :o/m :transitions :o/finish :state-domain] states))))
        skipped (fn [spec]
                  (set (map (juxt :check :subject)
                            (get-in (domain/check spec) [:machines :o/m :bounded-checks :skipped]))))
        row [:law-premises [:o/m :law :o/law :checked-on]]]
    (is (= [] (refusals (partial-spec {:assert at-most-two}))))
    (is (contains? (skipped (partial-spec {:assert at-most-two})) row))
    (is (not (contains? (skipped (spec {:done false :n 1} open {:assert at-most-two})) row)))
    (testing "the premise is still asked"
      (is (= [:law-not-evaluable]
             (map :reason (refusals (partial-spec {:when at-most-two :assert true}))))))))

(deftest a-step-law-with-a-value-at-every-step-is-accepted
  (testing "the law says what holds when the field is absent"
    (doseq [law [{:assert [:implies present at-most-two]}
                 {:assert [:or [:= n nil] at-most-two]}
                 {:assert [:not= n 3]}]
            :let [spec (spec {:done false} open law)]]
      (is (= [] (refusals spec)) (pr-str law))
      (is (= :certified (certified spec)) (pr-str law))
      (is (= [:judged :judged] (mutated spec)) (pr-str law))))
  (testing "no state the machine reaches lacks the field"
    (let [spec (spec {:done false :n 1} open {:assert at-most-two})]
      (is (= [] (refusals spec)))
      (is (= :certified (certified spec)))
      (is (= [:judged :judged] (mutated spec)))))
  (testing "a law that is false where it has a value is refuted, not refused"
    (is (= {:kind :relation :law :o/law}
           (-> (certified (spec {:done false :n 1} open {:assert [:<= n 0]}))
               :witness (select-keys [:kind :law]))))))

(deftest a-reader-no-check-ran-before-names-the-law
  (let [spec (spec {:done false} open {:assert at-most-two})]
    (is (= named (certified spec)))))

(deftest a-mutant-that-takes-a-step-without-a-value-names-the-law
  ;; The guard keeps the machine from finishing without :n, so `check` accepts
  ;; it. A mutant without that conjunct takes the step.
  (let [spec (spec {:done false} [:and open present] {:assert at-most-two})]
    (is (= [] (refusals spec)))
    (is (= named (certified spec)))
    (is (= named (first (mutated spec))))
    (testing "so does the mutant that negates the guard"
      (is (= named (second (mutated spec)))))))

(deftest what-prove-gathers-names-the-law
  (let [gathered (fn [spec]
                   (outcome #(do (prove/gather (domain/compile-domain spec)
                                               {:mutants mutate/unjustified} {})
                                 :gathered)))]
    (testing "a law without a value at a step of the machine is refused before a port runs"
      (is (= [:hive-domain/invalid [:law-not-evaluable]]
             ((juxt :error #(mapv :reason (:errors %)))
              (gathered (spec {:done false} open {:assert at-most-two}))))))
    (testing "one without a value only at a step of a mutant is refused by the mutant port"
      (is (= named (gathered (spec {:done false} [:and open present] {:assert at-most-two})))))
    (testing "one that says what holds without the field is judged"
      (is (= :gathered
             (gathered (spec {:done false} open {:assert [:implies present at-most-two]})))))))
