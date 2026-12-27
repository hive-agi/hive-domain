(ns hive-domain.law-parameter-test
  "A law of a machine means the same whatever its parameters are called, in
   every lowering, and a variable nothing binds is refused by name."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.case-export :as case-export]
            [hive-domain.certificate :as certificate]
            [hive-domain.core :as domain]
            [hive-domain.emit.go.plan :as go-plan]
            [hive-domain.emit.recife :as recife]
            [hive-domain.emit.tla :as tla]
            [hive-domain.stateful :as stateful]
            [hive-domain.proto.behaviour :as behaviour]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- on [variable] [:get [:var variable] :on])

(defn- flag-spec
  "A flag that is set once. Its laws read the state as `parameter`:
   `:flag/bounded` is an invariant, `:flag/leads` and `:flag/recurs` are
   liveness laws. `:flag/step` is checked on the one transition and reads the
   state as `parameter` and the input as `input`."
  ([parameter] (flag-spec parameter :input))
  ([parameter input]
   {:domain/id :flag/v1
    :types {:flag/state [:map {:closed true} [:on :boolean]]
            :flag/other [:map {:closed true} [:on :boolean]]
            :flag/input [:map {:closed true} [:to :boolean]]}
    :laws {:flag/bounded {:kind :invariant :params {parameter :flag/state}
                          :when [:= (on parameter) true]
                          :assert [:not= (on parameter) false]}
           :flag/leads {:kind :leads-to :params {parameter :flag/state}
                        :when [:= (on parameter) false] :assert [:= (on parameter) true]}
           :flag/recurs {:kind :always-eventually :params {parameter :flag/state}
                         :assert [:= (on parameter) true]}
           :flag/step {:kind :relation :params {parameter :flag/state input :flag/input}
                       :checked-on {:transition :flag/set}
                       :when [:= (on parameter) false]
                       :assert [:= [:get [:var input] :to] true]}}
    :machines {:flag/machine
               {:state :flag/state :initial {:on false}
                :invariants [:flag/bounded] :liveness [:flag/leads :flag/recurs]
                :terminal [:= (on :state) true]
                :transitions {:flag/set {:id :flag/set :state :flag/state
                                         :input :flag/input :input-domain [{:to true}]
                                         :guard [:= (on :state) false]
                                         :updates {:on true}}}}}}))

(defn- refusals [spec]
  (mapv (juxt :subject :reason) (:errors (domain/check spec))))

(defn- unchecked
  "The compiled `flag-spec` with `:flag/bounded` reading the unbound `:x`,
   compiled without the check that refuses it."
  []
  (domain/compile-unchecked
   (domain/normalize (assoc-in (flag-spec :state) [:laws :flag/bounded]
                               {:kind :invariant :assert (on :x)}))))

(deftest normalization-gives-the-state-one-name
  (is (= (update (domain/normalize (flag-spec :state)) :laws dissoc :flag/step)
         (update (domain/normalize (flag-spec :s)) :laws dissoc :flag/step)))
  (testing "a second normalization changes nothing"
    (let [once (domain/normalize (flag-spec :s :i))]
      (is (= once (domain/normalize once)))))
  (testing "a quantifier that binds :state does not capture the parameter"
    (is (= [:some [:state_1 0 2] [:and [:= [:var :state_1] 1] (on :state)]]
           (get-in (domain/normalize
                    (assoc-in (flag-spec :s) [:laws :flag/bounded :assert]
                              [:some [:state 0 2] [:and [:= [:var :state] 1] (on :s)]]))
                   [:laws :flag/bounded :assert]))))
  (testing "a law no machine lists keeps its names"
    (let [law {:kind :invariant :params {:s :flag/state} :assert (on :s)}]
      (is (= law (select-keys (get-in (domain/normalize
                                       (assoc-in (flag-spec :state) [:laws :flag/loose] law))
                                      [:laws :flag/loose])
                              (keys law)))))))

(deftest every-lowering-reads-the-same-law-under-either-name
  (let [lowered (fn [parameter]
                  (let [artifact (domain/compile-domain (flag-spec parameter))
                        machine (get-in artifact [:machines :flag/machine])
                        states [{:on false} {:on true}]]
                    {:recife (recife/forms (get-in machine [:recife :plan]))
                     :tla (tla/render artifact :flag/machine)
                     :go (:invariants (go-plan/machine-plan artifact :flag/machine
                                                            {:package "flag"}))
                     :kernel (get-in machine [:ansatz :obligations])
                     :stateful (update-vals (:invariants (stateful/machine machine))
                                            #(mapv % states))
                     :cases (case-export/state-validity artifact :flag/machine)}))
        expected (lowered :state)
        actual (lowered :s)]
    (doseq [lowering (keys expected)]
      (testing lowering
        (is (seq (get expected lowering)))
        (is (= (get expected lowering) (get actual lowering)))))
    (is (= :rendered (get-in actual [:tla :status])))
    (is (= [true true] (get-in actual [:stateful :flag/bounded])))))

(deftest a-law-checked-on-a-transition-reads-its-input-under-any-name
  (doseq [input [:input :i]]
    (testing input
      (let [spec (flag-spec :s input)
            broken (assoc-in spec [:laws :flag/step :assert]
                             [:= [:get [:var input] :to] false])
            certified (fn [spec]
                        (try (certificate/generate (certificate/machine-view spec :flag/machine))
                             :certified
                             (catch clojure.lang.ExceptionInfo e
                               (get-in (ex-data e) [:witness :law]))))]
        (is (= [] (refusals spec)))
        (is (= :certified (certified spec)))
        (is (= :flag/step (certified broken)))))))

(deftest the-states-an-invariant-leaves-are-the-same-under-either-name
  ;; A proto machine may declare its state domain as `:invariant-states`. It is
  ;; resolved before the spec is normalized as a whole.
  (doseq [parameter [:state :s]]
    (is (= [{:on false}]
           (-> (flag-spec parameter)
               (update :types update-vals (fn [schema] {:schema schema}))
               (assoc-in [:laws :flag/bounded :assert] [:= (on parameter) false])
               (assoc-in [:machines :flag/machine :state-domain] :invariant-states)
               behaviour/resolve-domains
               (get-in [:machines :flag/machine :state-domain])))
        parameter)))

(deftest a-variable-nothing-binds-is-refused-by-name
  (testing "check names the law and the variable, for every kind"
    (doseq [law-id [:flag/bounded :flag/leads :flag/recurs]
            variable [:x :input :output]]
      (is (= [[[:flag/machine :law law-id :assert] :unknown-variable]]
             (refusals (assoc-in (flag-spec :state) [:laws law-id :assert]
                                 [:= (on variable) true])))
          (pr-str law-id variable))))
  (testing "the premise too, which would otherwise never hold"
    (is (= [[[:flag/machine :law :flag/leads :when] :unknown-variable]]
           (refusals (assoc-in (flag-spec :state) [:laws :flag/leads :when]
                               [:= (on :x) true])))))
  (testing "a law checked on a transition binds the state and the input, no more"
    (is (= [[[:flag/machine :law :flag/step :assert] :unknown-variable]]
           (refusals (assoc-in (flag-spec :state) [:laws :flag/step :assert]
                               [:= (on :x) true])))))
  (testing "a parameter of another type is not the state"
    (is (= [[[:flag/machine :law :flag/recurs :assert] :unknown-variable]]
           (refusals (assoc-in (flag-spec :s) [:laws :flag/recurs :params :s] :flag/other)))))
  (testing "nor is one beside a :state of another type"
    (is (= [[[:flag/machine :law :flag/recurs :params] :law-param-type-differs]]
           (refusals (assoc-in (flag-spec :s) [:laws :flag/recurs :params :state] :flag/other)))))
  (testing "nor one shared by machines of different state types"
    (let [spec (flag-spec :s)
          other (-> (get-in spec [:machines :flag/machine])
                    (assoc :state :flag/other :invariants [] :liveness [:flag/recurs])
                    (update :transitions
                            (fn [{set-flag :flag/set}]
                              {:flag/set-other (assoc set-flag :id :flag/set-other
                                                      :state :flag/other)})))]
      (is (= [[[:flag/other-machine :law :flag/recurs :assert] :unknown-variable]]
             (refusals (assoc-in spec [:machines :flag/other-machine] other)))))))

(deftest no-lowering-lets-an-unbound-variable-pass-when-the-check-is-skipped
  (testing "the model-check source refuses it, wherever it stands"
    (doseq [form [#(recife/property-form {:id :flag/leads :kind :leads-to
                                          :antecedent [:= (on :x) true] :expression true})
                  #(recife/property-form {:id :flag/recurs :kind :always-eventually
                                          :expression (on :x)})
                  #(recife/invariant-form {:id :flag/bounded :kind :invariant
                                           :expression [:in 1 (on :x)]})]]
      (is (= {:reason :unbound-variable :variable :x :bound [:state]}
             (try (form) nil (catch clojure.lang.ExceptionInfo e (ex-data e)))))))
  (testing "the TLA+ text is refused, naming the law"
    (is (= {:status :unsupported :reason :unsupported-get-target :law :flag/bounded}
           (select-keys (tla/render (unchecked) :flag/machine) [:status :reason :law]))))
  (testing "the Go core is refused"
    (is (= :go/unsupported-read
           (try (go-plan/machine-plan (unchecked) :flag/machine {:package "flag"}) nil
                (catch clojure.lang.ExceptionInfo e (:reason (ex-data e)))))))
  (testing "the plain state machine reads the law as broken, never as kept"
    (is (= [false false]
           (mapv (get-in (stateful/machine (get-in (unchecked) [:machines :flag/machine]))
                         [:invariants :flag/bounded])
                 [{:on false} {:on true}]))))
  (testing "the kernel gets no initial obligation, so the invariant is never proven"
    (is (= [[:unsupported :initial-leaves-paths-unbound]]
           (->> (get-in (unchecked) [:machines :flag/machine :ansatz :obligations])
                vals
                (filter #(= :inductive-init (:kind %)))
                (mapv (juxt :status :reason)))))))
