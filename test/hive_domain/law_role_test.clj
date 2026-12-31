(ns hive-domain.law-role-test
  "A law's parameter is bound by its role, never by its type alone, and a law
   two uses share is bound for each of them."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.certificate :as certificate]
            [hive-domain.core :as domain]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- flag [variable] [:get [:var variable] :flag])
(defn- x [variable] [:get [:var variable] :x])

(defn- spec
  "One machine that sets a flag once, on an input `:x`. `laws` are added as
   they are."
  [laws]
  {:domain/id :f/v1
   :types {:f/state [:map {:closed true} [:flag :boolean]]
           :f/in [:map {:closed true} [:x [:int {:min 0 :max 3}]]]}
   :laws laws
   :machines {:f/m {:state :f/state :initial {:flag false} :invariants [] :liveness []
                    :terminal [:= (flag :state) true]
                    :transitions {:f/set {:id :f/set :state :f/state :input :f/in
                                          :input-domain [{:x 0} {:x 1}]
                                          :guard [:= (flag :state) false]
                                          :updates {:flag true}}}}}})

(defn- shared
  "`spec` with one law of `params` and `assert`, checked on the transition and
   named by an operation of `signature`."
  [signature params assert]
  (assoc (spec {:f/law {:kind :relation :params params :assert assert
                        :checked-on {:transition :f/set}}})
         :operations {:f/op {:methods [{:signature signature :output :f/in :law :f/law}]}}))

(defn- refusals [spec]
  (mapv (juxt :subject :reason) (:errors (domain/check spec))))

(defn- relation
  "The runtime relation of the one method of `spec`, no check having passed."
  [spec]
  (get-in (domain/compile-unchecked (domain/normalize spec))
          [:operations :f/op :methods 0 :runtime :relation]))

(def ^:private equal-output
  (shared [:f/in] {:input :f/in :output :f/in} [:= (x :output) (x :input)]))

(def ^:private equal-arguments
  (shared [:f/in :f/in] {:arg0 :f/in :arg1 :f/in} [:= (x :arg0) (x :arg1)]))

(deftest a-law-an-operation-and-a-transition-share-is-never-rewritten
  (doseq [shared-spec [equal-output equal-arguments
                       (shared [:f/in] {:i :f/in :s :f/state} [:>= (x :i) 0])]]
    (is (= (select-keys (get-in shared-spec [:laws :f/law]) [:params :assert])
           (select-keys (get-in (domain/normalize shared-spec) [:laws :f/law])
                        [:params :assert]))))
  (testing "the method's relation tells a kept law from a broken one"
    (is (true? ((relation equal-output) {:x 0} {:x 0})))
    (is (false? ((relation equal-output) {:x 0} {:x 3})))
    (is (true? ((relation equal-arguments) [{:x 2} {:x 2}] {:x 0})))
    (is (false? ((relation equal-arguments) [{:x 0} {:x 3}] {:x 0}))))
  (testing "a transition has no output and no numbered arguments, so it refuses the law"
    (is (= [[[:f/m :law :f/law :assert] :unknown-variable]] (refusals equal-output)))
    (is (= [[[:f/m :law :f/law :assert] :unknown-variable]
            [[:f/m :law :f/law :assert] :unknown-variable]]
           (refusals equal-arguments))))
  (testing "and accepts one that reads only the state and the input"
    (is (= [] (refusals (shared [:f/in] {:input :f/in} [:>= (x :input) 0]))))))

(defn- certified
  "`:certified`, or the law the certificate of the machine refutes."
  [spec]
  (try (certificate/generate (certificate/machine-view spec :f/m))
       :certified
       (catch clojure.lang.ExceptionInfo e
         (get-in (ex-data e) [:witness :law] (:reason (ex-data e))))))

(deftest a-step-law-is-bound-where-it-is-checked
  (doseq [state [:state :s] input [:input :i]
          :let [law (fn [assert] (spec {:f/law {:kind :relation
                                                :params {state :f/state input :f/in}
                                                :checked-on {:transition :f/set}
                                                :when [:= (flag state) false]
                                                :assert assert}}))]]
    (testing (pr-str state input)
      (is (= [] (refusals (law [:<= (x input) 1]))))
      (is (= :certified (certified (law [:<= (x input) 1]))))
      (is (= :f/law (certified (law [:<= (x input) 0])))))))

(deftest a-step-law-never-chooses-between-the-state-and-the-input
  ;; The state before the step is {:flag false} and the input {:flag true}, so a
  ;; law that reads one for the other gets the opposite verdict.
  (let [subject [:f/m :law :f/law :params]
        step (fn [input-type params read]
               (-> (spec {:f/law {:kind :relation :params params
                                  :checked-on {:transition :f/set}
                                  :assert [:= (flag read) false]}})
                   (assoc-in [:types :f/flags] [:map {:closed true} [:flag :boolean]])
                   (update-in [:machines :f/m :transitions :f/set]
                              assoc :input input-type :input-domain [{:flag true}])))
        refused (fn [spec]
                  (mapv (juxt :subject :reason :parameters) (:errors (domain/check spec))))]
    (testing "one type for both: only the names :state and :input decide"
      (doseq [[params read] [[{:s :f/state :i :f/state} :i]
                             [{:state :f/state :i :f/state} :i]
                             [{:s :f/state :input :f/state} :s]
                             [{:i :f/state} :i]]
              :let [spec (step :f/state params read)
                    unplaced (vec (sort (remove #{:state :input} (keys params))))]]
        (is (= [[subject :law-parameter-ambiguous unplaced]] (refused spec)) (pr-str params))
        (is (= :law-parameter-ambiguous (certified spec)) "a reader no check ran before"))
      (doseq [params [{:state :f/state :input :f/state} {:input :f/state} {:state :f/state} {}]]
        (is (= [[[:f/m :law :f/law :checked-on] :step-violates-law nil]]
               (refused (step :f/state params :input)))
            (pr-str params))
        (is (= [] (refused (step :f/state params :state))) (pr-str params))
        (is (= :f/law (certified (step :f/state params :input))) (pr-str params))
        (is (= :certified (certified (step :f/state params :state))) (pr-str params))))
    (testing "two types: each may have one parameter of any name"
      (is (= :f/law (certified (step :f/flags {:s :f/state :i :f/flags} :i))))
      (is (= :certified (certified (step :f/flags {:s :f/state :i :f/flags} :s))))
      (doseq [[params read] [[{:i :f/flags :j :f/flags} [:i :j]]
                             [{:i :f/flags :input :f/flags} [:i :input]]
                             [{:r :f/state :s :f/state} [:r :s]]]]
        (is (= [[subject :law-parameter-ambiguous read]]
               (refused (step :f/flags params (first read))))
            (pr-str params))))
    (testing "a role's name declared with the other role's type"
      (is (= [[subject :law-param-type-differs [:state]]
              [subject :law-param-type-differs [:input]]]
             (refused (step :f/flags {:input :f/state :state :f/flags} :input))))
      (is (= [[subject :law-param-type-differs [:input]]]
             (refused (step :f/flags {:input :f/state} :input))))
      (is (= [[subject :law-param-type-differs [:state]]]
             (refused (step :f/flags {:state :f/flags} :state)))))))

(deftest a-machine-law-has-one-state-parameter
  (let [listed (fn [kind law]
                 (assoc-in (spec {:f/law (assoc law :kind kind :when true)})
                           [:machines :f/m (if (= :invariant kind) :invariants :liveness)]
                           [:f/law]))
        two (fn [parameters] {:params (zipmap parameters (repeat :f/state))
                              :assert [:= (flag (first parameters)) (flag (second parameters))]})
        ;; the refusal, with the names it gives, of a law that has no one state
        refused (fn [spec]
                  (mapv (juxt :subject :reason :parameters) (:errors (domain/check spec))))
        subject [:f/m :law :f/law :params]]
    (doseq [kind [:invariant :liveness :leads-to :always-eventually]]
      (testing kind
        (doseq [parameters [[:a :b] [:input :output] [:s :state]]]
          (is (= [[subject :law-parameter-ambiguous (vec (sort parameters))]]
                 (refused (listed kind (two parameters))))))
        (testing "nor may it read :state beside the parameter it declares"
          (is (= [[subject :law-parameter-ambiguous [:s :state]]]
                 (refused (listed kind (assoc (two [:s :state]) :params {:s :f/state}))))))
        (testing "nor call something else :state"
          (is (= [[subject :law-param-type-differs [:state]]]
                 (refused (listed kind {:params {:state :f/in} :assert [:= (flag :state) true]})))))
        (testing "an operation that names it reads the state as :state"
          (let [shared-as (fn [parameter]
                            (assoc (listed kind {:params {parameter :f/state}
                                                 :assert [:= (flag parameter) (flag parameter)]})
                                   :operations {:f/op {:input :f/state :output :f/state
                                                       :law :f/law}}))]
            (is (= [[[:law :f/law :assert] :unknown-variable nil]] (refused (shared-as :state)))
                "a method binds no state")
            (is (= [[subject :law-parameter-shared [:input]]] (refused (shared-as :input))))))))))

(deftest a-law-a-method-names-reads-only-what-the-method-binds
  ;; A name the method does not bind makes its relation false for every call,
  ;; while the law may be proven for something else.
  (let [named (fn [law signature]
                (assoc (spec {:f/law law})
                       :operations {:f/op {:methods [{:signature signature :output :f/in
                                                      :law :f/law}]}}))
        refused (fn [spec]
                  (mapv #(select-keys % [:subject :reason :law :operation :variable])
                        (:errors (domain/check spec))))
        unbound (fn [field variable]
                  [{:subject [:law :f/law field] :reason :unknown-variable :law :f/law
                    :operation :f/op :variable variable}])
        relation (fn [expression] {:kind :relation :params {} :assert expression})]
    (testing "the state of a machine"
      (is (= (unbound :assert :state)
             (refused (named (relation [:= (flag :state) true]) [:f/in]))
             (refused (named (assoc (relation [:= (flag :state) false])
                                    :checked-on {:transition :f/set})
                             [:f/in]))
             (refused (assoc-in (named (assoc (relation [:= (flag :state) (flag :state)])
                                              :kind :invariant)
                                       [:f/in])
                                [:machines :f/m :invariants] [:f/law])))))
    (testing "an argument past the signature, and a name of no role"
      (is (= (unbound :assert :arg1) (refused (named (relation [:>= (x :arg1) 0]) [:f/in]))))
      (is (= (unbound :when :y)
             (refused (named (assoc (relation true) :when [:>= (x :y) 0]) [:f/in])))))
    (testing "what the method binds, and the bound name of a quantifier"
      (is (= [] (refused (named (relation [:and [:>= (x :input) 0] [:>= (x :arg0) 0]
                                           [:>= (x :arg1) 0] [:>= (x :output) 0]
                                           [:= [:count [:var :args]] 2]
                                           [:some [:k 0 2] [:= [:var :k] 1]]])
                                [:f/in :f/in])))))))

(deftest the-type-of-a-role-is-the-type-at-its-use
  ;; Each law is true of the type it declares and false of a value the use has.
  (let [counter (fn [law]
                  {:domain/id :n/v1
                   :types {:n/state [:int {:min 0 :max 3}] :n/low [:int {:min 0 :max 1}]
                           :n/in [:int {:min 0 :max 5}] :n/five [:int {:min 5 :max 5}]
                           :n/record [:map {:closed true} [:n :n/state]]
                           :n/low-record [:map {:closed true} [:n :n/low]]}
                   :laws {:n/law (assoc law :kind :relation)}
                   :machines {:n/m {:state :n/record :initial {:n 0} :invariants [] :liveness []
                                    :terminal [:= [:get [:var :state] :n] 3]
                                    :transitions
                                    {:n/up {:id :n/up :state :n/record :input :n/in
                                            :input-domain [1]
                                            :guard [:< [:get [:var :state] :n] 3]
                                            :updates {:n [:+ [:get [:var :state] :n] 1]}}}}}})
        refused (fn [spec]
                  (mapv #(select-keys % [:subject :reason :law :role :expected :declared])
                        (:errors (domain/check spec))))
        differs (fn [subject role expected declared]
                  [{:subject subject :reason :law-param-type-differs :law :n/law
                    :role role :expected expected :declared declared}])
        at-step (fn [params assert]
                  (counter {:params params :assert assert :checked-on {:transition :n/up}}))
        named (fn [signature output params assert]
                (assoc (counter {:params params :assert assert})
                       :operations {:n/op {:methods [{:signature signature :output output
                                                      :law :n/law}]}}))
        on-step [:n/m :law :n/law :params]
        on-method [:law :n/law :params]]
    (testing "the state of a machine that reaches 3, declared 0..1"
      (is (= (differs on-step :state :n/record :n/low-record)
             (refused (at-step {:state :n/low-record} [:<= [:get [:var :state] :n] 1])))))
    (testing "an input of 1, declared 5..5"
      (is (= (differs on-step :input :n/in :n/five)
             (refused (at-step {:input :n/five} [:= [:var :input] 5])))))
    (testing "an argument the signature takes from 0 to 3, declared 0..1"
      (is (= (differs on-method :input :n/state :n/low)
             (refused (named [:n/state] :n/state {:input :n/low} [:<= [:var :input] 1]))))
      (is (= (differs on-method :arg1 :n/state :n/low)
             (refused (named [:n/low :n/state] :n/state {:arg0 :n/low :arg1 :n/low}
                             [:<= [:var :arg1] 1]))))
      (is (= (differs on-method :output :n/state :n/low)
             (refused (named [:n/state] :n/state {:output :n/low} [:<= [:var :output] 1])))))
    (testing "an argument the method does not have"
      (is (= (differs on-method :arg1 nil :n/low)
             (refused (named [:n/state] :n/state {:arg1 :n/low} [:<= [:var :input] 3])))))
    (testing "the types of the uses, or none declared: accepted"
      (is (= [] (refused (at-step {:state :n/record :input :n/in} [:>= [:var :input] 0]))))
      (is (= [] (refused (named [:n/state] :n/low {:input :n/state :arg0 :n/state :output :n/low}
                                [:<= [:var :output] 1]))))
      (is (= [] (refused (named [:n/state] :n/state {} [:<= [:var :input] 3])))))))

(deftest a-theorem-covers-every-use-of-its-law
  ;; The law declares no type for what it reads, so the types of its uses are
  ;; what the kernel must quantify over: all of them, not the method's alone.
  (let [low [:map {:closed true} [:x [:int {:min 0 :max 1}]]]
        bounds (fn [spec]
                 (get-in (domain/compile-domain (assoc-in spec [:types :f/low] low))
                         [:laws :f/law :ansatz :bounds]))
        law {:kind :relation :params {} :assert [:<= (x :input) 1]}
        checked (assoc law :checked-on {:transition :f/set})
        method (fn [input] {:signature [input] :output :f/low :law :f/law})
        with (fn [law & operations]
               (assoc (spec {:f/law law})
                      :operations (into {} (map-indexed (fn [i methods]
                                                          [(keyword "f" (str "op" i))
                                                           {:methods (vec methods)}]))
                                        operations)))
        whole {[:input :x] {:min 0 :max 3}}]
    (testing "a transition that takes more than the operation"
      (is (= whole (bounds (with checked [(method :f/low)]))))
      (is (= whole (bounds (with (assoc checked :params {:state :f/state}) [(method :f/low)])))))
    (testing "an operation that takes more than the transition"
      (is (= whole (bounds (-> (with checked [(method :f/in)])
                               (assoc-in [:machines :f/m :transitions :f/set :input] :f/low))))))
    (testing "two operations, and two methods of one"
      (is (= whole (bounds (with law [(method :f/low)] [(method :f/in)]))))
      (is (= whole (bounds (with law [(method :f/low) (method :f/in)])))))
    (testing "a transition two machines declare over different inputs"
      (is (= whole
             (bounds (let [spec (with checked [(method :f/low)])
                           narrow (-> (get-in spec [:machines :f/m])
                                      (assoc-in [:transitions :f/set :input] :f/low))]
                       (assoc-in spec [:machines :f/n] narrow))))))
    (testing "one type at every use"
      (is (= {[:input :x] {:min 0 :max 1}}
             (bounds (with law [(method :f/low)]))
             (bounds (-> (with checked [(method :f/low)])
                         (assoc-in [:machines :f/m :transitions :f/set :input] :f/low))))))))

(deftest a-transition-of-another-state-type-is-refused-with-or-without-a-step-law
  ;; The transition fires at every state of the machine, 0..3, whatever type it
  ;; declares. A theorem over the type it declares would hold of 0..1 alone, and
  ;; one over the machine's says nothing of a transition that goes beyond it.
  (let [n [:get [:var :state] :n]
        steps (fn [machine-type step-type params]
                {:domain/id :f/v1
                 :types {:f/state [:map {:closed true} [:n [:int {:min 0 :max 3}]]]
                         :f/low [:map {:closed true} [:n [:int {:min 0 :max 1}]]]
                         :f/same :f/state
                         :f/in [:enum :go]}
                 :laws {:f/law {:kind :relation :params params :checked-on {:transition :f/inc}
                                :assert [:<= [:get [:var (or (ffirst params) :state)] :n] 1]}}
                 :machines {:f/m {:state machine-type :initial {:n 0} :invariants [] :liveness []
                                  :terminal [:= n 3]
                                  :transitions
                                  {:f/inc (cond-> {:id :f/inc :state step-type :input :f/in
                                                   :input-domain [:go]
                                                   :guard [:< n 3]
                                                   :updates {:n [:+ n 1]}}
                                            (= :f/low machine-type)
                                            (assoc :state-domain [{:n 0} {:n 1} {:n 2} {:n 3}]))}}}})
        with-invariant (fn [spec]
                         (-> spec
                             (assoc :laws {:f/law {:kind :invariant :params {} :assert [:<= n 1]}})
                             (assoc-in [:machines :f/m :invariants] [:f/law])))
        refused (fn [spec]
                  (mapv #(select-keys % [:subject :reason :law :transition :role :expected :declared])
                        (:errors (domain/check spec))))
        transition-differs (fn [machine-type step-type]
                             {:subject [:f/m :transition :f/inc :state]
                              :reason :transition-state-differs :transition :f/inc
                              :expected machine-type :declared step-type})
        law-differs (fn [machine-type step-type]
                      {:subject [:f/m :law :f/law :checked-on] :reason :transition-state-differs
                       :law :f/law :transition :f/inc
                       :role :state :expected machine-type :declared step-type})
        pairs [[:f/state :f/low] [:f/low :f/state] [:f/state :f/same]]]
    (doseq [[machine-type step-type] pairs
            params [{} {:state machine-type} {:s machine-type}]
            :let [spec (steps machine-type step-type params)]]
      (testing (pr-str machine-type step-type params)
        (is (= [(transition-differs machine-type step-type) (law-differs machine-type step-type)]
               (refused spec)))
        (is (= :transition-state-differs (certified spec)) "a reader no check ran before")))
    (testing "the type to declare is the machine's, never the transition's"
      (is (= [(transition-differs :f/state :f/low)
              (law-differs :f/state :f/low)
              {:subject [:f/m :law :f/law :params] :reason :law-param-type-differs :law :f/law
               :role :state :expected :f/state :declared :f/low}]
             (refused (steps :f/state :f/low {:state :f/low})))))
    (testing "without a law, and beside an invariant: refused at the transition"
      (doseq [[machine-type step-type] pairs
              :let [spec (steps machine-type step-type {})]
              unchecked [(dissoc spec :laws) (with-invariant spec)]]
        (is (= [(transition-differs machine-type step-type)] (refused unchecked)))
        (is (thrown? clojure.lang.ExceptionInfo (domain/compile-domain unchecked)))))
    (testing "one type for both: accepted, and the law is what it is"
      (is (= [] (refused (dissoc (steps :f/state :f/state {}) :laws))))
      (doseq [params [{} {:state :f/state} {:s :f/state}]]
        (is (= [{:subject [:f/m :law :f/law :checked-on] :reason :step-violates-law
                 :law :f/law :transition :f/inc}]
               (refused (steps :f/state :f/state params))))
        (is (= :f/law (certified (steps :f/state :f/state params))))))))

(deftest a-transition-of-an-unknown-state-type-is-refused
  (let [unknown (assoc-in (spec {}) [:machines :f/m :transitions :f/set :state] :f/stat)]
    (is (= [{:kind :machine :subject [:f/m :transition :f/set :state]
             :reason :unknown-type :type :f/stat}]
           (:errors (domain/check unknown))))
    (is (= [] (:errors (domain/check (spec {})))))))
