(ns hive-domain.refine-vars-test
  "A bundle counts for one tree under one typing of its variables. `:vars` says
   which, and a `:vars` that cannot be right is refused."
  (:require [clojure.edn :as edn]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.bootstrap :as boot]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.examples.refine :as rf]
            [hive-domain.proof :as proof]
            [hive-domain.refine.lower :as lower]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- v [x] [:var x])
(def ^:private ret (v :refine/ret))
(defn- up-to [n] {:schema [:int {:min 0 :max n}]})

(def ^:private spec
  {:domain/id :refine/vars :domain/version "1"
   :types {:t/low (up-to 1) :t/small (up-to 3) :t/wide (up-to 50) :t/flag {:schema :boolean}
           :t/any-int {:schema :int}
           :t/maybe {:schema [:maybe :boolean]} :t/none {:schema [:int {:min 3 :max 1}]}}
   :laws {} :machines {} :operations {}})

(def ^:private believer
  "A backend that proves what it is asked: no test here is about the kernel."
  {:prove #(assoc (select-keys % [:theorem :params :prop]) :status :proven)
   :verify (constantly true)})

(defn- bundle-of
  "The bundle of `triple` proven under `vars` and `contracts`, read back from
   its text."
  ([vars triple] (bundle-of vars triple nil))
  ([vars triple contracts]
   (let [normal (domain/normalize spec)
         obligations (rf/all-obligations (cond-> {:types (:types normal) :vars vars}
                                           contracts (assoc :contracts contracts))
                                         triple)]
     (edn/read-string
      (pr-str (evidence/bundle
               {:domain normal :machines {}
                :laws (update-vals obligations
                                   (constantly {:kind :refinement :params {} :assert true}))
                :proofs (update-vals obligations #(proof/attempt believer %))}
               {:module "refine-vars"}))))))

(defn- outcome
  "The statuses of the stamps of `triple` under `options`, or its refusal."
  [triple options]
  (try
    (->> (lower/expansion 'typed triple (merge {:domain spec} options))
         :stamps vals (map :status) set)
    (catch clojure.lang.ExceptionInfo e
      (dissoc (ex-data e) :error :stamps :spec-hash :bundle-hash :unsupported))))

(defn- stale [problem]
  {:reason :refine-lower/stamps-stale :problem problem})

(defn- copied [post]
  {:pre true :post post :frame #{:x} :result (v :x) :stmt [:assign {:x (v :a)}]})

(def ^:private vars {:a :t/small :x :t/small})

;; ------------------------------------------------------------- the bundle

(deftest a-bundle-counts-for-its-tree-and-its-types
  (let [triple (copied [:<= ret 3])
        bundle (bundle-of vars triple)]
    (is (= #{:proven} (outcome triple {:vars vars :bundle bundle})))
    (testing "without :vars it cannot be checked, and is refused by name"
      (is (= {:reason :refine-lower/vars-required}
             (outcome triple {:bundle bundle}))))
    (testing "a changed type"
      (is (= (stale :other-types)
             (dissoc (outcome (copied [:<= ret 3])
                              {:vars vars :bundle (bundle-of {:a :t/low :x :t/small} triple)})
                     :obligation)))
      (is (= (stale :other-statement)
             (dissoc (outcome (copied true) {:vars {:a :t/small :x :t/wide}
                                             :bundle (bundle-of {:a :t/low :x :t/wide}
                                                                (copied true))})
                     :obligation))
          "also where no condition reads the variable that changed"))
    (testing "a changed tree"
      (doseq [[label changed]
              {"another post" (copied [:<= ret 2])
               "another right side" (assoc triple :stmt [:assign {:x [:- 3 (v :a)]}])
               "another pre" (assoc triple :pre [:<= (v :a) 1])}]
        (is (= (stale :other-tree)
               (dissoc (outcome changed {:vars vars :bundle bundle}) :obligation))
            label)))))

(deftest a-changed-contract-is-a-changed-tree
  (let [contract (fn [by] {:params [] :pre true :frame #{:x} :effect {:x [:+ (v :x) by]}
                           :post [:= (v :x) [:+ (v (rf/old-var :x)) 1]]})
        triple {:pre true :post [:>= ret 1] :frame #{:x} :result (v :x)
                :stmt [:seq [:assign {:x (v :a)}] [:<= (v :x) 3] [:call :user/step {}]]}
        typed {:a :t/small :x :t/any-int}
        up {:user/step (contract 1)}
        bundle (bundle-of typed triple up)
        under (fn [contracts] (outcome triple {:vars typed :contracts contracts :bundle bundle}))]
    (is (= #{:proven} (under up)))
    (testing "the :effect alone, which only the condition of the operation reads"
      (is (= (assoc (stale :other-tree) :obligation :refine/op.user.step.effect)
             (under {:user/step (contract -1)}))))
    (testing "the :post"
      (is (= (stale :other-tree)
             (dissoc (under (assoc-in up [:user/step :post] true)) :obligation))))))

(deftest the-bootstrap-bundles-count-with-their-vars-alone
  (doseq [id (keys (boot/trees))
          :let [{:keys [triple] :as d} (boot/decision id)
                options (dissoc (boot/options d) :require-stamp :rules-proof)]]
    (testing (str id)
      (is (= #{:proven} (outcome triple options)))
      (is (= {:reason :refine-lower/vars-required} (outcome triple (dissoc options :vars)))))))

;; --------------------------------------------------------------- the :vars

(defn- refused-vars [data] (merge {:reason :refine-lower/vars-refused} data))

(deftest vars-that-cannot-be-right-are-refused
  (let [triple (copied true)]
    (doseq [[label given refusal]
            [["no map" [:a :x] {:problem :not-a-map}]
             ["a variable the tree does not have" (assoc vars :aa :t/small)
              {:problem :unknown-variable :vars #{:aa}}]
             ["a variable of the tree left out" (dissoc vars :a)
              {:problem :missing-variable :vars #{:a}}]
             ["a string for a variable" {"a" :t/small :x :t/small}
              {:problem :variable-not-a-keyword :variable "a"}]
             ["a type that is not there" (assoc vars :a :t/smal)
              {:problem :unknown-type :variable :a :type :t/smal}]
             ["a string for a type" (assoc vars :a "t/small")
              {:problem :unknown-type :variable :a :type "t/small"}]
             ["a type without a value" (assoc vars :x :t/none)
              {:problem :empty-type :variable :x :type :t/none}]]
            options [{:require-stamp :unproven} {:bundle (bundle-of vars triple)}]]
      (testing label
        (is (= (refused-vars refusal) (outcome triple (assoc options :vars given))))))
    (testing "a Malli form is a type too"
      (is (= #{:unproven} (outcome triple {:vars {:a :int :x :int} :require-stamp :unproven}))))
    (testing "every type is unknown without a :domain"
      (is (= :unknown-type (:problem (outcome triple {:vars vars :domain nil
                                                      :require-stamp :unproven})))))))

(deftest a-midpoint-over-a-type-without-a-value-proves-nothing
  (doseq [[label type read] [["the variable itself" :t/none (v :x)]
                             ["a field of it" [:map [:n :t/none]] [:get (v :x) :n]]]
          :let [never [:case [[:< (v :a) 0] [:assign {:x (v :x0)}]] [[:>= (v :a) 0] [:skip]]]
                triple {:pre true :post [:< ret 0] :frame #{:x :y} :result (v :y)
                        :stmt [:seq never [:>= read 0] [:assign {:y (v :a)}]]}
                typed {:a :t/small :y :t/small :x type :x0 type}]]
    (is (= (refused-vars {:problem :empty-type :variable :x :type type})
           (outcome triple {:vars typed :bundle (bundle-of typed triple)}))
        (str label ": the conditions are vacuous, and the function returns a"))))

(deftest vars-that-values-contradicts-are-refused
  (let [either [:or (v :x) (v :z)]
        triple {:pre true :post [:and [:implies either ret] [:implies ret either]]
                :frame #{:y} :result (v :y) :stmt [:assign {:y either}]}
        flags {:x :t/flag :y :t/flag :z :t/flag}
        values {:x [true false] :y [true false] :z [true false]}
        options {:vars flags :bundle (bundle-of flags triple)}]
    (is (= #{:proven} (outcome triple (assoc options :values values))))
    (doseq [odd [1 nil]]
      (is (= (refused-vars {:problem :value-outside-type :variable :x :type :t/flag :value odd})
             (outcome triple (assoc options :values (update values :x conj odd))))
          "the emitted `or` would return it"))
    (testing "as a function of one variable, and without a bundle"
      (is (= :value-outside-type
             (:problem (outcome triple {:vars flags :require-stamp :unproven
                                        :values (constantly [true false nil])})))))))

;; -------------------------------------------------------------- the stamps

(deftest every-stamp-names-the-types-it-was-made-under
  (let [triple (copied [:<= ret 3])
        stamps (fn [options] (:stamps (lower/expansion 'typed triple (merge {:domain spec} options))))]
    (is (= #{vars} (set (map :vars (vals (stamps {:vars vars :bundle (bundle-of vars triple)}))))))
    (is (not-any? :vars (vals (stamps {:require-stamp :unproven}))))))
