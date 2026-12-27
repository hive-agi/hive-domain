(ns hive-domain.relation-predicate-test
  "A relation law compiled on its own, outside any method: the law's expression
   decides whether the relation takes one input or the argument vector."
  (:require [hive-domain.core :as domain]
            [hive-domain.expr :as expr]
            #?(:clj  [clojure.test :refer [deftest is testing]]
               :cljs [cljs.test :refer-macros [deftest is testing]])))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def spec
  {:domain/id :relpred/v1
   :types {:relpred/device  [:map [:relpred.device/mode :keyword]]
           :relpred/command [:map [:relpred.command/kind :keyword]]
           :relpred/outcome [:map [:relpred.outcome/kind :keyword]]}
   :operations {}
   :laws
   {:relpred/observe-never-refuses
    {:kind :relation
     :params {:arg0 :relpred/device
              :arg1 :relpred/command
              :output :relpred/outcome}
     :when [:= [:get [:var :arg1] :relpred.command/kind] :observe]
     :assert [:not= [:get [:var :output] :relpred.outcome/kind] :refused]}
    :relpred/mode-is-echoed
    {:kind :relation
     :params {:input :relpred/device :output :relpred/outcome}
     :assert [:= [:get [:var :input] :relpred.device/mode]
              [:get [:var :output] :relpred.outcome/kind]]}
    :relpred/first-position-only
    {:kind :relation
     :params {:arg0 :relpred/device :output :relpred/outcome}
     :assert [:= [:get [:var :arg0] :relpred.device/mode]
              [:get [:var :output] :relpred.outcome/kind]]}
    :relpred/counts-its-arguments
    {:kind :relation
     :params {:output :relpred/outcome}
     :assert [:= 2 [:get [:var :args] 1]]}}
   :machines {}})

(def device  {:relpred.device/mode :idle})
(def observe {:relpred.command/kind :observe})
(def refused {:relpred.outcome/kind :refused})
(def served  {:relpred.outcome/kind :served})

(deftest a-two-argument-law-fails-on-a-violation
  (let [relation (domain/relation-predicate spec :relpred/observe-never-refuses)]
    (testing "the antecedent reads the second argument, so a refusal on
              observe is a violation, not a vacuous pass"
      (is (false? (relation [device observe] refused))))
    (is (true? (relation [device observe] served)))
    (testing "the antecedent still guards: another command may refuse"
      (is (true? (relation [device {:relpred.command/kind :reset}] refused))))))

(deftest a-positional-law-refuses-a-lone-input
  (let [relation (domain/relation-predicate spec :relpred/observe-never-refuses)
        refusal (try (relation observe refused)
                     (catch #?(:clj clojure.lang.ExceptionInfo
                               :cljs cljs.core/ExceptionInfo) e
                       (ex-data e)))]
    (is (= :hive-domain/relation-arity (:error refusal)))
    (is (= #{:arg1 :output} (:reads refusal)))
    (is (= observe (:input refusal)))))

(deftest a-single-argument-law-keeps-its-shape
  (testing ":input names the one argument"
    (let [relation (domain/relation-predicate spec :relpred/mode-is-echoed)]
      (is (true? (relation device {:relpred.outcome/kind :idle})))
      (is (false? (relation device served)))))
  (testing ":arg0 is that same argument, so it does not ask for a vector"
    (let [relation (domain/relation-predicate spec :relpred/first-position-only)]
      (is (true? (relation device {:relpred.outcome/kind :idle})))
      (is (false? (relation device served)))))
  (testing ":args is the vector itself"
    (let [relation (domain/relation-predicate spec :relpred/counts-its-arguments)]
      (is (true? (relation [1 2] served)))
      (is (false? (relation [1 3] served))))))

(deftest variables-in-reads-only-var-forms
  (is (= #{:arg1 :output}
         (expr/variables-in
          [:implies [:= [:get [:var :arg1] :kind] :observe]
           [:not= [:get [:var :output] :kind] :refused]])))
  (is (= #{} (expr/variables-in 42)))
  (testing "a literal is a value, whatever it looks like"
    (is (= #{:x} (expr/variables-in [:and [:var :x] [:literal [:var :y]]])))))
