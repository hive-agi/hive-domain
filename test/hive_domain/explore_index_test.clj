(ns hive-domain.explore-index-test
  "The dead-end exploration and the domain-exit row decide membership through
   the domain index, and answer exactly what the scan answered. A compiled
   predicate validates its expression once, when it is compiled."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.deadlock :as deadlock]
            [hive-domain.domain-index-test]
            [hive-domain.examples.caixa :as caixa]
            [hive-domain.examples.outbound :as outbound]
            [hive-domain.examples.parcela :as parcela]
            [hive-domain.expr :as expr]
            [hive-domain.transition :as transition]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- spec-value [spec] (if (fn? spec) (spec) spec))

(defmacro ^:private scanning
  "`body` with every exploration index empty, so each membership question
   falls back to the scan of the domain vector: the answer before the index."
  [& body]
  `(with-redefs [deadlock/domain-indexes (constantly {})] ~@body))

(def ^:private specs
  [[:caixa caixa/spec] [:caixa-defective caixa/defective-spec]
   [:parcela parcela/spec] [:parcela-defective parcela/defective-spec]
   [:outbound outbound/spec] [:outbound-defective outbound/defective-spec]])

(deftest the-indexed-check-gives-the-scanning-report
  ;; domain/check holds every dead-end and domain-exit row: same report,
  ;; valid or refused, with the index as without it
  (doseq [[label spec] specs
          :let [spec (spec-value spec)]]
    (is (= (scanning (domain/check spec)) (domain/check spec)) (pr-str label))))

(def ^:private grid
  "A 1600-state machine, every transition carrying the whole grid as domain."
  (delay (@#'hive-domain.domain-index-test/grid-machine 40 8 identity)))

(deftest the-indexed-exploration-gives-the-scanning-states
  (let [machine @grid]
    (is (= 1600 (count (:states (deadlock/reachable machine)))))
    (is (= (scanning (deadlock/reachable machine)) (deadlock/reachable machine)))
    (is (= (scanning (deadlock/undeclared-dead-ends machine))
           (deadlock/undeclared-dead-ends machine)))
    (testing "a bound short of the machine stops at the same state"
      (is (= (scanning (deadlock/dead-ends machine 100)) (deadlock/dead-ends machine 100))))
    (testing "a machine with a dead end finds it either way"
      (let [stuck (update-in machine [:transitions :grid/east :guard]
                             (fn [guard] [:and guard [:< [:get [:var :state] :y] 39]]))
            stuck (reduce #(assoc-in %1 [:transitions %2 :guard] false) stuck
                          [:grid/west :grid/south])]
        (is (seq (:states (deadlock/dead-ends stuck))))
        (is (= (scanning (deadlock/dead-ends stuck)) (deadlock/dead-ends stuck)))))))

(defn- membership-questions
  "[scans lookups]: the membership questions `f` asks of transition domains,
   split by whether an index answered them."
  [f]
  (let [member? @#'transition/member?
        scans (atom 0) lookups (atom 0)]
    (with-redefs [transition/member? (fn [declaration index role value]
                                       (swap! (if index lookups scans) inc)
                                       (member? declaration index role value))]
      (f))
    [@scans @lookups]))

(deftest check-explores-by-lookup-never-by-scan
  (testing "outbound: every membership question of check is a lookup"
    (let [[scans lookups] (membership-questions #(domain/check (spec-value outbound/spec)))]
      (is (zero? scans) (str scans " membership questions scanned a domain vector"))
      (is (pos? lookups))))
  (testing "the grid: reachable and dead-ends scan nothing"
    (is (zero? (first (membership-questions #(deadlock/undeclared-dead-ends @grid)))))
    (is (zero? (first (membership-questions #(deadlock/reachable @grid))))))
  (testing "the counter sees a scan: the scanning arity is counted"
    (is (pos? (first (membership-questions
                      #(scanning (deadlock/reachable @grid 50))))))))

(def ^:private deep
  [:implies [:and [:= [:get [:var :input] :mode] :exigir]
             [:in [:get [:var :input] :class] #{:a :b}]
             [:not [:get [:var :input] :admin]]]
   [:or [:= [:get [:var :output] :verdict] :refuse]
    [:and [:= [:get [:var :output] :verdict] :allow]
     [:= [:get [:var :output] :access] [:if [:get [:var :input] :outside] :code :net]]]]])

(def ^:private environments
  [{:input {:mode :exigir :class :a :admin false :outside true}
    :output {:verdict :allow :access :code}}
   {:input {:mode :exigir :class :a :admin false :outside true}
    :output {:verdict :allow :access :net}}
   {:input {:mode :livre :class :c :admin true :outside false} :output {:verdict :refuse}}
   {:input {:mode :exigir :class :b :admin false}}
   {}])

(defn- validations
  "How many times `f` asks `expr/expression?`."
  [f]
  (let [expression? expr/expression? n (atom 0)]
    (with-redefs [expr/expression? (fn [e] (swap! n inc) (expression? e))]
      (f))
    @n))

(deftest a-compiled-predicate-validates-once-at-compile-time
  (let [predicate (expr/compile-predicate deep)]
    (is (zero? (validations #(doseq [environment environments] (predicate environment))))
        "a call of the compiled predicate walks the expression again")
    (is (= (map #(expr/holds? deep %) environments) (map predicate environments)))
    ;; the last environment binds no variable: a fault, read as false
    (is (= [true false true false false] (map predicate environments))))
  (testing "holds? and evaluate still validate, once per call"
    (is (= 1 (validations #(expr/holds? deep (first environments)))))
    (is (= 1 (validations #(expr/evaluate deep (first environments))))))
  (testing "a malformed subexpression deep in the tree is still refused"
    (let [malformed (assoc-in deep [2 2 2] [:no-such-operator 1])]
      (is (thrown? clojure.lang.ExceptionInfo (expr/compile-predicate malformed)))
      (is (thrown? clojure.lang.ExceptionInfo (expr/holds? malformed (first environments))))
      (is (thrown? clojure.lang.ExceptionInfo (expr/evaluate malformed (first environments)))))))

(deftest a-lowering-validates-each-guard-and-update-once
  (testing "expr/compile-expression: validated when compiled, not when called"
    (let [compiled (expr/compile-expression [:+ [:get [:var :state] :n] 1])]
      (is (zero? (validations #(compiled {:state {:n 1}}))))
      (is (= 2 (compiled {:state {:n 1}})))
      (is (expr/fault? (compiled {})) "a fault stays a fault, never false")
      (is (thrown? clojure.lang.ExceptionInfo (expr/compile-expression [:no-such-operator 1])))))
  (testing "1600 states: 4 guards and 12 updates, each asked once"
    (is (= 16 (validations #(deadlock/reachable @grid)))))
  (testing "domain-exits asks its one guard and three updates once"
    (is (= 4 (validations #(doall (transition/domain-exits
                                   (get-in @grid [:transitions :grid/east]))))))))

(deftest another-expression-never-runs-as-the-one-the-index-was-built-from
  (let [n [:get [:var :state] :n]
        original {:id :probe/t :state-domain [{:n 0} {:n 1} {:n 2}] :input-domain [:go]
                  :guard [:< n 1] :updates {:n [:+ n 1]}}
        index (transition/domain-index original)]
    (is (false? (transition/enabled? original index {:n 1} :go)))
    (testing "a guard mutant asked with the index of the original has its own guard"
      (is (true? (transition/enabled? (assoc original :guard true) index {:n 1} :go))))
    (testing "and its own updates"
      (is (= {:n 2} (transition/step (assoc original :updates {:n [:+ n 2]}) index {:n 0} :go))))
    (testing "a malformed mutant is refused as its own expression"
      (is (thrown? clojure.lang.ExceptionInfo
                   (transition/enabled? (assoc original :guard [:no-such-operator 1])
                                        index {:n 0} :go)))
      (is (thrown? clojure.lang.ExceptionInfo
                   (transition/step (assoc original :updates {:n [:no-such-operator 1]})
                                    index {:n 0} :go))))))
