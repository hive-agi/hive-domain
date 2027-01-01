(ns hive-domain.mutate-helpers-test
  "Properties of the pure stages of mutant checking and stateful lowering:
   reading a checker's answer, backward reachability, and choosing a law's
   predicate."
  (:require [clojure.test :refer [deftest is]]
            [clojure.test.check.generators :as gen]
            [hive-domain.mutate]
            [hive-domain.stateful]
            [hive-test.trifecta :refer [deftrifecta]]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; Private stages bound as values so the trifecta facets can name them.
(def ^:private refuted? @#'hive-domain.mutate/refuted?)
(def ^:private backward-closure @#'hive-domain.mutate/backward-closure)
(def ^:private predecessor-index @#'hive-domain.mutate/predecessor-index)
(def ^:private temporal-goal? @#'hive-domain.stateful/temporal-goal?)
(def ^:private runtime-predicate @#'hive-domain.stateful/runtime-predicate)

(def ^:private gen-findings (gen/elements [nil [] [:finding]]))

(def ^:private gen-check-result
  (gen/let [left gen-findings
            violations gen-findings
            refuted (gen/elements [::absent true false])
            ok (gen/elements [::absent true false])]
    (cond-> {:left-domain left :invariant-violations violations}
      (not= ::absent refuted) (assoc :refuted? refuted)
      (not= ::absent ok) (assoc :ok? ok))))

(deftrifecta leaving-the-domain-always-refutes
  hive-domain.mutate-helpers-test/refuted?
  {:gen (gen/fmap #(assoc % :left-domain [:moved-out]) gen-check-result)
   :pred true?
   :num-tests 100})

(deftrifecta every-check-result-reads-as-a-boolean
  hive-domain.mutate-helpers-test/refuted?
  {:gen (gen/one-of [gen-check-result gen/boolean])
   :pred boolean?
   :num-tests 200})

(deftest every-reading-is-a-row-with-a-stable-id
  (is (= [:left-domain :says-refuted :has-findings :says-ok :boolean]
         (mapv :id @#'hive-domain.mutate/result-readings)))
  (is (every? #(= #{:id :holds? :refuted?} (set (keys %)))
              @#'hive-domain.mutate/result-readings)))

(deftest the-most-specific-reading-wins
  (is (true? (refuted? {:left-domain [:out] :refuted? false :ok? true})))
  (is (false? (refuted? {:refuted? false :invariant-violations [:finding]})))
  (is (true? (refuted? {:invariant-violations [:finding] :ok? true})))
  (is (true? (refuted? {:ok? false})))
  (is (false? (refuted? true))))

(deftest an-unreadable-check-result-is-refused
  (is (thrown-with-msg? clojure.lang.ExceptionInfo #"boolean or a check result"
                        (refuted? "ok"))))

(def ^:private gen-graph
  (gen/fmap (fn [pairs]
              (reduce (fn [edges [a b]] (update edges a (fnil conj []) [:c nil b]))
                      {} pairs))
            (gen/vector (gen/tuple (gen/choose 0 5) (gen/choose 0 5)) 0 12)))

(deftrifecta the-closure-contains-its-targets
  hive-domain.mutate-helpers-test/backward-closure
  {:apply? true
   :gen (gen/fmap (fn [edges] [(predecessor-index edges) #{0}]) gen-graph)
   :pred #(contains? % 0)
   :num-tests 100})

(deftest the-closure-follows-edges-backwards
  (let [edges {0 [[:c nil 1]] 1 [[:c nil 2]] 3 [[:c nil 3]]}]
    (is (= #{0 1 2} (backward-closure (predecessor-index edges) #{2})))))

(deftrifecta only-temporal-liveness-is-skipped
  hive-domain.mutate-helpers-test/temporal-goal?
  {:apply? true
   :gen (gen/tuple (gen/return :invariants)
                   (gen/elements [:leads-to :always-eventually :liveness :invariant nil]))
   :pred false?
   :num-tests 20})

(deftest a-plan-predicate-wins-over-the-compiled-one
  (let [plan-pred (constantly :plan)]
    (is (= plan-pred (runtime-predicate {:runtime {:predicate (constantly :law)}}
                                        {:predicate plan-pred})))
    (is (nil? (runtime-predicate {} nil)))))
