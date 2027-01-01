(ns hive-domain.expr-reading-test
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.expr.reading :as reading]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- same? [a b]
  (= (reading/as-read a) (reading/as-read b)))

(deftest equal-values-of-other-types-do-not-read-the-same
  (doseq [[a b] [['(:= 1 2) [:= 1 2]]
                 [1 1N] [1 (int 1)] [0.5 (float 0.5)] [1.0M 1.00M] [0.0 -0.0]
                 [#{1 2} (sorted-set 1 2)] [{:a 1} (sorted-map :a 1)]
                 [(sorted-set 1 2) (sorted-set-by > 1 2)]
                 [false (Boolean. "false")]]]
    (testing (pr-str a b)
      (is (same? a a))
      (is (not (same? a b)))
      (testing "at any depth"
        (doseq [within [vector list hash-set #(hash-map :k %) #(hash-map % :v) #(vector {:k [%]})]]
          (is (same? (within a) (within a)))
          (is (not (same? (within a) (within b)))))))))

(deftest print-settings-and-metadata-are-not-read
  (binding [*print-length* 1 *print-level* 1 *print-meta* true]
    (is (not (same? [1 [2 3]] [1 [2 4]])))
    (is (same? (with-meta [1] {:type :a}) [1]))
    (is (not (same? (with-meta [1] {:type :a}) (with-meta '(1) {:type :a}))))))

(deftest texts-that-print-alike-are-not-one-value
  (is (not (same? (symbol "a b") '[a b])))
  (is (not (same? [(symbol "a b")] '[a b])))
  (is (not (same? (keyword "a :b") :a))))

(deftest a-value-of-an-unknown-kind-reads-like-no-other
  (doseq [x [(Object.) #"a" ##NaN]]
    (is (not (same? x x)))))
