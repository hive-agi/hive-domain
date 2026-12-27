(ns hive-domain.examples-outbound-recife-test
  "The outbound machine model-checked through the recife port. No transition of
   outbound declares :fairness, so it runs the single explorer process. Run
   from a warm :test:test-tla:recife-test REPL started after `mkdir -p classes`."
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is]]
            [hive-domain.core :as domain]
            [hive-domain.deadlock :as deadlock]
            [hive-domain.examples.outbound :as outbound]
            [hive-domain.recife-port :as recife-port]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private machine-id :outbound/message)

(deftest ^:integration a-machine-without-fairness-checks-to-ok
  (let [artifact (domain/compile-domain outbound/spec)
        plan (get-in artifact [:machines machine-id :recife :plan])
        reachable (deadlock/reachable plan 100000)
        result ((recife-port/port (io/file "classes")) artifact machine-id)]
    (is (not-any? #(contains? % :fairness) (vals (:transitions plan)))
        "outbound declares no fairness, so this is the explorer path")
    (is (:complete? reachable))
    (is (= :ok (:status result)) (pr-str (dissoc result :details)))
    (is (= (count (:states reachable)) (get-in result [:details :distinct-states])))))
