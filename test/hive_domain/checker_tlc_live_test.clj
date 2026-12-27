(ns hive-domain.checker-tlc-live-test
  "The `:tlc` checker over the REAL recife port and hive-recife.

   Two machines: the first stops its only step inside its type, so both
   invariants hold and the answer is `:holds`; the second lets the counter run
   one past what the invariant allows, so TLC refutes it and the answer is
   `:violated` for that law.

   The equivalence test runs `hive-domain.recife-port/check!` directly on the
   same artifact and compares the law its counterexample names with the one the
   port reports, so a port that reworded the run would not pass by agreeing with
   itself.

   Needs the `:recife-test` alias and a `classes/` directory. Without recife and
   hive-recife the tests say they measured nothing; see doc/reference.md."
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.checker :as checker]
            [hive-domain.checker.tlc]
            [hive-domain.core :as domain]
            [hive-domain.emit.component-names :as names]
            [hive-domain.recife-port :as recife-port]
            [hive-domain.tools :as tools]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private classes (io/file "classes"))

(defn- present? []
  (some? (tools/resolve-ports {:check 'hive-recife.core/check!
                               :run-model 'recife.core/run-model})))

(defn- skip [what]
  (println "SKIP: recife and hive-recife are not on the classpath (alias :recife-test),"
           "or classes/ is missing;" what "was not measured"))

(defn- spec
  "One machine under ids in `run`, its counter stopping at `ceiling` and its
   `at-most` invariant allowing `allowed`. With `ceiling` above `allowed` the
   refutation is reachable inside the state type, which is where TLC can see
   it.

   The state field is namespaced, as recife requires of every initial-state
   key, and the counter at `ceiling` is `:terminal`, so the last state is a
   declared stop and not a deadlock."
  [run allowed ceiling]
  (let [id #(keyword run %)
        done [:get [:var :state] (id "done")]]
    {:domain/id (id "v1")
     :domain/version "0.1.0"
     :types {(id "state") {:schema [:map {:closed true}
                                   [(id "done") [:int {:min 0 :max ceiling}]]]}
             (id "no-input") {:schema [:map {:closed true}]}}
     :operations {}
     :laws {(id "at-most") {:kind :invariant :params {:state (id "state")}
                            :assert [:<= done allowed] :targets #{:recife}}
            (id "non-negative") {:kind :invariant :params {:state (id "state")}
                                 :assert [:>= done 0] :targets #{:recife}}}
     :machines {(id "machine")
                {:state (id "state")
                 :initial {(id "done") 0}
                 :terminal [:= done ceiling]
                 :commands {}
                 :invariants [(id "at-most") (id "non-negative")]
                 :liveness []
                 :transitions {(id "finish")
                               {:id (id "finish") :state (id "state")
                                :input (id "no-input") :input-domain [{}]
                                :guard [:<= done (dec ceiling)]
                                :updates {(id "done") [:+ done 1]}}}}}}))

(defn- artifact [run allowed ceiling]
  (domain/compile-domain (spec run allowed ceiling) {:facets [:recife]}))

(defn- component-table
  "Identifier -> law id of `artifact`'s machine, keyed as the reported
   counterexample name resolves (`hive-domain.prove/attribution` keys it the
   same: munge the component name, look it up)."
  [artifact machine]
  (into {}
        (map (fn [[component law]] [(names/identifier component) law]))
        (:component->law
         (names/table (names/plan-law-ids
                       (get-in artifact [:machines machine :recife :plan]))))))

(defn- reported-laws
  "The law ids a ModelCheckResult's counterexample names, resolved through
   `table`."
  [table result]
  (into #{} (keep #(get table (names/identifier (name %))))
        [(get-in result [:details :trace-info :violation :name])]))

(deftest ^:integration the-checker-holds-a-sound-machine
  (if-not (present?)
    (skip "the sound machine")
    (let [run (str "tlcok" (System/nanoTime))
          machine (keyword run "machine")
          answer (checker/check-machine-with {:checker :tlc
                                              :machine (artifact run 2 2)
                                              :machine-id machine
                                              :class-dir classes})]
      (testing "both invariants hold, and the run is a pass"
        (is (= [:holds :holds] (mapv :verdict (:results answer))))
        (is (= :holds (:verdict answer)))
        (is (true? (:ok? answer))))
      (testing "the detail counts the states it enumerated"
        (is (re-find #"distinct state" (:detail answer))))
      (testing "liveness is declared and no certificate is claimed"
        (is (true? (:liveness? (:strength answer))))
        (is (false? (:certificate? (:strength answer))))))))

(deftest ^:integration the-false-law-is-violated
  (if-not (present?)
    (skip "the false law under :tlc")
    (let [run (str "tlcbad" (System/nanoTime))
          machine (keyword run "machine")
          law (keyword run "at-most")
          answer (checker/check-machine-with {:checker :tlc :machine (artifact run 1 3)
                                              :machine-id machine
                                              :properties [law]
                                              :class-dir classes})]
      (testing "the violated property is :violated, and the answer is not ok"
        (is (= [{:id law :verdict :violated}]
               (map #(dissoc % :detail) (:results answer))))
        (is (= :violated (:verdict answer)))
        (is (false? (:ok? answer))))
      (testing "the detail names the counterexample"
        (is (re-find #"refuted" (:detail answer)))))))

(deftest ^:integration the-port-refutes-what-the-recife-path-refutes
  (if-not (present?)
    (skip "the recife equivalence")
    (let [run (str "tlceq" (System/nanoTime))
          machine (keyword run "machine")
          law (keyword run "at-most")
          artifact (artifact run 1 3)
          table (component-table artifact machine)
          fns (tools/resolve-ports {:check 'hive-recife.core/check!
                                    :run-model 'recife.core/run-model})
          direct (recife-port/check! (assoc fns :class-dir classes) artifact machine)
          by-path (reported-laws table direct)
          port (checker/check-machine-with {:checker :tlc :machine artifact
                                            :machine-id machine
                                            :class-dir classes})
          by-port (into #{} (keep (fn [{:keys [id verdict]}]
                                    (when (= :violated verdict) id))
                                  (:results port)))]
      (testing "the direct run refutes the false law"
        (is (= :fail (:status direct)))
        (is (= #{law} by-path) (pr-str by-path)))
      (testing "the port refutes exactly the same law"
        (is (= by-path by-port)))
      (testing "the port files the other law as not reached, never as holding"
        (is (= :not-proven
               (:verdict (first (remove (comp #{law} :id) (:results port))))))))))
