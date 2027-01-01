(ns hive-domain.contracts-instrumented-test
  "The `m/=>` contracts of the compile path are checked, not only read. The
   fixture instruments every function schema of hive-domain.core and
   hive-domain.transition-build, and a breach throws. The tests then compile each
   example domain, validate its transitions and read its artifacts back."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [hive-domain.core :as domain]
            [hive-domain.examples.bazaar :as bazaar]
            [hive-domain.examples.caixa :as caixa]
            [hive-domain.examples.outbound :as outbound]
            [hive-domain.examples.todo :as todo]
            [hive-domain.transition-build :as build]
            [hive-domain.transition-test :as fixture]
            [malli.core :as m]
            [malli.instrument :as mi]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private instrumented-nses
  '[hive-domain.core hive-domain.transition-build])

(defn- breach!
  "Throw for a breach, naming the contract."
  [kind data]
  (throw (ex-info (str "Contract breach: " kind)
                  (assoc (select-keys data [:fn-name :ns]) ::breach kind))))

(defn- instrumented [f]
  (let [options {:filters [(apply mi/-filter-ns instrumented-nses)]
                 :scope #{:input :output}
                 :report breach!}]
    (mi/instrument! options)
    (try (f) (finally (mi/unstrument! options)))))

(use-fixtures :once instrumented)

(defn- value-of [spec] (if (fn? spec) (spec) spec))

(def ^:private examples
  "Example domains by name; bazaar has no transition."
  {"bazaar" (value-of bazaar/spec)
   "caixa" (value-of caixa/spec)
   "todo" (value-of todo/spec)
   "outbound" (value-of outbound/spec)})

(defn- breach-of [f]
  (try (f) nil (catch clojure.lang.ExceptionInfo e (::breach (ex-data e)))))

(deftest the-instrumentation-covers-the-compile-path
  (doseq [n instrumented-nses]
    (is (seq (get (m/function-schemas) n)) (str n " declares no contract")))
  (testing "a breach throws, on the input and on the output"
    (is (= ::m/invalid-input (breach-of #(#'domain/compile-context {} [:not-a-facet]))))
    (is (= ::m/invalid-output
           (breach-of #(#'domain/compile-section
                        (#'domain/compile-context {:sorts {}} [])
                        [:sorts (constantly {})]))))))

(deftest a-compile-context-holds-the-four-sections-and-no-other
  (let [ctx (#'domain/compile-context {} [])]
    (is (m/validate domain/CompileContext ctx))
    (is (m/validate domain/CompileContext (assoc-in ctx [:compiled :laws] {:a/b {}})))
    (is (not (m/validate domain/CompileContext (assoc-in ctx [:compiled :sorts] {}))))
    (is (not (m/validate domain/CompileContext (assoc ctx :misspelt true))))))

(deftest every-example-compiles-within-its-contracts
  (doseq [[example spec] examples]
    (is (= :compiled (get-in (domain/compile-domain spec) [:report :status])) example)))

(deftest a-refused-example-is-refused-by-validation-not-by-a-contract
  (let [refusal (try (domain/compile-domain (caixa/defective-spec)) nil
                     (catch clojure.lang.ExceptionInfo e (ex-data e)))]
    (is (= :hive-domain/invalid (:error refusal)))
    (is (nil? (::breach refusal)))))

(defn- transitions-of
  "`[machine-id transition]` of every transition of the validated `domain`."
  [domain]
  (for [[machine-id machine] (:machines domain)
        transition (vals (:transitions machine))]
    [machine-id transition]))

(deftest every-example-transition-is-judged-within-its-contracts
  (let [judged (for [[_ spec] examples
                     :let [domain (domain/validate! spec)]
                     [machine-id transition] (transitions-of domain)]
                 (build/validate-transition transition domain machine-id))]
    (is (seq judged) "the run is not vacuous")
    (is (every? (comp boolean? :valid?) judged))))

(deftest an-artifact-reads-back-within-its-contracts
  (let [machine-id :settlement/retry-machine
        text (build/artifact machine-id fixture/settlement-retry fixture/settlement-domain)]
    (is (= machine-id (get-in (build/read-artifact text fixture/settlement-domain)
                              [:model/provenance :machine/id])))))
