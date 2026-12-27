(ns hive-domain.examples-first-steps-test
  "The small examples a new reader meets first: `first-domain`,
   `state-machine`, `one-spec` and `evidence`. `readme-test` compares what they
   print with what the README shows; the `prove` run of `examples/box-office`
   is in `examples-box-office-prove-test` (directory test-recife)."
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.examples.evidence :as example-evidence]
            [hive-domain.examples.first-domain :as first-domain]
            [hive-domain.examples.one-spec :as one-spec]
            [hive-domain.examples.state-machine :as state-machine]
            [hive-domain.proto :as proto])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(deftest the-law-tells-two-functions-of-the-same-shape-apart
  (is (:valid? (domain/check first-domain/spec)))
  (is (= 30 (count first-domain/requests)))
  (testing "both functions answer the right shape for every request"
    (is (every? first-domain/right-shape? (map first-domain/sell first-domain/requests)))
    (is (every? first-domain/right-shape?
                (map first-domain/careless-sell first-domain/requests))))
  (testing "only one of them keeps the law"
    (is (empty? (first-domain/counterexamples first-domain/sell)))
    (is (= 15 (count (first-domain/counterexamples first-domain/careless-sell))))
    (is (= {:request {:free 0 :wanted 1} :answer {:free 0 :sold 1}}
           (first (first-domain/counterexamples first-domain/careless-sell))))))

(deftest a-machine-may-stop-only-where-it-says-so
  (is (:valid? (domain/check state-machine/spec)))
  (is (= [] (state-machine/dead-ends state-machine/spec)))
  (testing "a forgotten end is a dead end, and the domain is refused"
    (is (not (:valid? (domain/check state-machine/forgot-cancelled))))
    (is (= [{:status :cancelled}]
           (state-machine/dead-ends state-machine/forgot-cancelled))))
  (testing "without :terminal both ends are dead ends"
    (is (not (:valid? (domain/check state-machine/no-end))))
    (is (= #{{:status :cancelled} {:status :shipped}}
           (set (state-machine/dead-ends state-machine/no-end))))))

(defn- references
  "Every `$ref` in `document`."
  [document]
  (into #{}
        (comp (filter map-entry?) (filter #(= :$ref (key %))) (map val))
        (tree-seq coll? seq document)))

(deftest one-spec-gives-json-schema-and-openapi
  (let [compiled (domain/compile-domain one-spec/spec)
        document (one-spec/openapi compiled)
        schemas (get-in document [:components :schemas])]
    (is (= {:type "object"
            :properties {:free {:type "integer" :minimum 0 :maximum 5}
                         :sold {:type "integer" :minimum 0 :maximum 5}}
            :required [:free :sold]
            :additionalProperties false}
           (one-spec/json-schema compiled :tickets/answer)
           (get schemas "tickets.answer")))
    (testing "every reference in the document names a schema of the document"
      (is (= (set (map #(str "#/components/schemas/" %) (keys schemas)))
             (references document))))))

(defn- transpiled
  "The spec hive-domain reads from the `.proto` text `source`."
  [source]
  (let [dir (.toFile (Files/createTempDirectory "hive-domain-one-spec"
                                                (make-array FileAttribute 0)))]
    (spit (io/file dir "tickets.proto") source)
    (:domain (proto/transpile! {:project-dir (str dir)
                                :proto-paths ["." (.getCanonicalPath (io/file "proto"))]
                                :files ["tickets.proto"]
                                :namespace 'tickets.generated
                                :domain-id :tickets/v1
                                :tooling? false}))))

(deftest the-proto-text-reads-back-as-the-same-shapes
  (let [source (one-spec/proto (domain/compile-domain one-spec/spec))
        read-back (transpiled source)
        schema-of (fn [spec id] (get-in spec [:types id :schema]))]
    (is (= (schema-of one-spec/spec :tickets/request)
           (schema-of read-back :tickets.v1/sell-request)))
    (is (= (schema-of one-spec/spec :tickets/answer)
           (schema-of read-back :tickets.v1/sell-answer)))
    (is (= [:tickets.v1/sell] (keys (:operations read-back))))
    (testing "the law is not in the .proto, so it does not come back"
      (is (= {} (:laws read-back))))))

(deftest check-refuses-a-proto-number-used-twice
  (let [twice (assoc-in one-spec/spec [:types :tickets/answer :wire :proto :fields :sold] 1)]
    (is (= #{:duplicate-proto-field-number}
           (set (map :kind (:errors (domain/check twice))))))))

(deftest a-test-run-makes-a-law-tested-and-nothing-more
  (let [spec (example-evidence/box-office)
        run (example-evidence/run-test spec example-evidence/charge 7 100)
        status (fn [bundle law] (:status (example-evidence/strongest bundle law)))
        before (example-evidence/bundle-with spec {})
        after (example-evidence/bundle-with spec {example-evidence/law run})]
    (is (:valid? (domain/check spec)))
    (is (= {:seeds [7] :trials 100} run))
    (is (= :unproven (status before example-evidence/law)))
    (is (= :tested (status after example-evidence/law)))
    (is (= :unproven (status after :tickets/seats-add-up)))
    ;; doc/tutorial.md, Limits: `prove` is OK with an open law only beside another one
    (is (= :nothing-established (evidence/run-verdict before)))
    (is (= :verified (evidence/run-verdict after)))
    (testing "a function that breaks the law gives no run to record"
      (is (contains? (example-evidence/run-test spec (constantly {:total 0}) 7 100)
                     :broken-by)))))

(deftest a-law-may-require-evidence
  ;; examples/box-office/README.md says so.
  (let [verdict (fn [required tests]
                  (let [spec (assoc-in (example-evidence/box-office)
                                       [:laws example-evidence/law :assurance] required)]
                    (evidence/run-verdict spec (example-evidence/bundle-with spec tests))))
        run {example-evidence/law {:seeds [7] :trials 100}}]
    (is (= :below-assurance (verdict :tested {})))
    (is (= :verified (verdict :tested run)))
    (is (= :below-assurance (verdict :proven run)))))

(defn- counter
  "A machine that counts from 0 to `end`, one at a time, and says nowhere that it
   may stop. Its states are listed."
  [end]
  (let [n [:get [:var :state] :n]]
    {:domain/id :counter/v1
     :types {:counter/state [:map {:closed true} [:n [:int {:min 0 :max end}]]]
             :counter/nothing [:map {:closed true}]}
     :machines
     {:counter/counter
      {:state :counter/state
       :initial {:n 0}
       :state-domain (mapv (fn [value] {:n value}) (range (inc end)))
       :transitions
       {:counter/up {:id :counter/up :state :counter/state
                     :input :counter/nothing :input-domain [{}]
                     :guard [:< n end] :updates {:n [:+ n 1]}}}}}}))

(deftest the-limits-of-check-that-the-readme-names
  ;; When one of these fails, `check` became better: change doc/tutorial.md.
  (testing "an invariant that a reachable state breaks"
    (let [spec (-> (example-evidence/box-office)
                   (assoc-in [:laws :tickets/never-sold-out]
                             {:kind :invariant
                              :params {:state :tickets/hall}
                              :assert [:> [:get [:var :state] :free] 0]})
                   (update-in [:machines :tickets/box-office :invariants]
                              conj :tickets/never-sold-out))]
      (is (:valid? (domain/check spec)))))
  (testing "a law between input and output that reads a field that does not exist"
    (is (:valid? (domain/check (assoc-in first-domain/spec
                                         [:laws :tickets/seats-add-up :assert]
                                         [:= [:get [:var :output] :no-such-field] 0])))))
  (testing "a dead end after the first 10000 states"
    (let [spec (counter 10050)
          found (domain/check spec)]
      (is (:valid? found))
      (is (= :incomplete
             (get-in found [:undeclared-dead-ends :counter/counter :status])))
      (testing "a higher limit finds it"
        (let [further (domain/check spec {:exploration-limit 50000})]
          (is (not (:valid? further)))
          (is (= [{:n 10050}]
                 (get-in further [:undeclared-dead-ends :counter/counter :states]))))))))

(deftest what-the-reference-says-about-a-premise-that-never-holds
  ;; doc/reference.md, "A premise that never holds".
  (let [law :tickets/seats-add-up
        wanted [:get [:var :input] :wanted]
        with-premise (fn [premise] (assoc-in first-domain/spec [:laws law :when] premise))]
    (testing "false by its form: refused"
      (doseq [premise [nil false [:literal nil] [:literal false]]]
        (is (= [{:subject [:law law :when] :reason :premise-never-holds}]
               (map #(select-keys % [:subject :reason])
                    (:errors (domain/check (with-premise premise))))))))
    (testing "it holds at no value: named, and the law is not sent to the prover"
      (let [spec (with-premise [:> wanted 5])
            found (domain/check spec)]
        (is (:valid? found))
        (is (= [law] (:vacuous-premises found)))
        (is (= [] (:warnings found)))
        (is (= {:status :unsupported :refusal {:reason :vacuous-premise}}
               (select-keys (get-in (domain/compile-domain spec) [:laws law :ansatz])
                            [:status :refusal])))))
    (testing "not every value can be tried: named with the reason"
      (let [spec (assoc-in (with-premise [:> wanted 5])
                           [:types :tickets/request]
                           [:map {:closed true} [:free :int] [:wanted :int]])
            found (domain/check spec)]
        (is (:valid? found))
        (is (= :unbounded-integer (get-in found [:unknown-premises law :reason])))))
    (testing "a premise that can hold is not named"
      (is (not-any? #{:vacuous-premises :unknown-premises}
                    (keys (domain/check (with-premise [:> wanted 4]))))))))
