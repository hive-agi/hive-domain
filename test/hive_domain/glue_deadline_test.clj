(ns hive-domain.glue-deadline-test
  "Driver behaviours that no other test protects: every owner call settles an
   expired intent first, leaf faults are ambiguous, and errors name their key."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.glue.driver :as driver]
            [hive-domain.module :as module]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def fixture (module/describe "test/fixtures/glue/uci"))
(def spec (module/read-spec fixture))
(def table (get-in fixture [:config :glue]))
(def effects (keep #(when (not= :pure (:effect %)) (:effect %)) (:bindings table)))

(defn- runtime [clock leaf]
  {:clock clock :timeout-ns 10 :leaves (zipmap effects (repeat leaf))})

(defn- setup [start leaf & [options]]
  (let [now (atom start)
        {:keys [port runtime]} (driver/driver spec table (merge (runtime #(deref now) leaf) options))]
    (merge port runtime {:now now})))

(defn- problem [f]
  (try (f) nil (catch clojure.lang.ExceptionInfo e (ex-data e))))

(defn- outcomes [{:keys [journal]}] (mapv :outcome (journal)))

(def down {:phase :down :positioned false})
(def failed {:phase :failed :positioned false})

(deftest a-late-ack-without-a-tick-does-not-commit
  (let [callback (atom nil)
        {:keys [submit! dispatch! snapshot now] :as owner} (setup 0 (fn [_ done!] (reset! callback done!)))]
    (submit! 0 :uci/launch {})
    (dispatch!)
    (reset! now 10)
    (is (= :fenced-late (:outcome (@callback :ack))))
    (is (= [:reserved :dispatched :expired :fenced-late] (outcomes owner)))
    (is (= [failed true :expired]
           ((juxt :state :quarantined? (comp :outcome :last-settled)) (snapshot))))))

(deftest a-submission-settles-an-expired-intent-first
  (let [{:keys [submit! now] :as owner} (setup 0 (fn [_ _]))]
    (submit! 0 :uci/launch {})
    (reset! now 10)
    (is (= :quarantined (:reason (submit! 0 :uci/launch {}))))
    (is (= [:reserved :expired :refused] (outcomes owner)))))

(deftest a-deadline-past-the-largest-long-is-not-early
  (let [{:keys [submit! tick! now] :as owner} (setup Long/MAX_VALUE (fn [_ _]))]
    (submit! 0 :uci/launch {})
    (is (nil? (tick!)))
    (reset! now (unchecked-add Long/MAX_VALUE 9))
    (is (nil? (tick!)))
    (is (= [:reserved] (outcomes owner)))
    (reset! now (unchecked-add Long/MAX_VALUE 10))
    (is (= :expired (:outcome (tick!))))))

(deftest every-leaf-fault-is-ambiguous
  (doseq [fault [(AssertionError. "leaf") (NoClassDefFoundError. "leaf") (StackOverflowError.)
                 (ex-info "leaf" {}) (InterruptedException.)]]
    (testing (str (class fault))
      (let [{:keys [submit! dispatch! snapshot] :as owner} (setup 0 (fn [_ _] (throw fault)))]
        (submit! 0 :uci/launch {})
        ;; read the flag before clojure.test, whose counters may clear it
        (is (= [0 (instance? InterruptedException fault)] [(dispatch!) (Thread/interrupted)])
            "only an interrupt is passed on to the worker")
        (is (= [:reserved :dispatched :ambiguous] (outcomes owner)))
        (is (true? (:quarantined? (snapshot)))))))
  (testing "an error of the virtual machine is settled, then rethrown"
    (let [fault (OutOfMemoryError. "leaf")
          {:keys [submit! dispatch!] :as owner} (setup 0 (fn [_ _] (throw fault)))]
      (submit! 0 :uci/launch {})
      (is (identical? fault (try (dispatch!) (catch OutOfMemoryError e e))))
      (is (= [:reserved :dispatched :ambiguous] (outcomes owner))))))

(deftest a-returned-outcome-is-reported-by-name-and-settles-nothing
  (let [reports (atom []) callback (atom nil)
        {:keys [submit! dispatch! tick! snapshot now] :as owner}
        (setup 0 (fn [_ done!] (reset! callback done!) :ack) {:report #(swap! reports conj %)})]
    (submit! 0 :uci/launch {})
    (dispatch!)
    (is (= {:outcome :unreported :returned :ack :transition :uci/launch :effects [:engine/start]}
           (select-keys (peek @reports) [:outcome :returned :transition :effects])))
    (is (= [down {:intent-id 0 :transition :uci/launch}] ((juxt :state :in-flight) (snapshot))))
    (testing "the done! of an asynchronous leaf still counts"
      (is (= :ack (:outcome (@callback :ack))))
      (is (= [:reserved :dispatched :unreported :ack] (outcomes owner))))
    (testing "what was never settled is reported when it expires"
      (submit! 1 :uci/quit {})
      (dispatch!)
      (swap! now + 10)
      (tick!)
      (is (= [:unreported :unreported :expired] (mapv :outcome @reports)))))
  (testing "other return values are not a report"
    (doseq [value [nil true (range) (future nil) :sent]]
      (let [{:keys [submit! dispatch!] :as owner} (setup 0 (fn [_ _] value))]
        (submit! 0 :uci/launch {})
        (dispatch!)
        (is (= [:reserved :dispatched] (outcomes owner))))))
  (testing "a throwing report hook changes nothing"
    (let [{:keys [submit! dispatch!] :as owner}
          (setup 0 (fn [_ done!] (done! :failure)) {:report (fn [_] (throw (ex-info "report" {})))})]
      (submit! 0 :uci/launch {})
      (dispatch!)
      (is (= [:reserved :dispatched :failure] (outcomes owner))))))

(deftest the-port-shows-the-last-settled-effect
  (let [answer (atom :ack)
        {:keys [submit! observe! internal! dispatch! snapshot]} (setup 0 (fn [_ done!] (done! @answer)))
        settled #(:last-settled (snapshot))]
    (is (nil? (settled)))
    (submit! 0 :uci/launch {})
    (is (nil? (settled)) "reserved is not settled")
    (dispatch!)
    (is (= {:intent-id 0 :transition :uci/launch :outcome :ack :version 1} (settled)))
    (reset! answer :failure)
    (internal! 1 :uci/crash {})
    (dispatch!)
    (is (= {:intent-id 1 :transition :uci/crash :outcome :failure :version 2} (settled)))
    (testing "a failed release is not Down, so no second engine starts"
      (is (= failed (:state (snapshot))))
      (is (= :refused (:outcome (submit! 2 :uci/launch {})))))
    (testing "a pure step does not hide the failure"
      (is (= :ack (:outcome (internal! 2 :uci/transport-failed {}))))
      (is (= :refused (:outcome (observe! 3 :uci/ready {}))))
      (is (= :failure (:outcome (settled)))))))

(deftest construction-errors-name-the-key
  (let [ok (runtime (constantly 0) (fn [_ _]))]
    (is (map? (driver/driver spec table ok)))
    (doseq [[options key]
            [[(assoc ok :failure-paths {}) :failure-paths]
             [(assoc ok :timeout-ns 0) :timeout-ns]
             [(dissoc ok :timeout-ns) :timeout-ns]
             [(assoc ok :leaves []) :leaves]
             [(assoc ok :clock 5) :clock]
             [(assoc ok :report "log") :report]
             [(assoc ok :redact-refused :input) :redact-refused]
             ['runtime :runtime]]]
      (is (= [:bad-runtime key] ((juxt :reason :key) (problem #(driver/driver spec table options))))))
    (doseq [[leaves reason effect]
            [[(assoc (:leaves ok) :wire/go nil) :missing-leaf :wire/go]
             [(assoc (:leaves ok) :wire/go #'clojure.core/identity) :leaf-is-a-var :wire/go]
             [(assoc (:leaves ok) :wire/other (fn [_ _])) :extra-leaf :wire/other]]]
      (is (= [reason effect]
             ((juxt :reason :effect) (problem #(driver/driver spec table (assoc ok :leaves leaves)))))))))

(deftest a-runtime-route-says-where-routes-went
  (let [options (assoc (runtime (constantly 0) (fn [_ _])) :failure-paths {})
        message (try (driver/driver spec table options) (catch clojure.lang.ExceptionInfo e (ex-message e)))]
    (doseq [part [#":failure-paths" #":glue row" #":failure \{:transition" #"regenerate"]]
      (is (re-find part message)))))

(deftest committed-states-and-rows-carry-no-metadata
  (let [stamp {:hive/proof {:reached :proven}}
        tagged (update-in spec [:machines :uci/engine :initial] with-meta stamp)
        {:keys [port runtime]} (driver/driver tagged table (runtime (constantly 0) (fn [_ done!] (done! :ack))))]
    (is (nil? (meta (:state ((:snapshot port))))))
    ((:submit! port) 0 :uci/launch (with-meta {} stamp))
    ((:dispatch! runtime))
    (is (= 1 (:version ((:snapshot port)))))
    (is (nil? (meta (:state ((:snapshot port))))))
    (is (every? nil? (mapcat (juxt meta (comp meta :input)) ((:journal runtime)))))))

(deftest refused-input-can-be-redacted
  (let [secret {:password "hunter2"}
        refused-input (fn [options]
                        (let [{:keys [submit! journal]} (setup 0 (fn [_ _]) options)]
                          (submit! 0 :uci/launch secret)
                          (submit! 0 :uci/launch {})
                          (mapv :input (journal))))]
    (is (= [secret {}] (refused-input {})) "kept by default")
    (is (= [[:password] {}] (refused-input {:redact-refused (comp vec keys)}))
        "accepted input stays: replay needs it")
    (is (= [::driver/redacted {}]
           (refused-input {:redact-refused (fn [_] (throw (ex-info "no" {})))})))))

(deftest no-hook-and-no-input-throws-to-the-caller
  (let [answer (fn [input options]
                 (let [{:keys [submit! journal]} (setup 0 (fn [_ _]) options)
                       row (submit! 0 :uci/launch input)]
                   [(or (:reason row) (:outcome row)) (count (journal)) (:input row)]))
        nested #(nth (iterate vector :leaf) %)
        throwing (fn [fault] {:redact-refused (fn [_] (throw fault))})]
    (testing "a valid command is decided whatever the hook does"
      (doseq [fault [(ex-info "hook" {}) (AssertionError. "hook") (StackOverflowError.)]]
        (is (= [:reserved 1 {}] (answer {} (throwing fault))))
        (is (= [:refused 1 ::driver/redacted] (answer {:extra 1} (throwing fault))))))
    (testing "an interrupt inside the hook stays set on its thread"
      (is (= [[:reserved 1 {}] true] [(answer {} (throwing (InterruptedException.))) (Thread/interrupted)])))
    (testing "an error of the virtual machine is not hidden"
      (let [fault (OutOfMemoryError. "hook")]
        (is (identical? fault (try (answer {} (throwing fault)) (catch OutOfMemoryError e e))))))
    (testing "nesting has a fixed limit, whatever the size of the stack"
      (is (= [:refused 1 (nested 256)] (answer (nested 256) {})))
      (doseq [depth [257 1000 100000]]
        (is (= [:invalid-input 1 nil] (answer (nested depth) {})) (str depth)))
      (is (= [:refused 1 ::driver/redacted]
             (answer {:extra 1} {:redact-refused (fn [_] (nested 257))}))))
    (testing "a map that faults while it is read"
      (let [faulty (proxy [clojure.lang.APersistentMap] []
                     (seq [] (throw (AssertionError. "read")))
                     (iterator [] (throw (AssertionError. "read"))))]
        (is (= [:invalid-input 1 nil] (answer faulty {})))))))
