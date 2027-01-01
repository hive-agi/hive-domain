(ns hive-domain.glue-host-test
  "The generated host: transition functions by direction, buffered observations,
   and the two loops."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.emit.glue :as emit]
            [hive-domain.glue :as glue]
            [hive-domain.glue.host :as host]
            [hive-domain.glue.journal :as journal]
            [hive-domain.module :as module]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def fixture (module/describe "test/fixtures/glue/uci"))
(def spec (module/read-spec fixture))
(def table (get-in fixture [:config :glue]))
(load-file (str (module/spec-file fixture)))

(defn- uci [sym & args] (apply (ns-resolve 'example.uci sym) args))
(defn- problem [f]
  (try (f) nil (catch clojure.lang.ExceptionInfo e (ex-data e))))

(defn- config [leaf & [options]]
  (merge (update (uci 'host-config) :leaves update-vals (constantly leaf)) {:timeout-ns 10} options))

(defn- opened
  "A host without threads, on a clock the test moves."
  [leaf & [options]]
  (let [now (atom 0)]
    (assoc (host/open (ns-resolve 'example.uci 'driver) (config leaf (merge {:clock #(deref now)} options)))
           :now now)))

(defn- snapshot [host] ((get-in host [:port :snapshot])))
(defn- step! [host] ((get-in host [:runtime :step!])))
(defn- rows [host] ((get-in host [:runtime :journal])))
(defn- accepted? [host] (:ok (journal/check spec table (rows host))))

(deftest the-skeleton-names-every-leaf-and-cannot-run-unfilled
  (is (= {:timeout-ns nil
          :leaves {:engine/release nil :engine/reply nil :engine/start nil :wire/go nil
                   :wire/position nil :wire/quit nil :wire/stop nil}}
         (uci 'host-config)))
  (is (= [:bad-runtime :timeout-ns] ((juxt :reason :key) (problem #(uci 'host (uci 'host-config))))))
  (is (= [:missing-leaf :engine/reply]
         ((juxt :reason :effect) (problem #(uci 'host (assoc (uci 'host-config) :timeout-ns 10))))))
  (doseq [[key value] [[:tick-ms 0] [:buffer-limit -1] [:buffer-limit "many"] [:failure-paths {}] [:leaves nil]]]
    (is (= [:bad-runtime key]
           ((juxt :reason :key) (problem #(uci 'host (config (fn [_ _]) {key value}))))))))

(deftest one-function-per-transition-picks-the-entry-by-direction
  (let [functions (into #{} (comp (map name) (filter #(re-find #"!$" %))) (keys (ns-publics 'example.uci)))]
    (is (= #{"request-launch!" "request-set-position!" "request-go!" "request-stop!" "request-quit!"
             "observe-ready!" "observe-best-move!" "internal-crash!" "internal-transport-failed!"}
           functions)))
  (let [h (opened (fn [_ done!] (done! :ack)))]
    (is (= [:reserved :command 0] ((juxt :outcome :direction :base-version) (uci 'request-launch! h {}))))
    (step! h)
    (is (= [:ack :observation 1] ((juxt :outcome :direction :base-version) (uci 'observe-ready! h {}))))
    (testing "a command may insist on the version its caller decided on"
      (is (= :stale-version (:reason (uci 'request-quit! h {} 1))))
      (is (= :reserved (:outcome (uci 'request-quit! h {} 2)))))
    (testing "only commands need the port alone"
      (is (= :busy (:reason (uci 'request-quit! (select-keys h [:port]) {}))))
      (is (= #{:description :request! :snapshot} (set (keys (:port h))))))
    (is (accepted? h))))

(deftest names-that-would-collide-are-refused
  (let [row {:direction :command :effect :pure :input :a/in :output :a/out}]
    (is (= {:reason :same-function-name :transitions [:a/go :b/go]}
           (select-keys (problem #(emit/host-source {:machine :a/m :transitions (sorted-map :a/go row :b/go row)}))
                        [:reason :transitions])))
    (is (string? (emit/host-source {:machine :a/m
                                    :transitions (sorted-map :a/go row :b/go (assoc row :direction :internal))})))))

(deftest observations-during-an-effect-are-kept-in-order
  (let [callback (atom nil) reports (atom [])
        h (opened (fn [_ done!] (reset! callback done!)) {:report #(swap! reports conj %)})]
    (uci 'request-launch! h {})
    (step! h)
    (testing "the engine answers Ready before the Launch write is acknowledged"
      (is (= {:outcome :buffered :transition :uci/ready} (uci 'observe-ready! h {})))
      (is (= {:outcome :buffered :transition :uci/crash} (uci 'internal-crash! h {})))
      (is (= [:down 2] ((juxt (comp :phase :state) :buffered) (snapshot h)))))
    (testing "a command is refused, not queued"
      (is (= :busy (:reason (uci 'request-quit! h {})))))
    (@callback :ack)
    (step! h)
    (is (= [[:uci/ready :ack] [:uci/crash :reserved] [:uci/crash :dispatched]]
           (mapv (juxt :transition :outcome) (take-last 3 (rows h)))))
    (is (= [:idle 0] ((juxt (comp :phase :state) :buffered) (snapshot h))))
    (is (= [] @reports))
    (is (accepted? h))))

(deftest a-new-observation-cannot-overtake-a-buffered-one
  (let [callback (atom nil)
        h (opened (fn [_ done!] (reset! callback done!)))]
    (uci 'request-launch! h {})
    (step! h)
    (uci 'observe-ready! h {})
    (@callback :ack)
    ;; settled, but no worker has run: the next call delivers Ready first
    (is (= :reserved (:outcome (uci 'internal-crash! h {}))))
    (is (= [:uci/ready :uci/crash] (mapv :transition (take-last 2 (rows h)))))
    (testing "a command is decided after them too"
      (step! h)
      (@callback :ack)
      (uci 'request-launch! h {})
      (step! h)
      (uci 'observe-ready! h {})
      (@callback :ack)
      (is (= :reserved (:outcome (uci 'request-set-position! h {})))))
    (is (accepted? h))))

(deftest a-command-cannot-overtake-when-the-effect-settles-meanwhile
  ;; The leaf answers right after the n-th look at the driver's snapshot.
  (doseq [n [1 2 3]]
    (testing (str "settled after look " n)
      (let [callback (atom nil) looks (atom nil)
            looked (fn [look]
                     (fn []
                       (let [seen (look)]
                         (when (and @looks (zero? (swap! looks dec)))
                           (@callback :ack))
                         seen)))
            make (fn [runtime]
                   (update-in (uci 'driver runtime) [:port :snapshot] looked))
            h (host/open make (config (fn [_ done!] (reset! callback done!)) {:clock (constantly 0)}))]
        (uci 'request-launch! h {})
        (step! h)
        (uci 'observe-ready! h {})
        (reset! looks n)
        (let [row (uci 'request-set-position! h {})]
          (is (contains? #{:reserved :busy} (or (:reason row) (:outcome row))) (pr-str row)))
        (is (accepted? h))))))

(deftest a-guessed-version-cannot-overtake-either
  ;; Version 1 is what the effect in flight will bring; Ready waits for it too.
  (doseq [n [1 2 3 4]]
    (testing (str "settled after look " n)
      (let [callback (atom nil) looks (atom nil)
            looked (fn [look]
                     (fn []
                       (let [seen (look)]
                         (when (and @looks (zero? (swap! looks dec)))
                           (@callback :ack))
                         seen)))
            make (fn [runtime]
                   (update-in (uci 'driver runtime) [:port :snapshot] looked))
            h (host/open make (config (fn [_ done!] (reset! callback done!)) {:clock (constantly 0)}))]
        (uci 'request-launch! h {})
        (step! h)
        (uci 'observe-ready! h {})
        (reset! looks n)
        (is (= [:refused :stale-version] ((juxt :outcome :reason) (uci 'request-quit! h {} 1))))
        (is (accepted? h))))))

(deftest what-the-buffer-cannot-deliver-is-reported
  (let [reports (atom [])
        h (opened (fn [_ _]) {:report #(swap! reports conj %) :buffer-limit 1})]
    (uci 'request-launch! h {})
    (step! h)
    (uci 'observe-ready! h {})
    (is (= {:outcome :refused :reason :buffer-full :transition :uci/crash} (uci 'internal-crash! h {})))
    (reset! (:now h) 10)
    ((get-in h [:runtime :tick!]))
    (step! h)
    (is (= [[:refused :buffer-full] [:expired nil] [:refused :quarantined]]
           (mapv (juxt :outcome :reason) @reports)))
    (is (= [{:phase :failed :positioned false} true 0]
           ((juxt :state :quarantined? :buffered) (snapshot h))))
    (is (accepted? h))))

(deftest without-a-report-hook-trouble-is-printed-by-name
  (let [err (java.io.StringWriter.)]
    (binding [*err* err]
      (let [h (opened (fn [_ _] :ack) {:buffer-limit 0})]
        (uci 'request-launch! h {})
        (step! h)
        (testing "a leaf that returned :ack and never called done!"
          (is (re-find #":unreported.*:uci/launch.*:engine/start" (str err))))
        (testing "what the host itself refuses, without the input"
          (uci 'observe-ready! h {:password "hunter2"})
          (is (re-find #":buffer-full.*:uci/ready" (str err)))
          (is (not (re-find #"hunter2" (str err)))))))))

(defn- eventually [f]
  (loop [n 500] (or (f) (when (pos? n) (Thread/sleep 10) (recur (dec n))))))

(deftest the-loops-run-worker-and-tick
  (let [reports (atom []) stuck (promise)
        h (uci 'host (config (fn [{[effect] :effects} done!]
                               (if (= :wire/quit effect) (deref stuck 10000 nil) (done! :ack)))
                             {:timeout-ns 300000000 :tick-ms 5 :report #(swap! reports conj %)}))]
    (try
      (is (= :reserved (:outcome (uci 'request-launch! h {}))))
      (is (eventually #(= :ack (get-in (snapshot h) [:last-settled :outcome]))))
      (is (= :ack (:outcome (uci 'observe-ready! h {}))))
      (testing "a leaf that stalls the worker does not stall the deadline"
        (uci 'request-quit! h {})
        (is (eventually #(:quarantined? (snapshot h))))
        (is (= [:expired] (mapv :outcome @reports))))
      (finally (deliver stuck true)))
    (is (= [] ((get-in h [:runtime :stop!]))))
    (is (= :host-stopped (:reason (uci 'request-launch! h {}))))
    (is (accepted? h))))

(deftest stopping-returns-what-was-never-delivered-and-still-expires
  (let [h (uci 'host (config (fn [_ _]) {:timeout-ns 50000000 :tick-ms 5}))]
    (uci 'request-launch! h {})
    (is (= :buffered (:outcome (uci 'observe-ready! h {}))))
    (is (= [{:direction :observation :transition :uci/ready :input {}}] ((get-in h [:runtime :stop!]))))
    (is (eventually #(= :expired (get-in (snapshot h) [:last-settled :outcome]))))))

(deftest a-worker-survives-a-faulty-clock-and-an-interrupt
  (let [reports (atom []) broken (atom false)
        h (uci 'host (config (fn [{[effect] :effects} done!]
                               (when (= :engine/start effect) (.interrupt (Thread/currentThread)))
                               (done! :ack))
                             {:timeout-ns 5000000000 :tick-ms 5 :report #(swap! reports conj %)
                              :clock #(if @broken (throw (ex-info "clock" {})) (System/nanoTime))}))]
    (uci 'request-launch! h {})
    (is (eventually #(= 1 (:version (snapshot h)))))
    (reset! broken true)
    (is (eventually #(some (comp #{:loop-failed} :outcome) @reports)))
    (reset! broken false)
    (uci 'observe-ready! h {})
    (uci 'request-quit! h {})
    (is (eventually #(= :quit (get-in (snapshot h) [:state :phase]))) "the worker still runs")
    ((get-in h [:runtime :stop!]))))
