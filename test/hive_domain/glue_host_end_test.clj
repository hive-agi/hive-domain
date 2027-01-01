(ns hive-domain.glue-host-end-test
  "What becomes of accepted effects when a loop of the host ends. Each one is
   run, settled, reported or returned by stop!, and the host refuses new work
   however the loop was left."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.glue.host :as host]
            [hive-domain.glue.journal :as journal]
            [hive-domain.module :as module])
  (:import [java.util.concurrent.locks LockSupport]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def fixture (module/describe "test/fixtures/glue/uci"))
(def spec (module/read-spec fixture))
(def table (get-in fixture [:config :glue]))
(load-file (str (module/spec-file fixture)))

(def patient "A timeout that no test here reaches." 60000000000)
(def brief "A timeout that a test waits for." 300000000)

(defn- uci [sym & args] (apply (ns-resolve 'example.uci sym) args))
(defn- snapshot [host] ((get-in host [:port :snapshot])))
(defn- step! [host] ((get-in host [:runtime :step!])))
(defn- stop! [host] ((get-in host [:runtime :stop!])))
(defn- rows [host] ((get-in host [:runtime :journal])))
(defn- accepted? [host] (:ok (journal/check spec table (rows host))))
(defn- thread-name [] (.getName (Thread/currentThread)))

(defn- eventually [f]
  (loop [n 500] (or (f) (when (pos? n) (Thread/sleep 10) (recur (dec n))))))

(defn- quiet!
  "A thread that dies here on purpose must not fill the log."
  [^Thread thread]
  (.setUncaughtExceptionHandler
   thread (reify Thread$UncaughtExceptionHandler (uncaughtException [_ _ _] nil))))

(defn- watched
  "A threaded host as {:host :threads :reports :faults}. `faults` is an atom,
   [loop :clock] or [loop :report] -> errors: each is thrown once, by the clock
   or by the report hook on that loop's thread."
  [leaf options]
  (let [threads (atom {}) reports (atom []) faults (atom {})
        fault! (fn [place]
                 (let [[before] (swap-vals! faults update [(thread-name) place] rest)]
                   (when-let [error (first (get before [(thread-name) place]))]
                     (throw error))))
        clock (fn []
                (when (and (#{"glue-worker" "glue-tick"} (thread-name)) (not (@threads (thread-name))))
                  (quiet! (Thread/currentThread))
                  (swap! threads assoc (thread-name) (Thread/currentThread)))
                (fault! :clock)
                (System/nanoTime))
        report (fn [row] (swap! reports conj row) (fault! :report))
        h (uci 'host (merge (update (uci 'host-config) :leaves update-vals (constantly leaf))
                            {:timeout-ns patient :tick-ms 2 :clock clock :report report}
                            options))]
    (eventually #(every? @threads ["glue-worker" "glue-tick"]))
    {:host h :threads threads :reports reports :faults faults}))

(defn- interrupt! [{:keys [threads]} title] (.interrupt ^Thread (@threads title)))
(defn- ended? [{:keys [reports]}] (some :ended? @reports))
(defn- threads-gone? [{:keys [threads]}]
  (eventually #(not-any? (fn [^Thread t] (.isAlive t)) (map @threads ["glue-worker" "glue-tick"]))))

(def endings
  "How a loop is made to end, by name."
  (let [full #(OutOfMemoryError. "no room for the log line")
        report-fails (fn [errors]
                       (fn [{:keys [faults]} title]
                         (swap! faults assoc
                                [title :report] errors
                                [title :clock] [(ex-info "clock" {})])))]
    {:error (fn [{:keys [faults]} title]
              (swap! faults assoc [title :clock] [(OutOfMemoryError. "turn")]))
     :error-in-the-report (report-fails [(full)])
     :error-in-every-report (report-fails (repeat (full)))
     :interrupt interrupt!}))

(def refusals
  "The answers of a host whose loop has ended, one step of each direction."
  {'request-quit! :loop-ended 'observe-ready! :loop-ended 'internal-crash! :loop-ended})

(defn- answers [h] (into {} (map (fn [f] [f (:reason (uci f h {}))])) (keys refusals)))

(defn- check-end!
  "Launch is settled or will be, Crash is buffered and one loop has ended."
  [{:keys [host] :as watched}]
  (is (= refusals (answers host)))
  (is (eventually #(nil? (:in-flight (snapshot host)))) "nothing stays in flight")
  (is (= 1 (:buffered (snapshot host))) "nothing is reserved on a closed host")
  (is (= [:uci/crash] (mapv :transition (stop! host))))
  (is (= [] (stop! host)) "and only once")
  (is (threads-gone? watched))
  (is (= #{:uci/launch} (into #{} (comp (filter (comp seq :effects)) (map :transition)) (rows host))))
  (is (accepted? host)))

(deftest a-loop-that-ends-while-a-leaf-runs
  (doseq [title ["glue-tick" "glue-worker"]
          [way end!] (if (= "glue-tick" title) endings {:error-in-the-leaf nil})]
    (testing (str title " " way)
      (let [gate (promise) sent (atom [])
            {:keys [host] :as w} (watched (fn [{[effect] :effects} done!]
                                            (swap! sent conj effect)
                                            (deref gate 10000 nil)
                                            (when-not end! (throw (OutOfMemoryError. "leaf")))
                                            (done! :ack))
                                          {})]
        (uci 'request-launch! host {})
        (is (eventually #(seq @sent)))
        (is (= :buffered (:outcome (uci 'internal-crash! host {}))))
        (if end!
          (do (end! w title)
              (is (eventually #(ended? w)))
              (is (= refusals (answers host)) "while the leaf still runs")
              (deliver gate true))
          (do (deliver gate true)
              (is (eventually #(ended? w)))))
        (check-end! w)
        (is (= [:engine/start] @sent))))))

(deftest a-loop-that-ends-between-leaves
  (doseq [title ["glue-tick" "glue-worker"]
          [way end!] endings]
    (testing (str title " " way)
      (let [callback (promise)
            {:keys [host] :as w} (watched (fn [_ done!] (deliver callback done!) nil) {})]
        (uci 'request-launch! host {})
        (let [done! (deref callback 5000 nil)]
          (is (= :buffered (:outcome (uci 'internal-crash! host {}))))
          (Thread/sleep 50) ; the leaf has returned
          (end! w title)
          (is (eventually #(ended? w)))
          (is (= refusals (answers host)))
          (done! :ack)
          (is (= :ack (:outcome (:last-settled (snapshot host))))))
        (check-end! w)))))

(deftest an-idle-host-whose-loop-ended-refuses
  (doseq [title ["glue-tick" "glue-worker"]
          [way end!] endings]
    (testing (str title " " way)
      (let [{:keys [host] :as w} (watched (fn [_ done!] (done! :ack)) {})]
        (end! w title)
        (is (threads-gone? w) "both loops leave")
        (is (= refusals (answers host)))
        (is (= [] (rows host) (stop! host)))))))

(deftest an-effect-in-flight-expires-whatever-ends
  (doseq [[case-name end!]
          {"the tick" (fn [w] (interrupt! w "glue-tick"))
           "the worker" (fn [w] (interrupt! w "glue-worker"))
           "both" (fn [w] (interrupt! w "glue-tick") (interrupt! w "glue-worker"))
           "the tick, by an error" (fn [w] ((:error endings) w "glue-tick"))
           "both again and again" (fn [w] (dotimes [_ 20]
                                            (interrupt! w "glue-tick") (interrupt! w "glue-worker")
                                            (Thread/sleep 5)))
           "both after a stop" (fn [{:keys [host] :as w}]
                                 (stop! host)
                                 (Thread/sleep 20)
                                 (doseq [title ["glue-tick" "glue-worker"]]
                                   ((:error-in-the-report endings) w title)
                                   (interrupt! w title)))}]
    (testing case-name
      (let [sent (atom 0)
            {:keys [host reports] :as w} (watched (fn [_ _] (swap! sent inc) nil) {:timeout-ns brief})]
        (uci 'request-launch! host {})
        (is (eventually #(= 1 @sent)))
        (Thread/sleep 20)
        (end! w)
        (is (eventually #(= :expired (:outcome (:last-settled (snapshot host))))))
        (is (threads-gone? w))
        (is (= [:uci/launch] (keep #(when (= :expired (:outcome %)) (:transition %)) @reports)))
        (is (= [:reserved :dispatched :expired] (filterv #{:reserved :dispatched :expired} (map :outcome (rows host)))))
        (is (accepted? host))))))

(deftest a-report-that-throws-does-not-hide-the-next
  (let [callback (atom nil) reports (atom [])
        h (host/open (ns-resolve 'example.uci 'driver)
                     (merge (update (uci 'host-config) :leaves update-vals
                                    (constantly (fn [_ done!] (reset! callback done!))))
                            {:timeout-ns 10 :clock (constantly 0)
                             :report (fn [row]
                                       (swap! reports conj (:transition row))
                                       (when (= :uci/best-move (:transition row))
                                         (throw (OutOfMemoryError. "report"))))}))]
    (uci 'request-launch! h {})
    (step! h)
    (uci 'observe-best-move! h {})
    (uci 'observe-ready! h {:extra 1})
    (@callback :ack)
    (is (= "report" (try (step! h) (catch OutOfMemoryError e (ex-message e)))))
    (is (= [:uci/best-move :uci/ready] @reports))))

;; Every accepted effect against its four ends, over random orders.

(def effectful
  (into #{} (comp (remove #(= :pure (:effect %))) (map :transition)) (:bindings table)))

(defn- pause! [^java.util.Random random micros]
  (LockSupport/parkNanos (* 1000 (.nextInt random (int micros)))))

(defn- random-leaf [^java.util.Random random ran]
  (fn [{:keys [intent-id transition]} done!]
    (swap! ran conj [intent-id transition])
    (case (.nextInt random 9)
      (0 1 2) (done! :ack)
      3 (done! :failure)
      4 (do (future (pause! random 2000) (done! :ack)) nil)
      5 nil
      ;; settled, and the worker is still busy
      (6 7) (do (done! :ack) (pause! random 3000))
      8 (do (pause! random 2000) (done! :ack)))))

(def disturbances
  (merge (into {} (for [title ["glue-tick" "glue-worker"] [way end!] endings]
                    [[title way] #(end! % title)]))
         {:stop (fn [_])
          ;; the loop goes on, a buffered step loses its tries
          :faults (fn [{:keys [faults]}]
                    (swap! faults assoc ["glue-worker" :clock] (repeat 8 (ex-info "clock" {}))))}))

(def steps
  (concat (repeat 3 'request-launch!) (repeat 2 'observe-ready!) (repeat 2 'request-set-position!)
          (repeat 6 'internal-crash!) (repeat 2 'observe-best-move!)))

(defn- played
  "One host under a random order of steps with one disturbance in it: how many
   effects were accepted, and how many met each end."
  [seed]
  (let [random (java.util.Random. seed)
        names (sort-by str (keys disturbances))
        disturbance (nth names (mod seed (count names)))
        ran (atom []) answers (atom [])
        {:keys [host reports] :as w} (watched (random-leaf (java.util.Random. (inc seed)) ran)
                                              {:timeout-ns 15000000 :tick-ms 1})
        orders (java.util.ArrayList. ^java.util.Collection steps)
        _ (java.util.Collections/shuffle orders random)
        at (.nextInt random (count steps))]
    (doseq [[n f] (map-indexed vector orders)]
      (when (= n at) ((disturbances disturbance) w))
      (when-not (and (= :stop disturbance) (< at n))
        (swap! answers conj (uci f host {})))
      (when (.nextBoolean random) (pause! random 1500)))
    (let [reserved #(count (filter (comp #{:reserved} :outcome) (rows host)))
          closed? (ended? w)
          at-end (reserved)
          left (stop! host)
          gone? (threads-gone? w)
          journal (rows host)
          intents (into {} (map (juxt :intent-id :transition)) (filter (comp seq :effects) journal))
          settled (map :intent-id (filter (comp #{:ack :failure :ambiguous :expired} :outcome)
                                          (filter (comp seq :effects) journal)))
          ran-ids (set (map first @ran))
          of-effects #(frequencies (filter effectful %))]
      {:disturbance disturbance
       :accepted (of-effects (map :transition (filter (comp #{:reserved :buffered} :outcome) @answers)))
       :ends {:run (of-effects (map second @ran))
              :settled (of-effects (map intents (remove ran-ids settled)))
              :reported (of-effects (map :transition
                                         (filter #(and (#{:refused :undelivered} (:outcome %))
                                                       (not= :buffer-full (:reason %)))
                                                 @reports)))
              :returned (of-effects (map :transition left))}
       :said (into #{} (map :outcome) @reports)
       :clean? (and gone?
                    (nil? (:in-flight (snapshot host)))
                    (zero? (:buffered (snapshot host)))
                    (= (sort (keys intents)) (sort settled))
                    (= (count ran-ids) (count @ran))
                    (or (not closed?) (= at-end (reserved)))
                    (some? (accepted? host)))
       :refuses (:reason (uci 'internal-crash! host {}))})))

(deftest every-accepted-effect-has-exactly-one-end
  (let [right? (fn [{:keys [accepted ends clean? refuses]}]
                 (and clean? (= accepted (apply merge-with + (vals ends))) (= :host-stopped refuses)))
        games (reduce (fn [games seed]
                        (let [game (assoc (played seed) :seed seed)]
                          (cond-> (conj games game) (not (right? game)) reduced)))
                      [] (range 160))]
    (is (right? (peek games)) (pr-str (peek games)))
    (testing "the orders reach every end"
      (is (= #{:run :settled :reported :returned}
             (into #{} (mapcat (fn [{:keys [ends]}] (keep (fn [[end n]] (when (seq n) end)) ends))) games))))))
