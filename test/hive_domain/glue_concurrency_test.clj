(ns hive-domain.glue-concurrency-test
  "A threaded host under several producers of numbered observations and a
   caller of commands: no observation is lost, repeated, reordered or refused
   because the version moved."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.glue.driver :as driver]
            [hive-domain.glue.host :as host]
            [hive-domain.glue.journal :as journal]
            [hive-domain.machine :as machine]
            [hive-domain.module :as module])
  (:import [java.util.concurrent.locks LockSupport]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def fixture (module/describe "test/fixtures/glue/uci"))
(def producers 4)
(def per-producer 25)
(def total (* producers per-producer))

(def spec
  "The fixture with an observation that carries a number and is always enabled."
  (-> (module/read-spec fixture)
      (assoc-in [:types :uci/numbered]
                {:schema [:map {:closed true} [:n [:int {:min 0 :max (dec total)}]]]})
      (assoc-in [:machines :uci/engine :transitions :uci/note]
                {:id :uci/note :state :uci/engine-state :input :uci/numbered :guard true
                 :updates {} :input-domain (mapv #(hash-map :n %) (range total))})
      (assoc-in [:metadata :proto/transition-outputs :uci/engine :uci/note] :uci/engine-state)))

(def table
  (-> (get-in fixture [:config :glue])
      (update :bindings conj {:transition :uci/note :direction :observation :effect :pure})
      (assoc :spec-hash (machine/declaration-hash {:domain spec :machine :uci/engine}))))

(defn- pause! [^long nanos] (LockSupport/parkNanos nanos))

(defn- unsteady
  "The driver with a pause after each look at its state, so another thread gets
   in between a look and the submission it decides."
  [runtime]
  (update-in (driver/driver spec table runtime) [:port :snapshot]
             (fn [look] (fn [] (let [seen (look)] (pause! 20000) seen)))))

(defn- leaf
  "Answers at once, twice, or later from another thread."
  [seed]
  (let [random (java.util.Random. seed)]
    (fn [_ done!]
      (case (.nextInt random 3)
        0 (done! :ack)
        1 (do (done! :failure) (done! :ack))
        2 (do (future (pause! 100000) (done! :ack)) nil)))))

(defn- eventually [f]
  (loop [n 1000] (or (f) (when (pos? n) (Thread/sleep 10) (recur (dec n))))))

(defn- played
  "The journal, snapshot and answers of one host after every caller is done."
  [seed]
  (let [effects (keep #(when (not= :pure (:effect %)) (:effect %)) (:bindings table))
        h (host/start unsteady {:leaves (zipmap effects (repeat (leaf seed)))
                                :timeout-ns 60000000000 :tick-ms 2 :report (constantly nil)})
        {:keys [observe! internal! stop!]} (:runtime h)
        {:keys [request! snapshot]} (:port h)
        go (promise)
        senders (mapv (fn [p]
                        (future @go
                                (mapv #(:outcome (observe! :uci/note {:n (+ % (* p per-producer))}))
                                      (range per-producer))))
                      (range producers))
        commander (future @go
                          (vec (for [_ (range 15)
                                     call [#(request! :uci/launch {}) #(observe! :uci/ready {})
                                           #(request! :uci/set-position {}) #(internal! :uci/crash {})]]
                                 ((some-fn :reason :outcome) (call)))))]
    (deliver go true)
    (let [answers (mapv #(deref % 30000 [:hung]) senders)
          commands (deref commander 30000 [:hung])
          idle? (eventually #(let [{:keys [in-flight buffered]} (snapshot)]
                               (and (nil? in-flight) (zero? buffered))))
          rows ((get-in h [:runtime :journal]))]
      (stop!)
      {:answers (into #{} cat answers) :commands (set commands) :idle? (boolean idle?)
       :rows rows :snapshot (snapshot)})))

(deftest numbered-observations-arrive-once-and-in-order
  (let [seen (atom #{})]
    (doseq [seed (range 10)]
      (testing (str "seed " seed)
        (let [{:keys [answers commands idle? rows snapshot]} (played seed)
              notes (filter #(= :uci/note (:transition %)) rows)
              by-producer (group-by #(quot % per-producer) (map (comp :n :input) notes))]
          (swap! seen into answers)
          (is (true? idle?))
          (is (= #{:ack} (into #{} (map (some-fn :reason :outcome)) notes)) "none meets a moved version")
          (is (= (zipmap (range producers) (partition per-producer (range total))) by-producer))
          (is (empty? (filter #{:hung :stale-version} commands)) "nor does a caller of a command")
          (is (= {:ok (select-keys snapshot [:state :version :quarantined?])}
                 (journal/check spec table rows))))))
    (is (= #{:ack :buffered} @seen) "some arrived during an effect, some did not")))
