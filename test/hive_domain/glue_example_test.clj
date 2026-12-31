(ns hive-domain.glue-example-test
  "The UCI fixture's hand-written host plays a game over an in-memory engine."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.glue.journal :as journal]
            [hive-domain.module :as module]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def fixture (module/describe "test/fixtures/glue/uci"))
(def spec (module/read-spec fixture))
(def table (get-in fixture [:config :glue]))
(load-file (str (module/spec-file fixture)))
(load-file "test/fixtures/glue/uci/src/example/uci_host.clj")

(defn- uci [sym & args] (apply (ns-resolve 'example.uci sym) args))
(defn- snapshot [host] ((get-in host [:port :snapshot])))

(defn- settled?
  "True once `host` has settled `n` effects or pure steps and is idle."
  [host n]
  (loop [tries 500]
    (let [{:keys [version in-flight buffered]} (snapshot host)]
      (cond (and (= n version) (nil? in-flight) (zero? buffered)) true
            (zero? tries) false
            :else (do (Thread/sleep 10) (recur (dec tries)))))))

(defn- engine
  "An engine that records what reaches it and answers from inside the write,
   so its observations arrive before the write is acknowledged."
  [host released?]
  (let [wire (atom [])
        took #(do (swap! wire conj %) true)]
    {:wire wire
     :start! #(do (took "start") (uci 'observe-ready! @host {}) true)
     :release! #(and @released? (took "release"))
     :reply! #(took "reply")
     :send! #(do (took %)
                 (when (= "go movetime 100" %) (uci 'observe-best-move! @host {}))
                 true)}))

(deftest the-written-host-plays-a-game
  (let [host (promise) released? (atom false)
        {:keys [wire] :as io} (engine host released?)
        _ (deliver host ((ns-resolve 'example.uci-host 'host) io))
        outcome #(get-in (snapshot @host) [:last-settled :outcome])
        phase #(get-in (snapshot @host) [:state :phase])]
    (try
      (uci 'request-launch! @host {})
      (is (settled? @host 2) "Ready came during the launch and was not lost")
      (uci 'request-set-position! @host {})
      (is (settled? @host 3))
      (uci 'request-go! @host {})
      (is (settled? @host 5))
      (is (= [:idle ["start" "position startpos" "go movetime 100" "reply"]] [(phase) @wire]))
      (testing "an engine that was not released is not started again"
        (uci 'internal-crash! @host {})
        (is (settled? @host 6))
        (is (= [:failed :failure] [(phase) (outcome)]))
        (is (= :refused (:outcome (uci 'request-launch! @host {}))))
        (reset! released? true)
        (uci 'internal-crash! @host {})
        (is (settled? @host 7))
        (is (= [:down :ack] [(phase) (outcome)]))
        (is (= 1 (count (filter #{"start"} @wire)))))
      (is (= {:ok {:state (:state (snapshot @host)) :version 7 :quarantined? false}}
             (journal/check spec table ((get-in @host [:runtime :journal])))))
      (finally ((get-in @host [:runtime :stop!]))))))
