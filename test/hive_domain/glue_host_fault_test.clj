(ns hive-domain.glue-host-fault-test
  "The host when something throws, is interrupted, waits or ends: a buffered
   step gets a row or a report, and a host that cannot serve refuses."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.glue.host :as host]
            [hive-domain.glue.journal :as journal]
            [hive-domain.module :as module]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def fixture (module/describe "test/fixtures/glue/uci"))
(def spec (module/read-spec fixture))
(def table (get-in fixture [:config :glue]))
(load-file (str (module/spec-file fixture)))

(def patient "A timeout that no test here reaches." 60000000000)

(defn- uci [sym & args] (apply (ns-resolve 'example.uci sym) args))

(defn- config [leaf options]
  (merge (update (uci 'host-config) :leaves update-vals (constantly leaf)) {:timeout-ns 10} options))

(defn- opened
  "A host without threads, on a clock that stands still unless `options` has one."
  [leaf & [options]]
  (host/open (ns-resolve 'example.uci 'driver) (config leaf (merge {:clock (constantly 0)} options))))

(defn- threaded [leaf & [options]]
  (uci 'host (config leaf (merge {:timeout-ns patient :tick-ms 5} options))))

(defn- snapshot [host] ((get-in host [:port :snapshot])))
(defn- step! [host] ((get-in host [:runtime :step!])))
(defn- stop! [host] ((get-in host [:runtime :stop!])))
(defn- rows [host] ((get-in host [:runtime :journal])))
(defn- accepted? [host] (:ok (journal/check spec table (rows host))))
(defn- phase [host] (get-in (snapshot host) [:state :phase]))
(def verdict (juxt :outcome :reason))
(def named (juxt :transition :outcome))

(defn- eventually [f]
  (loop [n 500] (or (f) (when (pos? n) (Thread/sleep 10) (recur (dec n))))))

(defn- in-flight-launch
  "[host ack!]: Launch is dispatched on `host` and waits for (ack!)."
  [options]
  (let [callback (atom nil)
        h (opened (fn [_ done!] (reset! callback done!)) options)]
    (uci 'request-launch! h {})
    (step! h)
    [h #(@callback :ack)]))

(defn- nested [depth] (nth (iterate vector :leaf) depth))

(deftest a-buffered-step-stays-when-its-delivery-throws
  (doseq [fault [(ex-info "clock" {}) (AssertionError. "clock") (OutOfMemoryError. "clock")]]
    (testing (str (class fault))
      (let [broken (atom false) reports (atom [])
            [h ack!] (in-flight-launch {:clock #(if @broken (throw fault) 0)
                                        :report #(swap! reports conj %)})]
        (is (= :buffered (:outcome (uci 'observe-ready! h {}))))
        (ack!)
        (reset! broken true)
        (is (identical? fault (try (step! h) (catch Throwable t t))))
        (is (= 1 (:buffered (snapshot h))))
        (reset! broken false)
        (step! h)
        (is (= [:idle 0] [(phase h) (:buffered (snapshot h))]))
        (is (= [:uci/ready :ack] (named (peek (rows h)))))
        (is (= [] @reports))
        (is (accepted? h))))))

(deftest a-step-that-keeps-failing-is-reported-by-name-and-keeps-its-place
  (let [callback (atom nil) reports (atom []) tried (atom 0)
        make (fn [runtime]
               (update-in (uci 'driver runtime) [:runtime :observe!]
                          (fn [_] (fn [& _] (swap! tried inc) (throw (ex-info "wire" {}))))))
        h (host/open make (config (fn [_ done!] (reset! callback done!))
                                  {:clock (constantly 0) :report #(swap! reports conj %)}))
        fault #(try (step! h) nil (catch clojure.lang.ExceptionInfo e (ex-message e)))]
    (uci 'request-launch! h {})
    (step! h)
    (uci 'observe-ready! h {:password "hunter2"})
    (uci 'internal-crash! h {})
    (@callback :ack)
    (is (= "wire" (fault)))
    (testing "no command and no later step passes it, and neither is a try"
      (is (= [:refused :undelivered-step] (verdict (uci 'request-quit! h {}))))
      (is (= :buffered (:outcome (uci 'internal-transport-failed! h {}))))
      (is (= [1 [:reserved :dispatched :ack]] [@tried (mapv :outcome (rows h))])))
    (is (= "wire" (fault)))
    (is (= [2 3 []] [@tried (:buffered (snapshot h)) @reports]))
    (testing "the third try is the last, and the next step follows"
      (is (nil? (fault)))
      (is (= [{:outcome :undelivered :transition :uci/ready :direction :observation :tries 3}]
             (mapv #(dissoc % :error) @reports)))
      (is (str/includes? (str (:error (first @reports))) "wire"))
      (is (= [[:uci/crash :reserved] [:uci/crash :dispatched]] (mapv named (drop 3 (rows h)))))
      (is (= [3 1] [@tried (:buffered (snapshot h))])))
    (is (accepted? h))))

(deftest each-step-has-its-own-tries
  (let [callback (atom nil) reports (atom []) tried (atom [])
        make (fn [runtime]
               (update-in (uci 'driver runtime) [:runtime :observe!]
                          (fn [_] (fn [_ transition _]
                                    (swap! tried conj transition)
                                    (throw (ex-info "wire" {}))))))
        h (host/open make (config (fn [_ done!] (reset! callback done!))
                                  {:clock (constantly 0) :report #(swap! reports conj %)}))
        faults #(try (step! h) 0 (catch clojure.lang.ExceptionInfo _ 1))]
    (uci 'request-launch! h {})
    (step! h)
    (uci 'observe-ready! h {})
    (uci 'observe-best-move! h {})
    (@callback :ack)
    (is (= [1 1 1 1 0] (vec (repeatedly 5 faults))))
    (is (= {:uci/ready 3 :uci/best-move 3} (frequencies @tried)))
    (is (= [[:uci/ready 3] [:uci/best-move 3]] (mapv (juxt :transition :tries) @reports)))
    (testing "and nothing is left that would hold a command back"
      (is (= [0 :reserved] [(:buffered (snapshot h)) (:outcome (uci 'request-quit! h {}))])))))

(deftest a-fault-in-somebody-elses-step-does-not-reach-a-caller
  (let [broken (atom false)
        [h ack!] (in-flight-launch {:clock #(if @broken (throw (ex-info "clock" {})) 0)})]
    (uci 'observe-ready! h {})
    (ack!)
    (reset! broken true)
    (is (= :buffered (:outcome (uci 'internal-crash! h {}))) "kept behind the step that failed")
    (is (= 2 (:buffered (snapshot h))))
    (reset! broken false)
    (step! h)
    (is (= [[:uci/ready :ack] [:uci/crash :reserved] [:uci/crash :dispatched]]
           (mapv named (drop 3 (rows h)))))
    (is (accepted? h))))

(deftest one-bad-observation-does-not-end-the-worker
  (doseq [[title input reason redact]
          [["an assertion in the hook" "ready" :refused #(do (assert (map? %)) %)]
           ["a stack overflow in the hook" "ready" :refused (fn [_] (throw (StackOverflowError.)))]
           ["an input nested 10000 deep" {:x (nested 10000)} :invalid-input identity]
           ["an input nested 100000 deep" {:x (nested 100000)} :invalid-input identity]]]
    (testing title
      (let [gate (promise) reports (atom [])
            h (threaded (fn [_ done!] (deref gate 5000 nil) (done! :ack))
                        {:redact-refused redact :report #(swap! reports conj %)})]
        (try
          (uci 'request-launch! h {})
          (is (= :buffered (:outcome (uci 'observe-ready! h input))))
          (is (= :buffered (:outcome (uci 'observe-ready! h {}))))
          (deliver gate true)
          (is (eventually #(= :idle (phase h))))
          (is (= [[:refused reason] [:ack nil]]
                 (mapv verdict (filter #(= :uci/ready (:transition %)) (rows h)))))
          (is (= [[:refused reason]] (mapv verdict @reports)))
          (is (= :reserved (:outcome (uci 'request-set-position! h {}))))
          (is (eventually #(= [:uci/set-position :ack] (named (:last-settled (snapshot h))))))
          (finally (stop! h)))))))

(deftest a-host-whose-worker-ended-refuses-by-name
  (let [gate (promise) reports (atom [])
        h (threaded (fn [_ _] (deref gate 5000 nil) (throw (OutOfMemoryError. "leaf")))
                    {:report #(swap! reports conj %)})]
    (uci 'request-launch! h {})
    (is (= :buffered (:outcome (uci 'internal-crash! h {}))))
    (deliver gate true)
    (is (eventually #(some :ended? @reports)))
    (is (= [{:outcome :loop-failed :ended? true :error "java.lang.OutOfMemoryError: leaf"}]
           (filterv :ended? @reports)))
    (doseq [f ['request-launch! 'observe-ready! 'internal-crash!]]
      (is (= [:refused :loop-ended] (verdict (uci f h {}))) (str f)))
    (is (= [:reserved :dispatched :ambiguous] (mapv :outcome (rows h))))
    (is (= [:uci/crash] (mapv :transition (stop! h))) "what was never delivered is still there")))

(deftest an-error-that-is-not-fatal-does-not-end-a-loop
  (let [broken (atom false) reports (atom [])
        h (threaded (fn [_ done!] (done! :ack))
                    {:report #(swap! reports conj %)
                     :clock #(if @broken (throw (AssertionError. "clock")) (System/nanoTime))})]
    (reset! broken true)
    (is (eventually #(<= 4 (count @reports))))
    (reset! broken false)
    (is (every? #{{:outcome :loop-failed :error "java.lang.AssertionError: clock"}} @reports))
    (is (= :reserved (:outcome (uci 'request-launch! h {}))))
    (is (eventually #(= :handshake (phase h))))
    (stop! h)))

(deftest reports-run-after-the-host-is-free
  (let [host (atom nil) seen (atom []) now (atom 0)
        ;; a hook that waits for another thread which uses the host
        hook (fn [row]
               (swap! seen conj [(or (:reason row) (:outcome row))
                                 (map? (deref (future (snapshot @host)) 2000 :hung))]))
        open! (fn [leaf options]
                (reset! seen [])
                (reset! host (opened leaf (merge {:report hook :clock #(deref now)} options))))]
    (testing "a refused step that was buffered, and a full buffer"
      (let [callback (atom nil) h (open! (fn [_ done!] (reset! callback done!)) {:buffer-limit 1})]
        (uci 'request-launch! h {})
        (step! h)
        (uci 'observe-ready! h {:extra 1})
        (uci 'observe-ready! h {})
        (@callback :ack)
        (step! h)
        (is (= [[:buffer-full true] [:refused true]] @seen))))
    (testing "an expiry that a command finds"
      (let [h (open! (fn [_ _]) {})]
        (uci 'request-launch! h {})
        (reset! now 10)
        (uci 'request-launch! h {})
        (is (= [[:expired true]] @seen))))))

(deftest an-interrupt-stays-with-the-leaf-that-left-it
  (doseq [leave! [#(.interrupt (Thread/currentThread)) #(throw (InterruptedException.))]]
    (let [seen (atom []) gate (promise)
          h (threaded (fn [{[effect] :effects} done!]
                        (swap! seen conj [effect (.isInterrupted (Thread/currentThread))])
                        (deref gate 5000 nil)
                        (done! :failure)
                        (leave!)))]
      (uci 'request-launch! h {})
      (uci 'internal-crash! h {})
      (deliver gate true)
      (is (eventually #(= 2 (:version (snapshot h)))))
      (is (= :refused (:outcome (uci 'observe-ready! h {}))) "the worker is not ended")
      (stop! h)
      (is (= [[:engine/start false] [:engine/release false]] @seen))))
  (testing "a caller of step! gets the interrupt of its own thread back"
    (let [h (opened (fn [_ done!] (.interrupt (Thread/currentThread)) (done! :ack)))]
      (uci 'request-launch! h {})
      (is (= [0 true] [(step! h) (Thread/interrupted)])))))

(deftest an-interrupt-outside-a-leaf-ends-the-worker-by-name
  (let [worker (promise) reports (atom [])
        h (threaded (fn [_ done!] (deliver worker (Thread/currentThread)) (done! :ack))
                    {:report #(swap! reports conj %)})]
    (uci 'request-launch! h {})
    (is (eventually #(= 1 (:version (snapshot h)))))
    (Thread/sleep 100) ; the leaf has returned
    (let [^Thread thread (deref worker 5000 nil)]
      (.interrupt thread)
      (.join thread 5000)
      (is (not (.isAlive thread))))
    (is (= [[:loop-failed true]] (mapv (juxt :outcome :ended?) @reports)))
    (is (= :loop-ended (:reason (uci 'observe-ready! h {}))))
    (stop! h)))

(deftest one-step-delivers-what-arrived-during-its-leaf
  (let [host (atom nil)
        h (opened (fn [_ done!] (uci 'observe-ready! @host {}) (done! :ack)))]
    (reset! host h)
    (uci 'request-launch! h {})
    (step! h)
    (is (= [:idle 0] [(phase h) (:buffered (snapshot h))]))))

(deftest a-late-answer-wakes-the-worker
  (let [callback (promise)
        ;; the worker alone would look again after this long
        tick-ms 20000
        h (threaded (fn [_ done!] (deliver callback done!) nil) {:tick-ms tick-ms})]
    (uci 'request-launch! h {})
    (uci 'observe-ready! h {})
    (let [done! (deref callback 5000 nil)]
      (Thread/sleep 200) ; the worker waits again
      (done! :ack))
    (is (eventually #(= :idle (phase h))))
    (stop! h)))

(deftest a-stopped-host-delivers-nothing-more
  (let [[h ack!] (in-flight-launch {})]
    (uci 'observe-ready! h {})
    (is (= [:uci/ready] (mapv :transition (stop! h))))
    (is (= [0 []] [(:buffered (snapshot h)) (stop! h)]))
    (ack!)
    (step! h)
    (doseq [f ['request-quit! 'observe-ready! 'internal-crash!]]
      (is (= [:refused :host-stopped] (verdict (uci f h {}))) (str f)))
    (is (= [:reserved :dispatched :ack] (mapv :outcome (rows h)))))
  (testing "step! still runs an intent that was reserved before the stop"
    (let [sent (atom 0) h (opened (fn [_ done!] (swap! sent inc) (done! :ack)))]
      (uci 'request-launch! h {})
      (stop! h)
      (is (= [0 nil 1] [(step! h) (step! h) @sent])))))
