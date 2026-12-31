(ns hive-domain.tlc-turn-test
  "One TLC run at a time, with stand-ins for TLC. The same with the real one:
   test-recife, `hive-domain.tlc-turn-tlc-test`."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.law-names-fixture :as fixture]
            [hive-domain.prove :as prove]
            [hive-domain.recife-port :as recife-port]
            [hive-domain.tlc-turn :as turn]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- workers
  "A stand-in for TLC whose threads go on until they are told to stop, or for
   ever when `deaf?`."
  [deaf?]
  (let [on? (atom false) stops (atom 0) worker (Object.)]
    {:on? on? :stops stops
     :tlc {:threads #(if @on? #{worker} #{})
           :stop! #(do (swap! stops inc) (when-not deaf? (reset! on? false)))
           :waits {:turn 50 :end 60}}}))

(deftest a-run-answers-after-its-threads-have-ended
  (let [{:keys [on? tlc]} (workers false)]
    (is (= :answer (turn/alone tlc #(do (reset! on? true) :answer))))
    (is (false? @on?)))
  (testing "a throw too, and the turn is free again"
    (let [{:keys [on? tlc]} (workers false) error (ex-info "no model" {})]
      (is (identical? error (try (turn/alone tlc #(do (reset! on? true) (throw error)))
                                 (catch Throwable thrown thrown))))
      (is (false? @on?))
      (is (= :next (turn/alone tlc (constantly :next)))))))

(deftest an-interrupted-run-waits-for-its-threads-and-stays-interrupted
  (let [{:keys [on? tlc]} (workers false)
        seen (promise)
        thread (Thread. #(do (turn/alone tlc (fn [] (reset! on? true)
                                               (.interrupt (Thread/currentThread))))
                             (deliver seen [@on? (Thread/interrupted)])))]
    (.start thread)
    (is (= [false true] (deref seen 5000 :late)))))

(deftest a-run-the-application-began-before-is-waited-for-and-not-stopped
  (testing "one that goes on: the check is busy"
    (let [{:keys [on? stops tlc]} (workers false) called (atom 0)]
      (reset! on? true)
      (is (= turn/busy (turn/alone tlc #(swap! called inc))))
      (is (= [0 0 true] [@called @stops @on?]))
      (reset! on? false)
      (is (= 1 (turn/alone tlc #(swap! called inc))) "and the turn is free again")))
  (testing "one that ends in time: the check runs after it"
    (let [{:keys [on? stops tlc]} (workers false)
          tlc (assoc-in tlc [:waits :end] 5000)]
      (reset! on? true)
      (let [checked (future (turn/alone tlc #(deref on?)))]
        (Thread/sleep 60)
        (reset! on? false)
        (is (= [false 0] [(deref checked 5000 :late) @stops]))))))

(deftest a-run-of-our-own-that-goes-on-is-told-again
  (let [{:keys [on? stops tlc]} (workers true)
        application (workers false)]
    (is (= :answer (turn/alone tlc #(do (reset! on? true) :answer))))
    (let [told @stops]
      (is (pos? told))
      (is (= turn/busy (turn/alone tlc (constantly :next))))
      (is (< told @stops) "by the next check, which finds its threads"))
    (reset! on? false)
    (reset! (:on? application) true)
    (is (= turn/busy (turn/alone (:tlc application) (constantly :next))))
    (is (zero? @(:stops application)) "what the application starts after it is not told")))

(deftest a-run-that-gets-no-turn-is-busy
  (let [{:keys [tlc]} (workers false) inside (promise) leave (promise)
        first-run (future (turn/alone tlc #(do (deliver inside true) @leave)))]
    (deref inside 5000 :late)
    (is (= turn/busy (turn/alone tlc (constantly :second))))
    (deliver leave :first)
    (is (= :first (deref first-run 5000 :late)))))

(deftest two-model-checks-of-the-port-never-overlap
  (let [artifact (domain/compile-domain fixture/two-lows)
        inside (atom 0) most (atom 0)
        ports {:class-dir (java.io.File. "target")
               :check (fn [spec run] (run spec))
               :run-model (fn [_ _ _]
                            (swap! most max (swap! inside inc))
                            (Thread/sleep 60)
                            (swap! inside dec)
                            {:status :ok})}]
    (with-redefs [recife-port/load-model-spec! (constantly {:init-state {} :components []})]
      (let [runs (doall (repeatedly 4 #(future (recife-port/check! ports artifact fixture/machine))))]
        (is (= #{:ok} (set (map (comp :status deref) runs))))
        (is (= 1 @most))))))

(deftest a-busy-check-is-no-pass
  (let [artifact (domain/compile-domain fixture/two-lows)
        {:keys [model-checks failures]} (prove/model-checks artifact (constantly turn/busy))]
    (is (not-any? #{:ok} (map :verdict (vals model-checks))))
    (is (seq failures))))
