(ns hive-domain.glue-journal-test
  "The journal checker accepts what the driver writes and names the first row
   of a journal the driver could not have written."
  (:require [clojure.edn :as edn]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.glue.driver :as driver]
            [hive-domain.glue.journal :as journal]
            [hive-domain.module :as module]
            [hive-domain.machine :as machine]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def fixture (module/describe "test/fixtures/glue/uci"))
(def spec (module/read-spec fixture))
(def table (get-in fixture [:config :glue]))
(def effects (keep #(when (not= :pure (:effect %)) (:effect %)) (:bindings table)))

(defn- recorded
  "The journal of `script`: [direction id answer], a nil answer for a pure
   step, :late for an effect that expires before its leaf answers."
  [script]
  (let [now (atom 0) answer (atom nil) callback (atom nil)
        {:keys [port runtime]}
        (driver/driver spec table
                       {:clock #(deref now) :timeout-ns 10
                        :leaves (zipmap effects (repeat (fn [_ done!] (reset! callback done!)
                                                          (when-not (= :late @answer) (done! @answer)))))})
        entry {:command (:submit! port) :observation (:observe! runtime) :internal (:internal! runtime)}]
    (doseq [[direction id reply] script]
      (reset! answer reply)
      ((entry direction) (:version ((:snapshot port))) id {})
      (when reply ((:dispatch! runtime)))
      (when (= :late reply)
        (swap! now + 10)
        ((:tick! runtime))
        (@callback :ack)))
    {:rows ((:journal runtime)) :snapshot ((:snapshot port))}))

(def played
  [[:command :uci/launch :ack] [:observation :uci/ready nil] [:command :uci/go nil]
   [:command :uci/set-position :ack] [:command :uci/go :ack] [:observation :uci/best-move :failure]
   [:internal :uci/crash :ack] [:command :uci/launch :late] [:command :uci/launch nil]])

(def run (recorded played))
(def rows (:rows run))
(defn- verdict [journal] (journal/check spec table journal))
(defn- reason [journal] ((juxt :reason :index) (verdict journal)))
(defn- index-of [outcome id]
  (first (keep-indexed #(when (= [outcome id] ((juxt :outcome :transition) %2)) %1) rows)))

(deftest a-real-journal-is-accepted-with-its-final-state
  (is (= [:reserved :dispatched :ack :ack :refused] (mapv :outcome (take 5 rows))))
  (is (= [:expired :fenced-late :refused] (mapv :outcome (take-last 3 rows))))
  (is (= {:ok (select-keys (:snapshot run) [:state :version :quarantined?])} (verdict rows)))
  (is (= (verdict rows) (verdict (edn/read-string (pr-str rows)))) "an exported journal too")
  (testing "every prefix is a journal"
    (is (every? :ok (map #(verdict (subvec rows 0 %)) (range (inc (count rows)))))))
  (testing "a returned outcome is a row of its own"
    (let [{:keys [port runtime]} (driver/driver spec table {:clock (constantly 0) :timeout-ns 10
                                                            :leaves (zipmap effects (repeat (fn [_ _] :ack)))})]
      ((:submit! port) 0 :uci/launch {})
      ((:dispatch! runtime))
      (is (= :unreported (:outcome (peek ((:journal runtime))))))
      (is (:ok (verdict ((:journal runtime))))))))

(deftest the-two-forged-journals-of-the-review-are-refused
  (let [[reserved dispatched] rows
        go (fn [row] (assoc row :transition :uci/go :effects [:wire/go]))]
    (testing "Go reserved and dispatched from Down, then failed"
      (is (= [:not-enabled 0]
             (reason [(go reserved) (go dispatched)
                      (assoc (go dispatched) :outcome :failure :state-version 1 :quarantined? false
                             :failure-step {:transition :uci/transport-failed :input {}})]))))
    (testing "one intent dispatched twice"
      (is (= [:dispatched-twice 2] (reason [reserved dispatched dispatched]))))))

(deftest every-edited-row-is-refused-by-name
  (let [go (index-of :reserved :uci/go)
        failed (index-of :failure :uci/best-move)
        expired (index-of :expired :uci/launch)
        launch (fn [row base] (merge row {:intent-id 8 :base-version base :state-version base}))]
    (doseq [[expected journal]
            [[[:effects-not-reviewed go] (assoc-in rows [go :effects] [:wire/stop])]
             [[:effects-not-reviewed go] (assoc-in rows [go :effects] [])]
             [[:direction-not-reviewed 0] (assoc-in rows [0 :direction] :internal)]
             [[:unknown-transition 0] (assoc-in rows [0 :transition] :uci/absent)]
             [[:stale-version go] (update-in rows [go :base-version] dec)]
             [[:intent-out-of-order go] (update-in rows [go :intent-id] inc)]
             [[:other-identity 1] (assoc-in rows [1 :binding-hash] "sha256:other")]
             [[:state-version 2] (update-in rows [2 :state-version] inc)]
             [[:before-dispatch 1] (into [(rows 0)] (subvec rows 2))]
             [[:not-in-flight 0] (subvec rows 1)]
             [[:not-in-flight 1] (assoc-in rows [1 :input] {:other true})]
             [[:while-in-flight 1] [(rows 0) (assoc (rows 0) :intent-id 1)]]
             [[:failure-step-not-reviewed failed] (assoc-in rows [failed :failure-step :transition] :uci/crash)]
             [[:quarantine-flag expired] (assoc-in rows [expired :quarantined?] false)]
             [[:after-quarantine (inc expired)]
              (conj (subvec rows 0 (inc expired))
                    (launch (rows (index-of :reserved :uci/launch)) (:state-version (rows expired))))]
             [[:never-dispatched 1] [(rows 0) (assoc (rows 1) :outcome :fenced-late)]]
             [[:still-in-flight 2] [(rows 0) (rows 1) (assoc (rows 1) :outcome :fenced-late)]]
             [[:unknown-outcome 0] (assoc-in rows [0 :outcome] :sent)]
             [[:unknown-outcome 3] (assoc-in rows [3 :outcome] :pure)]
             [[:effects-on-refusal 4] (assoc-in rows [4 :effects] [:wire/go])]]]
      (is (= expected (reason journal)) (pr-str expected)))))

(deftest a-step-that-leaves-the-declared-states-is-not-enabled
  ;; A compiled spec has no such step. The checker does not rely on that.
  (let [expansion machine/expansion
        faulty (fn [& args]
                 (assoc-in (apply expansion args) [:transitions :uci/ready :updates] {:phase [:var :absent]}))]
    (is (= [:uci/ready :ack] ((juxt :transition :outcome) (rows 3))))
    (with-redefs [machine/expansion faulty]
      (is (= [:not-enabled 3] (reason rows))))))

(deftest a-row-names-its-driver-and-a-settlement-its-quarantine
  (doseq [edit [#(assoc % :driver :other/driver) #(dissoc % :driver)]]
    (is (= [:other-identity 1] (reason (update rows 1 edit)))))
  (let [settled (keep-indexed #(when (contains? %2 :quarantined?) %1) rows)]
    (is (= #{:ack :failure :expired} (into #{} (map (comp :outcome rows)) settled)))
    (doseq [index settled]
      (is (= [:quarantine-flag index] (reason (update rows index dissoc :quarantined?)))))))
