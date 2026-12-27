(ns hive-domain.glue-driver-test
  (:require [clojure.edn :as edn]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.glue :as glue]
            [hive-domain.glue.driver :as driver]
            [hive-domain.machine :as machine]
            [hive-domain.module :as module]
            [hive-domain.transition :as transition]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def fixture (module/describe "test/fixtures/glue/uci"))
(def spec (module/read-spec fixture))
(def table (get-in fixture [:config :glue]))
(def projection (glue/manifest spec table))

(defn- config [clock leaf]
  (let [effects (remove #(= :pure (:effect %)) (:bindings table))]
    {:clock clock :timeout-ns 10
     :leaves (into {} (map (juxt :effect (constantly leaf))) effects)
     :failure-paths (into {} (map (juxt :transition (constantly {:transition :uci/transport-failed :input {}}))) effects)}))

(defn- problem [f]
  (try (f) nil (catch clojure.lang.ExceptionInfo e (ex-data e))))

(deftest same-spec-does-not-authorize-mapping-substitutions
  (let [runtime (config (constantly 0) (fn [_ _] (throw (AssertionError. "unexpected leaf"))))]
    (doseq [[field value] [[:effect :pure] [:direction :internal] [:effect :wire/position]
                           [:input :uci/engine-state] [:output :uci/no-input]]
            construct [#(glue/preview spec table %) #(driver/driver spec table % runtime)]]
      (let [edited (assoc-in projection [:transitions :uci/go field] value)]
        (is (= (:spec-hash projection) (:spec-hash edited)))
        (is (= [:manifest-mismatch :uci/go field]
               ((juxt :reason :transition :field) (problem #(construct edited)))))))
    (testing "a recomputed self-reported digest is not authority either"
      (let [different (glue/manifest spec (assoc-in table [:bindings 3 :effect] :wire/position))]
        (is (not= (:binding-hash projection) (:binding-hash different)))
        (is (= :uci/go (:transition (problem #(driver/driver spec table different runtime)))))))
    (is (= :binding-hash (:field (problem #(glue/preview spec table (assoc projection :binding-hash "forged"))))))
    (is (= :unexpected (:field (problem #(glue/preview spec table (assoc projection :unexpected :hive-domain.glue/missing))))))
    (is (= :row (:field (problem #(glue/preview spec table (update projection :transitions dissoc :uci/go))))))
    (is (= projection (glue/manifest spec (update table :bindings #(vec (reverse %))))))
    (testing "proof metadata disappears from derived rows and cannot stamp a handler"
      (let [proof {:hive/proof {:reached :proven}}
            tagged (update-in (with-meta projection proof) [:transitions :uci/go] with-meta proof)
            trusted (update-in table [:bindings 3] with-meta proof)
            clean (:manifest (glue/preview spec trusted tagged))
            {:keys [port runtime]} (driver/driver spec trusted tagged runtime)]
        (is (= projection clean))
        (is (nil? (meta clean)))
        (is (nil? (meta (get-in clean [:transitions :uci/go]))))
        (is (nil? (meta (get-in port [:description :operations :uci/go]))))
        (is (not (contains? ((:submit! port) 0 :uci/launch {}) :hive/proof)))
        (is (= [(:binding-hash clean)] (mapv :binding-hash ((:journal runtime)))))))))

(deftest generated-entrypoints-reject-an-edited-projection
  (load-file (str (module/spec-file fixture)))
  (let [generated-preview (resolve 'example.uci/preview)
        generated-driver (resolve 'example.uci/driver)
        projection-var (resolve 'example.uci/manifest)
        runtime (config (constantly 0) (fn [_ _] (throw (AssertionError. "unexpected leaf"))))]
    (with-redefs-fn {projection-var (assoc-in @projection-var [:transitions :uci/go :effect] :pure)}
      (fn []
        (doseq [invoke [#(generated-preview) #(generated-driver runtime)]]
          (is (= [:manifest-mismatch :uci/go :effect]
                 ((juxt :reason :transition :field) (problem invoke)))))))))

(deftest construction-checks-leaves-and-modeled-failure-for-each-effect
  (let [runtime (config (constantly 0) (fn [_ _]))
        make #(driver/driver spec table %)]
    (doseq [[options why id]
            [[(dissoc runtime :failure-paths) :missing-failure-path :uci/best-move]
             [(update runtime :failure-paths dissoc :uci/go) :missing-failure-path :uci/go]
             [(assoc-in runtime [:failure-paths :uci/go :transition] :uci/crash) :missing-failure-path :uci/go]
             [(assoc-in runtime [:failure-paths :uci/go :input] {:extra true}) :bad-failure-input :uci/go]
             [(update runtime :leaves dissoc :wire/go) :missing-leaf :uci/go]]]
      (is (= [why id] ((juxt :reason :transition) (problem #(make options))))))
    (let [mapping (update table :bindings (fn [rows] (mapv #(if (= :uci/crash (:transition %))
                                                            (assoc % :effect :pure) %) rows)))
          options (-> runtime
                      (update :leaves dissoc :engine/release)
                      (update :failure-paths dissoc :uci/crash)
                      (assoc-in [:failure-paths :uci/launch :transition] :uci/crash))]
      (is (= [:disabled-failure-path :uci/launch :down]
             ((juxt :reason :transition #(get-in % [:state :phase]))
              (problem #(driver/driver spec mapping options))))))))

(defn- setup [leaf]
  (let [now (atom 0)]
    (assoc (driver/driver spec table projection (config #(deref now) leaf)) :now now)))

(defn- replay
  "Independent journal consumer: only compiled transitions, initial state and
   exported rows, not the driver's plan, candidates or settlement functions."
  [rows]
  (let [rules (:transitions (machine/expansion 'JournalOracle {:domain spec :machine :uci/engine} nil))]
    (reduce (fn [{:keys [state version]} {:keys [outcome transition input state-version failure-step] :as row}]
              (let [applied (case outcome
                              :ack {:transition transition :input input}
                              (:failure :ambiguous :expired) failure-step
                              nil)
                    after (if applied (transition/step (get rules (:transition applied)) state (:input applied)) state)
                    next-version (if applied (inc version) version)]
                (is (some? after) (pr-str row))
                (is (= next-version state-version) (pr-str row))
                {:state after :version next-version}))
            {:state (get-in spec [:machines :uci/engine :initial]) :version 0}
            rows)))

(deftest refusal-and-one-dispatch-under-contention
  (let [started (promise) release (promise) sent (atom [])
        {:keys [port runtime]} (setup (fn [intent done!]
                                        (swap! sent conj (:effects intent))
                                        (deliver started true)
                                        (when (= true (deref release 5000 ::timed-out)) (done! :ack))))
        {:keys [submit! snapshot]} port
        {:keys [dispatch! observe! journal]} runtime]
    (is (= #{:description :submit! :snapshot} (set (keys port))))
    (is (= [:refused []] ((juxt :outcome :effects) (submit! 0 :uci/go {}))))
    (is (= :wrong-direction (:reason (submit! 0 :uci/ready {}))))
    (is (= :refused (:reason (submit! 0 :uci/launch {:extra true}))))
    (is (= :invalid-input (:reason (submit! 0 :uci/launch (Object.)))))
    (is (nil? (dispatch!)))
    (is (empty? @sent))
    (let [gate (promise)
          submit (fn [] (deref gate 5000 nil) (submit! 0 :uci/launch {}))
          a (future (submit)) b (future (submit))]
      (deliver gate true)
      (is (= #{:reserved :refused} (set (map :outcome [(deref a 5000 nil) (deref b 5000 nil)])))))
    (let [old (journal) worker (future (dispatch!))]
      (try
        (is (= true (deref started 5000 ::timed-out)))
        (is (nil? (dispatch!)))
        (is (= :busy (:reason (observe! 0 :uci/ready {}))))
        (is (= {:phase :down :positioned false} (:state (snapshot))))
        (finally (deliver release true)))
      (is (int? (deref worker 5000 nil)))
      (is (= old (subvec (journal) 0 (count old)))))
    (is (= [[:engine/start]] @sent))
    (is (= :stale-version (:reason (submit! 0 :uci/launch {}))))
    (is (= :ack (:outcome (observe! 1 :uci/ready {}))))
    (is (= {:phase :idle :positioned false} (:state (snapshot))))
    (let [rows (journal)]
      (is (= rows (edn/read-string (pr-str rows))))
      (is (= (select-keys (snapshot) [:state :version]) (replay rows)))
      (is (every? #(= (select-keys projection [:spec-hash :binding-hash])
                      (select-keys % [:spec-hash :binding-hash])) rows))
      (is (every? #(= :hive-domain.glue/driver-v1 (:driver %)) rows)))))

(deftest acknowledged-failure-is-not-success-and-unknown-is-quarantined
  (doseq [[send outcome quarantine?] [[(fn [_ done!] (done! :failure)) :failure false]
                                      [(fn [_ done!] (done! :ambiguous)) :ambiguous true]
                                      [(fn [_ _] (throw (ex-info "write unknown" {}))) :ambiguous true]
                                      [(fn [_ done!] (done! {:ok {:phase :idle}})) :ambiguous true]]]
    (let [{:keys [port runtime]} (setup send)
          {:keys [submit! snapshot]} port
          {:keys [dispatch! journal]} runtime]
      (is (= :reserved (:outcome (submit! 0 :uci/launch {}))))
      (dispatch!)
      (is (= [:reserved :dispatched outcome] (mapv :outcome (journal))))
      (is (= {:transition :uci/transport-failed :input {}} (:failure-step (peek (journal)))))
      (is (= {:state {:phase :down :positioned false} :version 1 :quarantined? quarantine?}
             (snapshot)))
      (is (= (select-keys (snapshot) [:state :version]) (replay (journal))))
      (is (nil? (dispatch!)))
      (is (= (if quarantine? :refused :reserved) (:outcome (submit! 1 :uci/launch {})))))))

(deftest expiry-remains-visible-while-leaf-is-stalled
  (let [started (promise) release (promise) settled (promise)
        {:keys [port runtime now]} (setup (fn [_ done!]
                                            (deliver started true)
                                            (when (= true (deref release 5000 ::timed-out))
                                              (deliver settled (done! :ack)))))
        {:keys [submit! snapshot]} port
        {:keys [dispatch! tick! journal]} runtime]
    (submit! 0 :uci/launch {})
    (let [worker (future (dispatch!))]
      (try
        (is (= true (deref started 5000 ::timed-out)))
        (reset! now 9)
        (is (nil? (tick!)))
        (reset! now 10)
        (is (= :expired (:outcome (tick!))))
        (is (not (realized? worker)))
        (is (not (realized? settled)))
        (is (nil? (tick!)))
        (is (= [:reserved :dispatched :expired] (mapv :outcome (journal))))
        (is (true? (:quarantined? (snapshot))))
        (let [refused (submit! 1 :uci/launch {})]
          (is (= [:refused :quarantined []] ((juxt :outcome :reason :effects) refused))))
        (is (nil? (dispatch!)))
        (finally (deliver release true)))
      (is (= :fenced-late (:outcome (deref settled 5000 nil))))
      (is (int? (deref worker 5000 nil))))
    (is (= [:reserved :dispatched :expired :refused :fenced-late] (mapv :outcome (journal))))
    (is (= [0 0 1 1 1] (mapv :state-version (journal))))
    (is (= (select-keys (snapshot) [:state :version]) (replay (journal))))))

(deftest correlated-callback-cannot-settle-twice-or-settle-a-new-intent
  (let [callbacks (atom [])
        {:keys [port runtime]} (setup #(swap! callbacks conj [%1 %2]))
        {:keys [submit! snapshot]} port
        {:keys [dispatch! observe! journal]} runtime]
    (submit! 0 :uci/launch {})
    (dispatch!)
    (let [[[first-intent done!]] @callbacks]
      (is (not (contains? first-intent :next-state)))
      (is (= :ack (:outcome (done! :ack))))
      (is (= :fenced-late (:outcome (done! :ack)))))
    (observe! 1 :uci/ready {})
    (submit! 2 :uci/set-position {})
    (dispatch!)
    (let [[[_ old-done!] [_ done!]] @callbacks]
      (is (= :fenced-late (:outcome (old-done! :failure))))
      (is (= 2 (:version (snapshot))))
      (is (= :ack (:outcome (done! :ack)))))
    (is (= (select-keys (snapshot) [:state :version]) (replay (journal))))))

(deftest undispatched-intents-also-expire-without-sending
  (load-file (str (module/spec-file fixture)))
  (let [now (atom Long/MAX_VALUE) sent (atom 0)
        {:keys [port runtime]} ((resolve 'example.uci/driver)
                                (config #(deref now) (fn [_ _] (swap! sent inc))))]
    ((:submit! port) 0 :uci/launch {})
    (reset! now (unchecked-add Long/MAX_VALUE 10))
    (is (nil? ((:dispatch! runtime))))
    (is (= [:reserved :expired] (mapv :outcome ((:journal runtime)))))
    (is (= :quarantined (:reason ((:submit! port) 1 :uci/launch {}))))
    (is (zero? @sent))))
