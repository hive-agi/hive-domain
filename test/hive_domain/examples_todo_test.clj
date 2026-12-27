(ns hive-domain.examples-todo-test
  "The todo example without the kernel: every obligation lowers, the reachable
   states are exactly the invariant states, each twin reaches its bad state,
   no guard mutant survives, and a bundle stamps the record `defmachine` emits
   until the declaration changes. The kernel verdicts are in
   `examples-todo-live-test`."
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.examples.todo :as todo]
            [hive-domain.expr :as expr]
            [hive-domain.lower.ansatz :as lower]
            [hive-domain.machine :as machine]
            [hive-domain.mutate :as mutate]
            [hive-domain.proof :as proof]
            [hive-domain.refused-machine :as refused]
            [hive-domain.stateful :as stateful]
            [hive-domain.transition :as transition]
            [hive-test.stateful :as hts]
            [hive-domain.check-machine :as check-machine])
  (:import [java.io StringWriter]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private machine-id :todo/list)
(def ^:private test-ns 'hive-domain.examples-todo-test)

(def reachable-count
  "Measured: states reachable from the initial state of the correct machine."
  28)

(defn- id [label] (keyword "todo" label))

(defn- compiled-machine
  "The compiled machine of `spec`, through `compile` (default
   `compile-domain`; `refused/compiled` for a twin `check` refuses)."
  ([spec] (compiled-machine spec domain/compile-domain))
  ([spec compile] (get-in (compile spec) [:machines machine-id])))

(defn- reachable
  "Every state reachable from the initial state of `spec`'s machine through
   `transition/step`, and every enabled move `[state transition-id next]`
   (`next` nil when the step leaves the state domain). `compile` as in
   `compiled-machine`."
  [spec compile]
  (let [{:keys [transitions]} (compiled-machine spec compile)
        initial (get-in spec [:machines machine-id :initial])]
    (loop [seen #{initial} frontier [initial] steps []]
      (if (empty? frontier)
        {:states seen :steps steps}
        (let [moves (for [state frontier
                          [transition-id declaration] transitions
                          input (:input-domain declaration)
                          :when (transition/enabled? declaration state input)]
                      [state transition-id (transition/step declaration state input)])
              fresh (distinct (remove seen (keep peek moves)))]
          (recur (into seen fresh) (vec fresh) (into steps moves)))))))

(defn- violated
  "The invariants of `spec` some reachable state breaks. `compile` as in
   `compiled-machine`."
  [spec compile]
  (let [{:keys [states]} (reachable spec compile)]
    (set (for [state states
               law (get-in spec [:machines machine-id :invariants])
               :when (not (expr/evaluate (get-in spec [:laws law :assert]) {:state state}))]
           law))))

(defn- temp-dir ^java.io.File []
  (.toFile (Files/createTempDirectory "hive-domain-todo" (make-array FileAttribute 0))))

(deftest every-obligation-of-the-example-lowers-to-the-kernel-fragment
  (let [spec (todo/spec)
        artifact (domain/compile-domain spec)]
    (testing "15 transitions generated per slot"
      (is (= 15 (count (get-in spec [:machines machine-id :transitions])))))
    (testing "27 invariants x (init + 15 steps) inductive obligations"
      (let [declared (proof/machine-obligations artifact)]
        (is (= 27 (count todo/invariant-labels)))
        (is (= 432 (count declared)))
        (is (every? #{:lowered} (map (comp :status lower/lower) (vals declared))))))
    (testing "the plain laws: 27 invariants and 96 step laws; liveness is not one"
      (let [declared (proof/obligations artifact)]
        (is (= 96 (count (todo/step-laws spec machine-id))))
        (is (= 123 (count declared)))
        (is (not-any? #(contains? declared (id (str "open-eventually-settled-" %))) todo/slots))
        (is (every? #{:lowered} (map (comp :status lower/lower) (vals declared))))))))

(deftest the-reachable-states-are-exactly-the-invariant-states
  (let [spec (todo/spec)
        domain (set (get-in spec [:machines machine-id :state-domain]))
        explored (hts/explore (stateful/machine (compiled-machine spec)) {})]
    (is (= reachable-count (count domain)))
    (is (= reachable-count (count (:states explored))))
    (is (false? (:truncated? explored)))
    (is (= domain (set (vals (:states explored)))))
    (is (= domain (:states (reachable spec domain/compile-domain))))
    (testing "the deadlock check: the one dead end, every slot gone, is declared
              :terminal, so no reachable dead end is undeclared"
      (is (= {:status :explored :states [] :explored reachable-count :complete? true}
             (dissoc (get-in (domain/check spec) [:undeclared-dead-ends machine-id]) :limit)))
      (is (= [(zipmap [:slot-1 :slot-2 :slot-3 :next :live :done] [:gone :gone :gone 4 0 0])]
             (:states (get-in (domain/check (update-in spec [:machines machine-id] dissoc :terminal))
                              [:undeclared-dead-ends machine-id])))))
    (testing "hive-test's exhaustive check: no violation, no dead end"
      (let [result (hts/check (stateful/machine (compiled-machine spec)))]
        (is (true? (:ok? result)) (pr-str (dissoc result :states)))))))

(deftest the-correct-machine-keeps-every-step-law
  (let [{:keys [steps]} (reachable (todo/spec) domain/compile-domain)
        slot-key #(keyword (str "slot-" %))]
    (is (every? peek steps) "no enabled step leaves the state domain")
    (testing "a removed todo never comes back"
      (is (every? (fn [[state _ after]]
                    (every? #(or (not= :gone (get state (slot-key %)))
                                 (= :gone (get after (slot-key %))))
                            todo/slots))
                  steps)))
    (testing "ids are never reused"
      (is (every? (fn [[state _ after]] (>= (:next after) (:next state))) steps)))
    (testing "a transition touches only its own slot"
      (is (every? (fn [[state transition-id after]]
                    (let [own (parse-long (re-find #"\d+$" (name transition-id)))]
                      (every? #(= (get state (slot-key %)) (get after (slot-key %)))
                              (remove #{own} todo/slots))))
                  steps)))))

(deftest every-step-law-is-checked-on-its-transition
  ;; A step law is a :relation checked on its transition: the premise is every
  ;; invariant and the guard (it covers every step the transition takes), the
  ;; law's own preconditions sit in the claim. check-machine checks a law
  ;; against its guard only when it carries :checked-on; before 0.3 the 96 laws
  ;; were :invariant with the preconditions in :when, and passed unchecked.
  (let [spec (todo/spec)
        {:keys [invariants transitions]} (get-in spec [:machines machine-id])
        hypotheses (mapv #(get-in spec [:laws % :assert]) invariants)
        laws (todo/step-laws spec machine-id)]
    (is (= 96 (count laws)))
    (doseq [[law-id law] laws
            :let [transition-id (get-in law [:checked-on :transition])]]
      (is (= :relation (:kind law)) (name law-id))
      (is (= {:transition transition-id} (:checked-on law)) (name law-id))
      (is (re-find (re-pattern (str "\\." (name transition-id) "\\.1$")) (name law-id)))
      (is (= (into [:and] (conj hypotheses (get-in transitions [transition-id :guard])))
             (:when law))
          (name law-id)))
    (testing "check-machine checks all 96 premises against their guards"
      (let [domain (domain/normalize spec)
            context (check-machine/context domain machine-id
                                           (get-in domain [:machines machine-id]))
            result (domain/check spec)]
        (is (= 96 (count (:checked-laws context))))
        (is (true? (:valid? result)) (pr-str (:errors result)))
        (is (= {:status :ran
                :ran [:initial-in-domain :dead-transitions :domain-exits :law-premises
                      :terminal-coverage]}
               (get-in result [:machines machine-id :bounded-checks])))))
    (testing "a precondition put back into the premise is refused with a witness"
      (let [[law-id law] (first (filter #(= :implies (first (:assert (val %)))) (sort-by key laws)))
            [_ precondition claim] (:assert law)
            narrow (assoc-in spec [:laws law-id]
                             (assoc law :when (conj (:when law) precondition) :assert claim))
            errors (:errors (domain/check narrow))]
        (is (= [[[machine-id :law law-id :checked-on] :law-premise-narrower-than-guard]]
               (map (juxt :subject :reason) errors)))
        (is (some? (:state (first errors))))))))

(deftest each-twin-reaches-its-bad-state
  ;; A twin whose defective step leaves the state type from a reachable state
  ;; is refused by `check`; its later layers are measured on the lowering
  ;; alone (`refused/compiled`).
  (testing "over the limit: add-3 fires with two todos live"
    (let [bad (violated (todo/twin-spec :over-limit) domain/compile-domain)]
      (is (contains? bad (id "live-bounded")))
      (is (not-any? #(re-find #"counts-slots" (name %)) bad)
          "the books still add up: a count check alone does not find it")))
  (testing "id reuse: add of a used id re-opens its slot"
    (is (contains? (violated (todo/twin-spec :id-reuse)
                             refused/exits-only)
                   (id "free-is-unallocated-1"))))
  (testing "resurrect: a gone todo is reopened and the counts drift"
    (let [{:keys [steps]} (reachable (todo/twin-spec :resurrect) refused/exits-only)]
      (is (some (fn [[state transition-id]]
                  (and (= (id "reopen-1") transition-id) (= :gone (:slot-1 state))))
                steps))
      (is (contains? (violated (todo/twin-spec :resurrect) refused/exits-only)
                     (id "done-counts-slots-100")))))
  (testing "narrow type: the same defective add breaks NOTHING the evaluator sees.
            The add over the limit lands outside the 0..2 type, so the step is
            not taken: a type tight enough to forbid the bad state hides the
            step into it. This is a warning about the model, never a success."
    (let [twin (todo/twin-spec :narrow-type)
          {:keys [states steps]} (reachable twin refused/exits-only)]
      (is (= #{} (violated twin refused/exits-only)))
      (is (= reachable-count (count states)))
      (is (some (fn [[_ transition-id after]] (and (= (id "add-3") transition-id) (nil? after)))
                steps)
          "add-3 is enabled with two live and its successor leaves the type")
      (testing "check refuses the machine and names that step"
        (is (= [{:transition (id "add-3")
                 :state (zipmap [:slot-1 :slot-2 :slot-3 :next :live :done]
                                [:open :open :free 3 2 0])
                 :input {}
                 :next (zipmap [:slot-1 :slot-2 :slot-3 :next :live :done]
                               [:open :open :open 4 3 0])}]
               (refused/exits twin)))))))

(deftest no-guard-mutant-survives
  (let [compiled (compiled-machine (todo/spec))
        mutants (mutate/guard-mutants compiled)]
    (is (= 16 (count mutants)))
    (is (= [] (mutate/unjustified compiled))
        "a surviving mutant means a redundant conjunct or a missing invariant")
    (is (= {:mutants 16 :unjustified [] :domain-exits []}
           (evidence/mutant-report compiled (mutate/unjustified compiled))))))

(defn- stub-backend
  "A kernel double that accepts every lowered theorem. The bundle it yields is
   honest about what it holds; the live test proves with the real kernel."
  []
  {:prove (fn [lowered] (assoc (select-keys lowered [:theorem :params :prop :tactics])
                               :status :proven))
   :verify (constantly true)})

(defn- defmachine! [record declaration options]
  (binding [*ns* (the-ns test-ns)]
    (eval (list 'hive-domain.machine/defmachine record declaration options))))

(deftest a-bundle-stamps-the-record-until-the-declaration-changes
  (let [declaration {:domain (todo/spec) :machine machine-id}
        artifact (domain/compile-domain (machine/declaration-spec declaration))
        compiled (get-in artifact [:machines machine-id])
        bundle (evidence/bundle (proof/prove! artifact (stub-backend))
                                {:module "todo"
                                 :mutants {machine-id (evidence/mutant-report
                                                       compiled (mutate/unjustified compiled))}})
        file (io/file (temp-dir) "todo.evidence.edn")]
    (is (nil? (evidence/explain bundle)))
    (is (= [] (evidence/audit bundle)))
    (evidence/write! file bundle)
    (is (= bundle (evidence/read file)))
    (testing "the stamp the expansion computes is current; liveness is never proven"
      (let [stamp (machine/proof-stamp declaration (.getPath file) evidence/read)]
        (is (= :current (:hive.proof/currency stamp)))
        (is (= (:spec-hash bundle) (:declaration-hash stamp)))
        (is (every? #{:proven} (map :status (vals (:invariants stamp)))))
        (is (every? #{:unproven} (map :status (vals (:liveness stamp)))))))
    (testing "a CURRENT stamp of 27 invariants x 16 obligation ids compiles: the
              stamp is held once per machine, not copied onto every
              protocol method (pinned before as 'Method code too large')"
      (is (nil? (try (defmachine! 'TodoCurrent declaration
                       {:evidence-file (.getPath file) :on-stale :error})
                     nil
                     (catch Throwable e
                       (str (ex-message (or (ex-cause e) e)))))))
      (let [construct (ns-resolve test-ns '->TodoCurrent)
            stamp (machine/layer-stamp construct)]
        (is (= :current (:hive.proof/currency stamp)))
        (is (= (:spec-hash bundle) (:declaration-hash stamp)))
        (is (= 27 (count (:invariants stamp))))
        (is (every? #{:proven} (map :status (vals (:invariants stamp)))))
        (is (string? (:hive.proof/held (:hive/proof (meta construct)))))))
    (testing "without evidence the record is emitted and steps exactly like the model"
      (binding [*err* (StringWriter.)] (defmachine! 'TodoUnit declaration {}))
      (let [construct (ns-resolve test-ns '->TodoUnit)]
        (is (= :missing (:hive.proof/currency (:hive/proof (meta construct)))))
        (doseq [[transition-id step] (:transitions compiled)
                state (:state-domain compiled)
                :let [method (ns-resolve test-ns (symbol (name transition-id)))]]
          (is (= (transition/step step state {}) (method (construct state) {}))
              (pr-str [transition-id state])))))
    (testing "the limit changed from 2 to 3 and not proven again"
      (let [changed {:domain (todo/spec "todo" {:limit 3}) :machine machine-id}
            stderr (StringWriter.)]
        (binding [*err* stderr]
          (defmachine! 'TodoStale changed {:evidence-file (.getPath file)}))
        (is (re-find #"WARNING:.*stale.*TodoStale" (str stderr)))
        (let [stamp (:hive/proof (meta (ns-resolve test-ns '->TodoStale)))]
          (is (= :stale (:hive.proof/currency stamp)))
          (is (every? #{:unproven} (map :status (vals (:invariants stamp))))))
        (let [data (try (defmachine! 'TodoRefused changed
                          {:evidence-file (.getPath file) :on-stale :error})
                        nil
                        (catch Exception e
                          (some #(when (:hive.proof/currency (ex-data %)) (ex-data %))
                                (take-while some? (iterate ex-cause e)))))]
          (is (= {:name 'TodoRefused :machine machine-id :hive.proof/currency :stale}
                 (select-keys data [:name :machine :hive.proof/currency]))))))))
