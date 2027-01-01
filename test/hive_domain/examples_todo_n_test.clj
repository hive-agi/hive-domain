(ns hive-domain.examples-todo-n-test
  "The todo machine for any number of entries: its moves against the three-slot
   DomainSpec of `hive-domain.examples.todo`, and its induction theorem, its
   twins and its runs through the real Ansatz kernel. A theorem counts only when
   the kernel re-checks the stored artifact, which also bounds its axioms."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.deadlock :as deadlock]
            [hive-domain.examples.todo :as todo]
            [hive-domain.examples.todo-n :as todo-n]
            [hive-domain.kernel-skip :as kernel]
            [hive-domain.proof :as proof]
            [hive-domain.tools :as tools]
            [hive-domain.transition :as transition])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]
           [java.util Random]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; --- the moves against the three-slot DomainSpec -----------------------------------

(defn- as-list
  "A state of the three-slot machine as a state of the list machine."
  [{:keys [slot-1 slot-2 slot-3] :as state}]
  (assoc (select-keys state [:next :live :done])
         :items (vec (remove #{:free} [slot-1 slot-2 slot-3]))))

(defn- list-step
  "What the list machine does where the three-slot machine has the transition
   `<move>-<r>`: an add of id r is the add of the list only when r is next."
  [moves state transition-id]
  (let [[_ move r] (re-matches #"(.+)-(\d)" (name transition-id))
        move (keyword move)
        r (parse-long r)]
    (when (or (not= :add move) (= r (:next state)))
      (todo-n/step moves todo/limit state [move (dec r)]))))

(defn- disagreements
  "The `[state transition]` pairs, over every reachable state of the compiled
   three-slot machine, at which the two machines do not take the same step."
  [moves]
  (let [machine (get-in (domain/compile-domain (todo/spec)) [:machines :todo/list])
        initial (get-in (todo/spec) [:machines :todo/list :initial])
        {:keys [states complete?]} (deadlock/reachable (assoc machine :initial initial))]
    (assert (and complete? (= todo-n/initial (as-list initial))))
    {:pairs (* (count states) (count (:transitions machine)))
     :different (vec (for [state states
                           [id declaration] (:transitions machine)
                           :when (not= (some-> (transition/step declaration state {}) as-list)
                                       (list-step moves (as-list state) id))]
                       [state id]))}))

(deftest the-moves-are-those-of-the-three-slot-domain-spec
  (is (= {:pairs (* 28 15) :different []} (disagreements todo-n/moves)))
  (testing "a twin that differs within three slots is seen"
    (doseq [twin [:over-limit :off-by-one :wrong-count :id-reuse :resurrect]]
      (is (seq (:different (disagreements (todo-n/twins twin)))) (name twin)))))

;; --- runs in Clojure ---------------------------------------------------------------

(defn- random-run
  "At most `length` allowed moves from the initial state, from `seed`."
  [moves limit length seed]
  (let [rng (Random. seed)]
    (loop [state todo-n/initial run []]
      (let [choices (vec (todo-n/choices moves limit state))]
        (if (or (= length (count run)) (empty? choices))
          run
          (let [choice (choices (.nextInt rng (count choices)))]
            (recur (todo-n/step moves limit state choice) (conj run choice))))))))

(defn- states-of [moves limit run]
  (reductions #(todo-n/step moves limit %1 %2) todo-n/initial run))

(deftest the-claim-holds-on-long-random-runs-and-each-twin-breaks-it
  (doseq [limit [0 1 2 7] seed (range 20)
          :let [states (states-of todo-n/moves limit (random-run todo-n/moves limit 60 seed))]]
    (is (every? #(todo-n/claim-holds? limit %) states) (str [limit seed])))
  (is (< 20 (apply max (map #(count (:items (last (states-of todo-n/moves 7 (random-run todo-n/moves 7 60 %)))))
                            (range 20))))
      "the runs hold far more entries than the three slots")
  (testing "the theorem of a twin is false: some run of it breaks the claim"
    (doseq [[twin moves] todo-n/twins]
      (is (some (fn [seed]
                  (some #(not (todo-n/claim-holds? 2 %))
                        (states-of moves 2 (random-run moves 2 20 seed))))
                (range 20))
          (name twin)))))

;; --- the kernel --------------------------------------------------------------------

(defn- live-kernel
  "`{:define :status}` over the live kernel, nil without it. `:define` installs
   definitions; `:status` proves a theorem and answers `:proven` only when the
   kernel re-checks its stored artifact."
  []
  (let [store (.toFile (Files/createTempDirectory "hive-domain-todo-n" (make-array FileAttribute 0)))]
    (when-let [ports (tools/ansatz-ports store)]
      (let [define! (tools/resolve-port 'hive-ansatz.ports/define!)
            env ((tools/resolve-port 'hive-ansatz.adapters.ansatz/live-env))
            {:keys [prove verify]} (proof/ansatz-backend ports)]
        {:define (fn [forms]
                   (when-let [failure (define! env forms)]
                     (throw (ex-info "the kernel refused a definition" failure))))
         :status (fn [theorem]
                   (let [{:keys [status error] :as certificate} (prove theorem)]
                     (if (= :proven status)
                       (if (true? (verify certificate)) :proven :not-re-checked)
                       [status (re-find #"omega failed" (str error))])))}))))

(deftest ^:kernel the-machine-is-proven-for-any-number-of-entries
  (if-let [{:keys [define status]} (live-kernel)]
    (let [p (str "todo_n" (System/nanoTime))]
      (define (todo-n/definitions p))
      (doseq [lemma (todo-n/lemmas p)]
        (is (= :proven (status lemma)) (str (:theorem lemma))))
      (define [(todo-n/relation p "Reach" todo-n/moves)])
      (testing "one theorem: any limit from 0 up, any number of entries, any run"
        (is (= :proven (status (todo-n/induction-theorem p "Reach" todo-n/moves)))))
      (testing "each twin is refused: the arithmetic of its case does not close"
        (doseq [[twin moves] todo-n/twins
                :let [machine (munge (name twin))]]
          (define [(todo-n/relation p machine moves)])
          (is (= [:refused "omega failed"]
                 (status (todo-n/induction-theorem p machine moves)))
              (name twin))))
      (testing "the relation is not empty: one entry removed, one open"
        (is (= :proven (status (todo-n/run-theorem
                                p "Reach" todo-n/moves 2
                                [[:add nil] [:add nil] [:complete 0] [:remove-done 0]]
                                "a_run")))))
      (testing "the kernel accepts what the Clojure step computes on random runs"
        (doseq [seed (range 6)
                :let [run (random-run todo-n/moves 3 10 seed)]]
          (is (= :proven (status (todo-n/run-theorem p "Reach" todo-n/moves 3 run
                                                     (str "random_run_" seed))))
              (pr-str run))))
      (testing "and refuses a state the machine does not reach that way"
        (let [run [[:add nil] [:add nil]]
              right (todo-n/run-theorem p "Reach" todo-n/moves 2 run "not_reached")
              other (todo-n/run-theorem p "Reach" todo-n/moves 2 (conj run [:complete 0]) "x")]
          (is (not= :proven (status (assoc right :prop (:prop other))))))))
    (kernel/skip! "the todo machine for any number of entries was not measured")))
