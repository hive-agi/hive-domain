(ns hive-domain.examples-todo-live-test
  "The todo example through the REAL hive-ansatz ports and Ansatz kernel.
   Each invariant is sent as its own batch of 16 inductive obligations (init
   and 15 steps), so the kernel environment of one batch is small. For a twin
   only the obligations of the defective transition are sent; a twin `check`
   refuses is lowered without it (`refused/compiled`). Without
   hive-ansatz and the kernel on the classpath every test says it measured
   nothing. A theorem name is installed in the kernel environment of the JVM,
   so each batch proves under fresh ids."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.examples.todo :as todo]
            [hive-domain.lower.ansatz :as lower]
            [hive-domain.proof :as proof]
            [hive-domain.refused-machine :as refused]
            [hive-domain.workspace :as workspace]
            [hive-domain.kernel-skip :as kernel]
            [hive-domain.evidence :as evidence]
            [hive-domain.evidence.joint :as joint]
            [clojure.string :as str])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- temp-dir ^java.io.File [prefix]
  (.toFile (Files/createTempDirectory prefix (make-array FileAttribute 0))))

(defn- fresh-run [] (str "todo" (System/nanoTime)))

(defn- backend []
  (some-> (workspace/ansatz-ports (temp-dir "hive-domain-todo-evidence"))
          proof/ansatz-backend))

(defn- skip [what]
  (kernel/skip! what "was not measured"))

(defn- obligations-of
  "The inductive obligations of the compiled `artifact` (ids under `run`) for
   invariant `label`, restricted to the transitions named in `transitions`
   when given."
  [artifact run label transitions]
  (let [wanted (set (map #(keyword run %) transitions))]
    (filter #(and (= (keyword run label) (:invariant %))
                  (or (empty? wanted) (contains? wanted (:transition %))))
            (vals (proof/machine-obligations artifact)))))

(defn- verdicts
  "Transition label (or \"init\") -> status for the obligations sent."
  [backend obligations]
  (into (sorted-map)
        (map (fn [o] [(if-let [t (:transition o)] (name t) "init")
                      (:status (proof/attempt backend o))]))
        obligations))

(defn- batch
  "One invariant of the correct machine as one kernel batch."
  [backend label]
  (let [run (fresh-run)]
    (verdicts backend (obligations-of (domain/compile-domain (todo/spec run)) run label []))))

(defn- full? []
  (= "true" (System/getProperty "hive.domain.todo.full")))

(defn- law-status
  "Kernel status of the plain law `label` of the compiled `artifact` under ids
   in `run`."
  [backend artifact run label]
  (:status (proof/attempt backend (get (proof/obligations artifact) (keyword run label)))))

(defn- step-status
  "Kernel status of the inductive step of invariant `label` at `transition`."
  [backend [run artifact] label transition]
  (first (vals (verdicts backend (obligations-of artifact run label [transition])))))

(def ^:private omega-limited
  "Invariants, beside the counting ones, with step obligations the kernel's
   omega does not close within its work budget (1000000) while all 27
   invariants are hypotheses; measured 2026-12-23 over all 432 obligations, 126
   of them, counting included. Every one is :error with 'omega work budget
   exhausted', none is refuted. The evaluator and the 28-state exploration hold
   them all."
  #{"free-is-unallocated-1" "free-is-unallocated-2" "done-le-live"
    "id-3-follows-a-removal"})

(defn- closes? [label]
  (not (or (omega-limited label) (re-find #"counts-slots" label))))

(deftest the-limit-is-proven-without-the-siblings-that-run-out-of-budget
  ;; A backend that answers as the kernel was measured to: the steps of the
  ;; invariants that do not close run out of budget, all else is proven.
  (let [artifact (domain/compile-domain (todo/spec "todo"))
        obligations (proof/machine-obligations artifact)
        exhausted? (fn [law]
                     (let [{:keys [invariant kind]} (get obligations law)]
                       (and (= :inductive-step kind) (not (closes? (name invariant))))))
        backend {:prove (fn [{:keys [law] :as lowered}]
                          (if (exhausted? law)
                            {:status :error :error "omega work budget exhausted"}
                            (assoc (select-keys lowered [:theorem :params :prop :tactics])
                                   :status :proven)))
                 :verify (constantly true)}
        bundle-of #(evidence/bundle (proof/prove! artifact backend %) {:module "todo"})
        ids (fn [labels] (sort (map #(keyword "todo" %) labels)))
        open (ids (remove closes? todo/invariant-labels))
        closed (ids (filter closes? todo/invariant-labels))]
    (is (= [20 7] (map count [open closed])))
    (testing "each of the other seven assumes those seven alone"
      (let [bundle (bundle-of nil)
            entries (get-in bundle [:machines :todo/list :invariants])
            certificates (map (:certificates bundle)
                              (mapcat (comp :obligations entries) closed))]
        (is (= #{:proven} (set (map (comp :status entries) closed))))
        (is (= #{:unproven} (set (map (comp :status entries) open))))
        (is (= #{[] closed} (set (map :assumes certificates))))
        (is (= [] (evidence/audit bundle)))))
    (testing "without the retry they are open, and prove prints what keeps them so"
      (let [bundle (bundle-of {:retry-limit 0})
            line (last (joint/open-lines bundle))]
        (is (= {:status :open :obligations 16 :assumes-unproven open
                :retry-stopped {:reason :retry-limit :limit 0 :spent 0 :needed 105}}
               (get-in bundle [:inductive :todo/list :todo/live-bounded])))
        (is (str/includes? line ":todo/live-bounded"))
        (is (str/includes? line "they assume"))
        (is (every? #(str/includes? line (str %)) open))))))

(deftest ^:kernel the-kernel-proves-the-limit-and-a-sample-of-step-laws
  ;; Default: a bounded sample (16 + 13 obligations, about 30 s). The full set,
  ;; 432 inductive obligations and 96 step laws, runs with the JVM property
  ;; -Dhive.domain.todo.full=true (measured: about 11 min of kernel time for
  ;; the inductive set, under 100 s for the step laws, sequential).
  (if-let [backend (backend)]
    (let [run (fresh-run)
          spec (todo/spec run)
          artifact (domain/compile-domain spec)
          laws (keys (todo/step-laws spec (keyword run "list")))
          sample (if (full?)
                   laws
                   (filter #(re-find #"\.(add-3|reopen-1)\.1$" (name %)) laws))]
      (testing "live-bounded, the limit, is inductive: init and 15 steps"
        (is (every? #{:proven} (vals (batch backend "live-bounded")))))
      (testing "the step laws: gone is final, ids never reused, frames, complete keeps live"
        (is (= (if (full?) 96 13) (count sample)))
        (doseq [law sample]
          (is (= :proven (law-status backend artifact run (name law))) (name law)))))
    (skip "the todo proofs")))

(deftest ^:kernel every-invariant-batch-in-full
  (if-let [backend (and (full?) (backend))]
    (doseq [label todo/invariant-labels
            :let [found (batch backend label)]]
      (if (closes? label)
        (is (every? #{:proven} (vals found)) label)
        (is (and (= :proven (get found "init")) (some #{:error} (vals found)))
            (str label " is omega-limited; if it now closes, move it out of omega-limited"))))
    (println "SKIP: the full invariant set runs only with -Dhive.domain.todo.full=true"
             "and the kernel on the classpath")))

(deftest ^:kernel each-twin-is-refused-at-its-defective-transition
  ;; Only the defective transition's obligations go to the kernel. A refusal
  ;; of an inductive step is :error; whether omega found a counterexample or
  ;; ran out of budget, the obligation is NOT proven, which is all a refusal
  ;; claims. The plain step laws refuse with omega's own 'could not derive'.
  ;; `check` passes :over-limit, whose headroom keeps the bad step inside the
  ;; type; it refuses the other three, whose defective step leaves the type
  ;; from a reachable state, so those are lowered without it.
  (if-let [backend (backend)]
    (let [twin (fn [t compile]
                 (let [run (fresh-run)
                       spec (todo/twin-spec t run)]
                   [run (compile spec) spec]))]
      (testing "over-limit: live-bounded is refused at add-3, live-le-allocated survives"
        (let [[run artifact] (twin :over-limit domain/compile-domain)]
          (is (= :error (step-status backend [run artifact] "live-bounded" "add-3")))
          (is (= :proven (step-status backend [run artifact] "live-le-allocated" "add-3")))))
      (testing "id-reuse: add-1 from a used slot breaks gone-is-final; next still never decreases"
        (let [[run artifact] (twin :id-reuse refused/exits-only)]
          (is (= :error (step-status backend [run artifact] "free-is-unallocated-2" "add-1")))
          (is (= :error (law-status backend artifact run "gone-is-final-1.add-1.1")))
          (is (= :proven (law-status backend artifact run "next-never-decreases.add-1.1")))))
      (testing "resurrect: reopen-1 from :gone breaks gone-is-final; done-le-live survives"
        (let [[run artifact] (twin :resurrect refused/exits-only)]
          (is (= :error (law-status backend artifact run "gone-is-final-1.reopen-1.1")))
          (is (= :proven (step-status backend [run artifact] "done-le-live" "reopen-1")))))
      (testing "narrow-type (vacuity control): the over-limit add is PROVEN when :live
                is typed 0..2. The step leaves the type, so the obligation closes
                vacuously. A twin that proves is a warning about the model: the
                kernel alone proves it, check refuses the machine at that step."
        (let [[run artifact spec] (twin :narrow-type refused/exits-only)]
          (is (= :proven (step-status backend [run artifact] "live-bounded" "add-3")))
          (is (= [{:transition (keyword run "add-3")
                   :state (zipmap [:slot-1 :slot-2 :slot-3 :next :live :done]
                                  [:open :open :free 3 2 0])}]
                 (map #(select-keys % [:transition :state]) (refused/exits spec)))))))
    (skip "the todo twins")))

(defn- if-spec
  "The todo spec of `run` with the single :if form of live-counts-slots added
   as the invariant live-counts-if."
  [run]
  (assoc-in (todo/spec run) [:laws (keyword run "live-counts-if")]
            {:kind :invariant :params {:state (keyword run "state")}
             :assert todo/live-counts-if :targets #{:ansatz}}))

(deftest the-single-law-count-with-if-lowers-to-the-kernel-fragment
  ;; Pinned before as {:status :unsupported :reason :unsupported-operator
  ;; :operator :if}. The kernel fragment lowers :if,
  ;; so the single-law count of live-counts-slots lowers like the eight
  ;; implications it replaces.
  (let [obligation (get (proof/obligations (domain/compile-domain (if-spec "todo")))
                        :todo/live-counts-if)
        lowered (lower/lower obligation)]
    (is (= :lowered (:status lowered))
        (pr-str (select-keys lowered [:status :reason :operator])))
    (is (some? (:prop lowered)))))

(defn- if-machine-spec
  "The todo spec of `run` whose machine holds live-counts-if in place of the
   eight live-counts-slots implications."
  [run]
  (let [replaced? #(re-find #"^live-counts-slots" (name %))]
    (-> (if-spec run)
        (update :laws #(into {} (remove (comp replaced? key)) %))
        (update-in [:machines (keyword run "list") :invariants]
                   #(conj (vec (remove replaced? %)) (keyword run "live-counts-if"))))))

(deftest ^:kernel the-kernel-proves-the-if-count-at-init-and-add-1
  ;; Measured 2026-12-04: init and add-1 :proven (about 18 s). add-3,
  ;; complete-2, remove-open-1 and reopen-3 end :error 'omega work budget
  ;; exhausted' with the other invariants as hypotheses, none refuted: the
  ;; count of hypotheses limits omega, not the :if form (see omega-limited).
  (if-let [backend (backend)]
    (let [run (fresh-run)
          spec (if-machine-spec run)
          obligations (obligations-of (domain/compile-domain spec) run "live-counts-if" [])]
      (is (= 16 (count obligations)))
      (is (= {"add-1" :proven "init" :proven}
             (verdicts backend (filter #(contains? #{nil (keyword run "add-1")} (:transition %))
                                       obligations)))))
    (skip "the :if count")))
