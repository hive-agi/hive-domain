(ns hive-domain.emit-recife-tlc-test
  "Run from a warm :recife-test REPL started after `mkdir -p classes`."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.emit.recife :as emit]
            [hive-domain.fs :as fs]
            [hive-domain.module :as module]
            [hive-domain.refused-machine :as refused]
            [hive-domain.transition :as transition]
            [hive-recife.core :as recife]
            [hive-recife.schema :as recife-schema]
            [malli.core :as m]
            [recife.core :as r]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private position-expr [:get [:var :state] :recife-fixture/position])
(def ^:private initial {:recife-fixture/position 0})
(def ^:private transition-id :recife-fixture/advance)
(def ^:private machine-id :recife-fixture/counter)

(def ^:private advance-declaration
  {:id transition-id
   :state :recife-fixture/state
   :input :recife-fixture/move
   ;; These are input values, not code to evaluate when the model is loaded.
   :input-domain '[forward [back to zero]]
   :state-domain (mapv #(hash-map :recife-fixture/position %) (range 3))
   :guard [:= [:var :input]
           [:if [:< position-expr 2] [:literal 'forward] [:literal '[back to zero]]]]
   :updates {:recife-fixture/position [:if [:< position-expr 2] [:+ position-expr 1] 0]}})

(defn- fixture-spec [declaration]
  {:domain/id :recife-fixture/v1
   :domain/version "1.0.0"
   :types {:recife-fixture/state {:schema [:map [:recife-fixture/position [:int {:min 0 :max 2}]]]}
           :recife-fixture/move {:schema (into [:enum] (:input-domain declaration))}}
   :operations {}
   :laws {:recife-fixture/bounded {:kind :invariant
                                  :params {:state :recife-fixture/state}
                                  :assert [:and [:<= 0 position-expr] [:<= position-expr 2]]
                                  :targets #{:recife}}
          :recife-fixture/eventually-high {:kind :liveness
                                          :params {:state :recife-fixture/state}
                                          :assert [:= position-expr 2]
                                          :targets #{:recife}}}
   :machines {machine-id {:state :recife-fixture/state
                          :initial initial
                          :commands {}
                          :transitions {transition-id declaration}
                          :invariants [:recife-fixture/bounded]
                          :liveness [:recife-fixture/eventually-high]}}})

(defn- reachable-states [{:keys [initial transitions] :as machine}]
  (let [moves (transition/moves machine)]
    (loop [seen #{initial}, frontier #{initial}]
      (if (empty? frontier)
        seen
        (let [fresh (set (for [state frontier
                               {:keys [transition input]} moves
                               :let [next-state (transition/step (get transitions transition)
                                                                 state input)]
                               :when (and next-state (not (contains? seen next-state)))]
                           next-state))]
          (recur (into seen fresh) fresh))))))

(defn- emit-refused!
  "`emit/emit!` for a module whose machine `check` refuses for a domain exit:
   the same components, written from the lowering alone."
  [module]
  (emit/emit-compiled! module (refused/exits-only (module/read-spec module)
                                                  {:facets [:recife]})))

(defn- emit-dead-end!
  "`emit/emit!` for a module whose machine `check` refuses for an undeclared
   dead end: the same components, written from the lowering alone, so the
   model checker is what reports the deadlock here."
  [module]
  (emit/emit-compiled! module (refused/compiled (module/read-spec module)
                                                #{:undeclared-dead-end}
                                                {:facets [:recife]})))

(defn- emit-and-load!
  ;; Use the ignored classes/ path for source too, so Recife can AOT-compile
  ;; the emitted namespace by name, not just evaluate a form in the test ns.
  ([fixture spec] (emit-and-load! fixture spec emit/emit!))
  ([fixture spec emit]
   (let [source-ns (symbol (str "hive-domain.recife-fixtures." (name fixture)))
         module {:name (name fixture)
                 :dir (java.io.File. "classes")
                 :config {:namespace source-ns :output-dir "."}}]
     (fs/write-text! (module/spec-file module)
                     (str (pr-str (list 'ns source-ns)) "\n"
                          (pr-str (list 'def 'spec spec)) "\n"))
     (let [[{:keys [namespace]}] (emit module)]
       (require namespace :reload)
       ((ns-resolve namespace 'model-spec))))))

(defn- check-model! [{:keys [init-state components]}]
  (r/run-model init-state (set components) {:run-local true :workers 1}))

(deftest emitted-explorer-matches-pure-reachability
  (let [spec (fixture-spec advance-declaration)
        expected (count (reachable-states (get-in spec [:machines machine-id])))
        emitted (emit-and-load! :passing spec)
        result (check-model! emitted)]
    (is (m/validate recife-schema/ModelSpec emitted))
    (is (= 3 expected))
    (is (= :ok (:trace result)) (pr-str result))
    (is (= expected (:distinct-states result)) (pr-str result))))

(deftest explicit-fairness-and-temporal-laws-load-and-pass-in-recife
  (let [spec (-> (fixture-spec (assoc advance-declaration :fairness :weak))
                 (assoc-in [:machines machine-id :transitions :recife-fixture/reset]
                           (assoc advance-declaration :id :recife-fixture/reset
                                  :input-domain '[[back to zero]] :fairness :strong))
                 (assoc-in [:laws :recife-fixture/response]
                           {:kind :leads-to :when [:= position-expr 0] :assert [:= position-expr 2]})
                 (assoc-in [:laws :recife-fixture/recur]
                           {:kind :always-eventually :assert [:= position-expr 0]})
                 (update-in [:machines machine-id :liveness]
                            into [:recife-fixture/response :recife-fixture/recur]))
        emitted (emit-and-load! :temporal spec)
        result (check-model! emitted)]
    (is (m/validate recife-schema/ModelSpec emitted))
    (is (= [:weak :weak :strong]
           (into [] (comp (filter #(= :recife.core/Fairness (type %))) (map :property))
                 (:components emitted))))
    (is (not-any? :recife/fairness (mapcat :operators (:components emitted)))
        "recife's own fairness compares the move record its VIEW hides")
    (is (= :ok (:trace result)) (pr-str result))
    (is (= 3 (:distinct-states result)) (pr-str result))))

(deftest enabled-domain-exit-is-a-tlc-invariant-violation
  (let [escape (assoc-in advance-declaration [:updates :recife-fixture/position]
                         [:+ position-expr 1])
        result (check-model! (emit-and-load! :escaping (fixture-spec escape) emit-refused!))
        {:keys [trace trace-info]} result]
    (is (= {:type :invariant
            :name :hive-domain.recife-fixtures.escaping.model.counter/hive-domain-stays-in-domain}
           (:violation trace-info))
        (pr-str result))
    (is (and (vector? trace)
             (true? (:hive-domain/left-domain (second (peek trace)))))
        (pr-str result))))

(def ^:private retry-machine :settlement/retry-machine)
(def ^:private retry-transition :settlement/retry)
(def ^:private writes [:get [:var :state] :settlement/writes])
(def ^:private attempts [:get [:var :state] :settlement/attempts])
(def ^:private retry-initial {:settlement/attempts 0 :settlement/writes 0})

(def ^:private retry-declaration
  {:id retry-transition
   :state :settlement/state
   :input :settlement/command
   :input-domain [0 1]
   :guard [:and [:= [:var :input] attempts] [:< attempts 2]]
   :updates {:settlement/attempts [:+ attempts 1]
             :settlement/writes [:if [:= writes 0] 1 writes]}})

(def ^:private retry-spec
  {:domain/id :settlement/v1
   :domain/version "1.0.0"
   :types {:settlement/state {:schema [:map {:closed true}
                                       [:settlement/attempts [:int {:min 0 :max 2}]]
                                       [:settlement/writes [:int {:min 0 :max 2}]]]}
           :settlement/command {:schema [:enum 0 1]}}
   :operations {}
   :laws {:settlement/at-most-one-write {:kind :invariant
                                        :params {:state :settlement/state}
                                        :assert [:<= writes 1]
                                        :targets #{:recife}}}
   :machines {retry-machine {:state :settlement/state
                             :initial retry-initial
                             :commands {}
                             :transitions {retry-transition retry-declaration}
                             :invariants [:settlement/at-most-one-write]
                             :terminal [:= attempts 2]
                             :liveness []}}})

(deftest settlement-retry-duplicate-write-violates-invariant
  (let [mutant (assoc-in retry-spec
                         [:machines retry-machine :transitions retry-transition
                          :updates :settlement/writes]
                         [:+ writes 1])
        ;; Settlement quiesces after the second attempt, its declared :terminal.
        run (fn [{:keys [init-state components opts]}]
              (r/run-model init-state (set components)
                           (merge {:run-local true :workers 1} opts)))
        good (recife/check! (emit-and-load! :settlement-idempotent retry-spec) run)
        bad (recife/check! (emit-and-load! :settlement-duplicate mutant) run)
        {:keys [counterexample trace-info]} (:details bad)
        machine #(get-in (domain/compile-domain % {:facets [:recife]})
                         [:machines retry-machine :recife :plan])
        safe-states (reachable-states (machine retry-spec))
        mutant-states (reachable-states (machine mutant))
        trace (mapv #(select-keys (:hive-domain/state %) [:settlement/attempts :settlement/writes])
                    (:states counterexample))]
    (is (= :ok (:status good)) (pr-str good))
    (is (= 3 (count safe-states) (get-in good [:details :distinct-states])) (pr-str good))
    (is (= :fail (:status bad)) (pr-str bad))
    (is (= :safety (:violation-type counterexample)) (pr-str bad))
    (is (= {:type :invariant
            :name :hive-domain.recife-fixtures.settlement-duplicate.model.retry-machine/settlement++at-most-one-write}
           (:violation trace-info))
        (pr-str bad))
    (is (= [{:settlement/attempts 0 :settlement/writes 0}
            {:settlement/attempts 1 :settlement/writes 1}
            {:settlement/attempts 2 :settlement/writes 2}]
           trace)
        (pr-str bad))
    (is (= mutant-states (set trace)))
    (is (= (conj (set (butlast trace)) {:settlement/attempts 2 :settlement/writes 1})
           safe-states))))

(def ^:private done-expr [:get [:var :state] :job/done])
(def ^:private level-expr [:get [:var :state] :job/level])

(def ^:private stuck-guard
  "finish guarded on level 3, which the [0,2] level never reaches."
  [:and [:not done-expr] [:= level-expr 3]])

(defn- job-spec
  "Counts to 2, then finish sets done; at done no move is enabled. `terminal`,
   when given, is the machine's declared :terminal."
  ([terminal] (job-spec [:and [:not done-expr] [:= level-expr 2]] terminal))
  ([finish-guard terminal]
   {:domain/id :job/v1
    :domain/version "1.0.0"
    :types {:job/state {:schema [:map {:closed true}
                                 [:job/done :boolean] [:job/level [:int {:min 0 :max 2}]]]}
            :job/input {:schema [:enum :go]}}
    :operations {}
    :laws {}
    :machines {:job/run
               (cond-> {:state :job/state :initial {:job/done false :job/level 0}
                        :commands {} :invariants [] :liveness []
                        :transitions
                        {:job/step {:id :job/step :state :job/state :input :job/input
                                    :input-domain [:go]
                                    :guard [:and [:not done-expr] [:< level-expr 2]]
                                    :updates {:job/level [:+ level-expr 1]}}
                         :job/finish {:id :job/finish :state :job/state :input :job/input
                                      :input-domain [:go]
                                      :guard finish-guard
                                      :updates {:job/done true}}}}
                 (some? terminal) (assoc :terminal terminal))}}))

(defn- check-with-opts! [{:keys [init-state components opts]}]
  (r/run-model init-state (set components) (merge {:run-local true :workers 1} opts)))

(defn- violation [result]
  (get-in result [:trace-info :violation :type]))

(deftest a-declared-terminal-state-is-an-accepted-end
  (let [emitted (emit-and-load! :job-declared (job-spec done-expr))
        result (check-with-opts! emitted)]
    (is (m/validate recife-schema/ModelSpec emitted))
    (is (= {:no-deadlock false} (:opts emitted)))
    (is (= :ok (:trace result)) (pr-str result))
    (is (= 4 (:distinct-states result)) (pr-str result))))

(deftest without-terminal-every-dead-end-is-a-deadlock
  (let [result (check-with-opts! (emit-and-load! :job-undeclared (job-spec nil) emit-dead-end!))]
    (is (= :deadlock (violation result)) (pr-str result))))

(deftest an-unintended-dead-end-is-reported-as-a-deadlock
  ;; Defect pinned by review: finish never fires, so the job is stuck at level
  ;; 2 with done false. Nothing declares that state terminal, so it is a
  ;; deadlock, never an accepted end.
  (let [result (check-with-opts! (emit-and-load! :job-dead-end (job-spec stuck-guard nil)
                                                 emit-dead-end!))]
    (is (= :deadlock (violation result)) (pr-str result))
    (is (= {:job/done false :job/level 2}
           (select-keys (:hive-domain/state (second (peek (:trace result)))) [:job/done :job/level]))
        (pr-str result))))

(deftest declaring-the-stuck-state-terminal-accepts-it
  (let [result (check-with-opts! (emit-and-load! :job-terminal-two
                                                 (job-spec stuck-guard [:= level-expr 2])))]
    (is (= :ok (:trace result)) (pr-str result))
    (is (= 3 (:distinct-states result)) (pr-str result))))

(deftest a-dead-end-beside-a-declared-terminal-state-is-still-a-deadlock
  (let [spec (assoc-in (job-spec [:and done-expr [:= level-expr 2]])
                       [:machines :job/run :transitions :job/jam]
                       {:id :job/jam :state :job/state :input :job/input :input-domain [:go]
                        :guard [:and [:not done-expr] [:= level-expr 0]]
                        :updates {:job/done true}})
        result (check-with-opts! (emit-and-load! :job-stuck-elsewhere spec emit-dead-end!))]
    (is (= :deadlock (violation result)) (pr-str result))
    (is (= {:job/done true :job/level 0}
           (select-keys (:hive-domain/state (second (peek (:trace result)))) [:job/done :job/level]))
        (pr-str result))))

(defn- fair-job-spec
  "`job-spec` ending at done, `law` its one liveness law, the transitions in
   `fair` weakly fair."
  [fair law]
  (let [machine [:machines :job/run]
        law (merge {:params {:state :job/state} :targets #{:recife}} law)]
    (reduce (fn [spec id] (assoc-in spec (conj machine :transitions id :fairness) :weak))
            (-> (job-spec done-expr)
                (assoc-in [:laws :job/law] law)
                (assoc-in (conj machine :liveness) [:job/law]))
            fair)))

(def ^:private lasso #{:stuttering :back-to-state})

(deftest a-terminal-state-meets-the-liveness-laws-that-hold-at-it-for-ever
  (doseq [[fixture law]
          [[:job-fair-eventually {:kind :liveness :assert done-expr}]
           [:job-fair-response {:kind :leads-to :when [:= level-expr 0] :assert done-expr}]
           [:job-fair-recurs {:kind :always-eventually :assert done-expr}]]]
    (testing (str (:kind law))
      (let [emitted (emit-and-load! fixture (fair-job-spec [:job/step :job/finish] law))
            result (check-with-opts! emitted)]
        (is (= {:no-deadlock false} (:opts emitted)))
        (is (= :ok (:trace result)) (pr-str result))
        (is (= 4 (:distinct-states result)) (pr-str result))))))

(deftest a-terminal-state-refutes-the-liveness-laws-that-fail-at-it
  (doseq [[fixture law]
          [[:job-fair-restart {:kind :leads-to :when done-expr :assert [:= level-expr 0]}]
           [:job-fair-level-recurs {:kind :always-eventually :assert [:= level-expr 0]}]]]
    (testing (str (:kind law))
      (let [result (check-with-opts!
                    (emit-and-load! fixture (fair-job-spec [:job/step :job/finish] law)))]
        (is (contains? lasso (violation result)) (pr-str result))
        (is (true? (:job/done (:hive-domain/state (second (peek (:trace result))))))
            (pr-str result))))))

(deftest a-declared-terminal-state-is-not-reached-without-fairness
  ;; :terminal accepts an end; it does not promise one.
  (let [result (check-with-opts!
                (emit-and-load! :job-unfair-finish
                                (fair-job-spec [:job/step] {:kind :liveness :assert done-expr})))]
    (is (contains? lasso (violation result)) (pr-str result))
    (is (= {:job/done false :job/level 2}
           (select-keys (:hive-domain/state (second (peek (:trace result)))) [:job/done :job/level]))
        (pr-str result))))

(def ^:private n-expr [:get [:var :state] :still/n])

(def ^:private still-spec
  "n in [0,0]; go needs n = 1, so nothing moves from the initial state, which
   is declared terminal."
  {:domain/id :still/v1 :domain/version "1.0.0"
   :types {:still/state {:schema [:map {:closed true} [:still/n [:int {:min 0 :max 0}]]]}
           :still/input {:schema [:enum :go]}}
   :operations {} :laws {}
   :machines {:still/run {:state :still/state :initial {:still/n 0}
                          :commands {} :invariants [] :liveness []
                          :terminal [:= n-expr 0]
                          :transitions {:still/go {:id :still/go :state :still/state
                                                   :input :still/input :input-domain [:go]
                                                   :guard [:= n-expr 1]
                                                   :updates {:still/n 0}}}}}})

(deftest an-initial-state-that-is-terminal-and-stuck-is-an-accepted-end
  (let [result (check-with-opts! (emit-and-load! :still-terminal still-spec))]
    (is (= :ok (:trace result)) (pr-str result))))

(deftest an-initial-state-that-is-stuck-but-not-terminal-is-a-deadlock
  (let [spec (assoc-in still-spec [:machines :still/run :terminal] [:= n-expr 1])
        result (check-with-opts! (emit-and-load! :still-undeclared spec emit-dead-end!))]
    (is (= :deadlock (violation result)) (pr-str result))))
