(ns hive-domain.deadlock-test
  "Declared terminal states: the pure dead-end lint, the stateful lowering and
   the hashes. The same three cases run live through recife in
   test-recife/hive_domain/emit_recife_tlc_test.clj."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.deadlock :as deadlock]
            [hive-domain.evidence :as evidence]
            [hive-domain.expr :as expr]
            [hive-domain.machine :as machine]
            [hive-domain.stateful :as lowering]
            [hive-test.stateful :as stateful]
            [hive-domain.emit.recife :as emit]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private done [:get [:var :state] :job/done])
(def ^:private level [:get [:var :state] :job/level])
(def ^:private stuck-guard [:and [:not done] [:= level 3]])

(defn- job-spec
  ([terminal] (job-spec [:and [:not done] [:= level 2]] terminal))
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
                                    :guard [:and [:not done] [:< level 2]]
                                    :updates {:job/level [:+ level 1]}}
                         :job/finish {:id :job/finish :state :job/state :input :job/input
                                      :input-domain [:go] :guard finish-guard
                                      :updates {:job/done true}}}}
                 (some? terminal) (assoc :terminal terminal))}}))

(def ^:private stuck-elsewhere
  "Declared end done at level 2; jam strands the job at done, level 0."
  (assoc-in (job-spec [:and done [:= level 2]])
            [:machines :job/run :transitions :job/jam]
            {:id :job/jam :state :job/state :input :job/input :input-domain [:go]
             :guard [:and [:not done] [:= level 0]] :updates {:job/done true}}))

(defn- undeclared [spec]
  (get-in (domain/check spec) [:undeclared-dead-ends :job/run]))

(defn- pure-violations
  "Stateful-check violations of `spec`'s machine. `compile-unchecked`: a spec
   with an undeclared dead end is refused by `check`, and the lowering is
   what is studied here."
  [spec]
  (let [compiled (get-in (domain/compile-unchecked (domain/normalize spec) {:facets [:recife]})
                         [:machines :job/run])
        result (stateful/check (lowering/machine compiled))]
    (mapv (juxt :invariant :state) (:invariant-violations result))))

(def ^:private dead-end-law lowering/no-undeclared-dead-end)

(deftest the-reviewers-stuck-job-is-an-undeclared-dead-end
  (is (= {:states [{:job/done false :job/level 2}] :explored 3 :limit 10000 :complete? true :status :explored}
         (undeclared (job-spec stuck-guard nil))))
  (is (= [[dead-end-law {:job/done false :job/level 2}]]
         (pure-violations (job-spec stuck-guard nil)))))

(deftest declaring-the-stuck-state-terminal-accepts-it
  (let [spec (job-spec stuck-guard [:= level 2])]
    (is (= [] (:states (undeclared spec))))
    (is (= [{:job/done false :job/level 2}]
           (:states (deadlock/dead-ends (get-in (domain/compile-domain spec {:facets [:recife]})
                                                [:machines :job/run :recife :plan])))))
    (is (= [] (pure-violations spec)))))

(deftest a-dead-end-beside-a-declared-terminal-state-is-reported
  (is (= [{:job/done true :job/level 0}] (:states (undeclared stuck-elsewhere))))
  (is (= [[dead-end-law {:job/done true :job/level 0}]] (pure-violations stuck-elsewhere))))

(deftest without-terminal-every-dead-end-is-undeclared
  (is (= [{:job/done true :job/level 2}] (:states (undeclared (job-spec nil)))))
  (is (= [] (:states (undeclared (job-spec done))))))

(deftest a-self-loop-is-no-step
  (let [spec (assoc-in (job-spec stuck-guard nil) [:machines :job/run :transitions :job/idle]
                       {:id :job/idle :state :job/state :input :job/input :input-domain [:go]
                        :guard [:= level 2] :updates {:job/level level}})]
    (is (= [{:job/done false :job/level 2}] (:states (undeclared spec))))))

(deftest terminal-reads-the-state-only
  (let [{:keys [valid? errors]} (domain/check (job-spec [:get [:var :input] :x]))]
    (is (false? valid?))
    (is (= [{:kind :machine :subject [:job/run :terminal] :reason :unknown-variable
             :expression [:var :input] :known [:state]}]
           errors)))
  (is (false? (:valid? (domain/check (job-spec [:mystery 1 2]))))))

(deftest a-non-boolean-terminal-is-never-terminal
  ;; :job/level is an integer: a typo for a comparison. 0 is truthy in
  ;; Clojure, so read as truthy it would accept every dead end.
  (let [machine {:terminal level}]
    (is (false? (deadlock/terminal? machine {:job/done false :job/level 0})))
    (is (false? (deadlock/terminal? machine {:job/done false :job/level 2}))))
  (is (true? (deadlock/terminal? {:terminal [:= level 2]} {:job/level 2}))))

(deftest an-unbound-terminal-path-is-never-terminal
  ;; A fault reaches `terminal?` as a fault, not as a truthy map: a terminal
  ;; predicate naming an undeclared path never silences a dead end.
  (let [machine {:terminal [:> [:var :missing] 0]}]
    (is (expr/fault? (expr/evaluate (:terminal machine) {:state {:job/level 2}})))
    (is (false? (deadlock/terminal? machine {:job/level 2})))
    (is (false? (deadlock/terminal? machine {:job/level 0})))
    (testing "a declared path bound to nil is decided by the rule, not the fault"
      (is (false? (deadlock/terminal? {:terminal [:get [:var :state] :ok]}
                                      {:ok nil})))
      (is (true? (deadlock/terminal? {:terminal [:get [:var :state] :ok]}
                                     {:ok true}))))))

(deftest a-non-boolean-terminal-does-not-finish-the-recife-processes
  (let [done-fn #(assoc % :pc :done)
        db {:job/done false :job/level 2}
        machine {:transitions {} :terminal level}]
    (is (= db (emit/finish-at-terminal machine done-fn db db)))
    (is (= :done (:pc (emit/finish-at-terminal (assoc machine :terminal [:= level 2])
                                               done-fn db db))))))

(deftest a-non-boolean-terminal-is-refused-by-name
  (let [{:keys [valid? errors undeclared-dead-ends]} (domain/check (job-spec stuck-guard level))]
    (is (false? valid?))
    (is (nil? undeclared-dead-ends))
    ;; Typed by check-machine: no state is evaluated to find it.
    (is (= [{:kind :machine :subject [:job/run :terminal] :reason :terminal-not-boolean
             :terminal level :found :int}]
           errors))))

(def ^:private n-expr [:get [:var :state] :still/n])

(def ^:private still-spec
  "n in [0,0]; go needs n = 1, so nothing moves from the initial state, which
   is declared terminal. The recife side runs in emit_recife_tlc_test.clj."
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
  (is (= {:states [] :explored 1 :limit 10000 :complete? true :status :explored}
         (get-in (domain/check still-spec) [:undeclared-dead-ends :still/run])))
  (is (= [{:still/n 0}]
         (get-in (domain/check (assoc-in still-spec [:machines :still/run :terminal] [:= n-expr 1]))
                 [:undeclared-dead-ends :still/run :states]))))

(deftest every-machine-has-a-dead-end-entry
  (testing "a machine with no transitions is named, not omitted"
    (is (= {:status :not-explored :reason :no-transitions}
           (get-in (domain/check (assoc-in still-spec [:machines :still/run :transitions] {}))
                   [:undeclared-dead-ends :still/run]))))
  (testing "a machine whose state domain is refused is named with the reason"
    (let [entry (get-in (domain/check (assoc-in still-spec [:types :still/state :schema]
                                                [:map {:closed true} [:still/n :int]]))
                        [:undeclared-dead-ends :still/run])]
      (is (= :not-explored (:status entry)))
      (is (= :unsupported-state-domain (:reason entry)))
      (is (not (contains? entry :states)))))
  (testing "an explored machine says so"
    (is (= :explored (get-in (domain/check still-spec) [:undeclared-dead-ends :still/run :status])))))

(deftest an-exploration-cut-short-is-marked-incomplete
  (let [entry (get-in (domain/check (job-spec stuck-guard nil) {:exploration-limit 2})
                      [:undeclared-dead-ends :job/run])]
    (is (= :incomplete (:status entry)))
    (is (false? (:complete? entry)))
    (is (= 2 (:limit entry)))
    (is (= [] (:states entry)) "the stuck state at level 2 lies past the limit")))

(deftest an-exhaustive-exploration-refuses-an-undeclared-dead-end
  (let [{:keys [valid? errors warnings undeclared-dead-ends]} (domain/check (job-spec stuck-guard nil))]
    (is (false? valid?))
    (is (= [{:kind :undeclared-dead-end :subject [:job/run :dead-end] :reason :undeclared-dead-end
             :states [{:job/done false :job/level 2}] :exhaustive? true :explored 3 :limit 10000}]
           errors))
    (is (= [] warnings))
    (is (= [{:job/done false :job/level 2}] (get-in undeclared-dead-ends [:job/run :states]))
        "the exploration that found it is still reported"))
  (testing "a dead end beside a declared terminal state is refused by name"
    (is (= [[[:job/run :dead-end] [{:job/done true :job/level 0}]]]
           (mapv (juxt :subject :states) (:errors (domain/check stuck-elsewhere))))))
  (testing "compile-domain refuses it, naming the machine"
    (let [data (ex-data (try (domain/compile-domain (job-spec stuck-guard nil))
                             (catch clojure.lang.ExceptionInfo e e)))]
      (is (= :hive-domain/invalid (:error data)))
      (is (= [[:job/run :dead-end]] (mapv :subject (:errors data)))))))

(deftest a-declared-terminal-dead-end-is-valid
  (let [{:keys [valid? errors warnings]} (domain/check (job-spec stuck-guard [:= level 2]))]
    (is (true? valid?))
    (is (= [] errors))
    (is (= [] warnings)))
  (is (true? (:valid? (domain/check still-spec)))))

(deftest a-bounded-exploration-warns-of-a-dead-end-without-failing
  ;; limit 3: the first layer {f,1} {t,0} fits, the second ({f,2}) does not;
  ;; {t,0} is stuck and the declared end is done at level 2
  (let [{:keys [valid? errors warnings exploration]} (domain/check stuck-elsewhere {:exploration-limit 3})]
    (is (true? valid?))
    (is (= [] errors))
    (is (= [{:kind :undeclared-dead-end :subject [:job/run :dead-end] :reason :undeclared-dead-end
             :states [{:job/done true :job/level 0}] :exhaustive? false :explored 3 :limit 3}]
           warnings))
    (is (= {:status :partial :incomplete [:job/run]} exploration))))

(deftest a-spec-with-terminates-is-told-what-replaced-it
  (let [spec (assoc-in (job-spec nil) [:machines :job/run :terminates?] true)
        expected {:kind :terminates-removed
                  :path [:machines :job/run :terminates?]
                  :message (str ":terminates? was removed; declare :terminal, an expression"
                                " over the state that holds exactly in the intended end states")}]
    (is (= expected (first (:errors (domain/check spec)))))
    (is (= expected (first (:errors (ex-data (try (domain/compile-domain spec)
                                                  (catch clojure.lang.ExceptionInfo e e)))))))))

(defn- restarting
  "`job-spec` with `terminal` and a reset from done back to level 0: the job
   never stops, so it has no dead end and `check` accepts it with any
   `:terminal`, absent included."
  [terminal]
  (assoc-in (job-spec terminal) [:machines :job/run :transitions :job/reset]
            {:id :job/reset :state :job/state :input :job/input :input-domain [:go]
             :guard done :updates {:job/done false :job/level 0}}))

(deftest terminal-is-part-of-both-hashes
  (let [specs [(restarting nil) (restarting done) (restarting [:= level 2])]
        declaration #(hash-map :domain % :machine :job/run)]
    (testing "absent, present and a different expression hash apart"
      (is (= 3 (count (set (map evidence/spec-hash specs)))))
      (is (= 3 (count (set (map (comp machine/declaration-hash declaration) specs))))))))

(deftest the-recife-plan-carries-terminal
  (is (= done (get-in (domain/compile-domain (job-spec done) {:facets [:recife]})
                      [:machines :job/run :recife :plan :terminal])))
  ;; without :terminal the done state is an undeclared dead end, which check
  ;; refuses; the lowering is studied through compile-unchecked
  (is (not (contains? (get-in (domain/compile-unchecked (domain/normalize (job-spec nil))
                                                        {:facets [:recife]})
                              [:machines :job/run :recife :plan])
                      :terminal))))
