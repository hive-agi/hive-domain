(ns hive-domain.prove
  "The evidence a prove run gathers besides the kernel's certificates, as pure
   functions over injected ports.

   A port is a plain function, or `hive-domain.tools/unavailable`. The pipeline
   calls it, never looks for it:

     model-check port  `(fn [artifact machine-id])` -> a hive-recife
                       ModelCheckResult `{:status :ok|:fail|:skip :details ..}`
     mutant port       `(fn [compiled-machine])` -> unjustified guard mutants

   The model checker is recife through hive-recife (`hive-domain.recife-port`);
   nothing here parses TLC output or writes TLA+. A `:skip` result is never
   `:model-checked`: it is `:unproven` with a stable reason. An unavailable tool
   is recorded under `:tools` with its reason, never as a pass."
  (:require [hive-domain.emit.component-names :as names]
            [hive-domain.evidence :as evidence]
            [hive-domain.model :as model]
            [hive-domain.stage :as stage]
            [hive-domain.tools :as tools]
            [malli.core :as m]
            [hive-domain.mutate :as mutate]
            [hive-domain.mutate.negate :as negate]
            [hive-domain.lasso :as lasso]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; -----------------------------------------------------------------------------
;; Promote: a ModelCheckResult as bundle data (pure)
;; -----------------------------------------------------------------------------

(defn- checked-laws
  [artifact id]
  (let [declared (get-in artifact [:domain :machines id])]
    (vec (distinct (concat (:invariants declared) (:liveness declared))))))

(def ^:private unavailable-reasons
  "Skip reasons that mean the checker could not run at all."
  #{:recife-absent :hive-recife-absent :no-components :no-result})

(defn- skip-reason
  [{:keys [reason]}]
  (if (contains? unavailable-reasons reason) :tool-unavailable :tlc-error))

(defn violated-components
  "The recife components a `:fail` result's `details` name as violated, as
   qualified keywords `<lowered-ns>/<component-name>`. The one place the result
   shape is read: hive-recife 0.2.1 names one under
   `[:trace-info :violation :name]`."
  [details]
  (vec (keep #(when (keyword? %) %) [(get-in details [:trace-info :violation :name])])))

(defn- attribution
  "`{:violated law-ids :unattributed raw-names}` of `details` through the
   lowering's `component->law` table. A name not in the table is never a law.
   TLC does not name the law an endless run refutes: those are the checked
   temporal laws that are false on the run (`lasso/refuted-laws`), or the
   machine's only liveness law. Never a guess among several."
  [{:keys [liveness temporal laws component->law]} details]
  (let [by-identifier (update-keys component->law names/identifier)
        law-of (comp by-identifier names/identifier name)
        named (violated-components details)
        named-laws (vec (distinct (keep law-of named)))
        counterexample (:counterexample details)
        endless? (and (empty? named) (= :liveness (:violation-type counterexample)))
        refuted (when endless?
                  (filterv (set laws) (lasso/refuted-laws temporal counterexample)))
        ;; only the component name: the lowered namespace embeds a run id,
        ;; and a bundle must read the same on a re-run
        unknown (mapv name (remove law-of named))]
    {:violated (cond (seq named-laws) named-laws
                     (seq refuted) refuted
                     (and endless? (= 1 (count liveness))) (vec liveness)
                     :else [])
     :unattributed unknown}))

(defn- counterexample-of
  "The replayable part of a counterexample. `:loop-to` is the index of the state
   an endless run goes back to."
  [{:keys [counterexample]}]
  (select-keys counterexample [:violation-type :length :states :loop-to]))

(def ^:private cutting-flags
  "TLC flags that explore a part of the state space, as passed in `:tlc-args`."
  #{"-simulate" "-depth" "-generate"})

(defn- bounded-options?
  "True when `options` cut the search, by a recife key or a raw TLC flag."
  [options]
  (boolean (or (some #(contains? options %) [:depth :simulate :generate])
               (some cutting-flags (:tlc-args options)))))

(defn- run-part
  "The options a run used, and whether they cut the search: a depth or a
   simulation explores a part of the state space, whether asked for by a
   recife option or by `:tlc-args`. No options, no claim."
  [options]
  (when (map? options)
    {:options options :bounded? (bounded-options? options)}))

(defn- ok-entry
  [{:keys [laws]} {:keys [distinct-states]} options]
  (when (pos-int? distinct-states)
    (merge {:verdict :ok :distinct-states distinct-states :laws laws} (run-part options))))

(defn- fail-entry
  [{:keys [laws] :as checked} details options]
  (let [{:keys [violated unattributed]} (attribution checked details)]
    (cond-> (merge {:verdict :violated :laws laws
                    :counterexample (counterexample-of details)}
                   (run-part options))
      (seq violated) (assoc :violated violated)
      (seq unattributed) (assoc :unattributed unattributed))))

(defn outcome
  "What one machine's ModelCheckResult `result` gives the bundle:
   `{:entry :failure :tool}`. `:entry` is the `:model-checks` entry (an `:ok`
   without a state count is none; a `:fail` keeps its counterexample and the
   laws it names, from which the bundle derives the failure pairs), `:failure`
   the stable pair when the run gave no verdict, `:tool` a `:tools` report
   when the checker did not run. `checked` is `{:laws :liveness
   :component->law}`: the checked laws, the machine's liveness laws and the
   lowering's component table. `:options` of `result` are the recife options
   the run used."
  [machine checked {:keys [status details options]}]
  (case status
    :ok (let [entry (ok-entry checked details options)]
          (if entry
            {:entry entry}
            {:failure {:subject {:machine machine} :reason :tlc-error}}))
    :fail {:entry (fail-entry checked details options)}
    (if (= :tool-unavailable (skip-reason details))
      {:tool {:status :unavailable
              :reason (str "recife: " (name (or (:reason details) :unavailable)))}}
      {:failure {:subject {:machine machine} :reason :tlc-error}})))

(defn- checked
  "The ModelCheckResult `call` answers for machine `id` and what follows it. A
   port that throws (recife refuses a model it cannot run) or runs past its
   bound gave no verdict: `:skip` with `:tlc-error`."
  [call artifact id & more]
  (try (apply call artifact id more)
       (catch Exception _ {:status :skip :details {:reason :tlc-error}})))

(defn- collision-failures
  "One `:identifier-collision` pair per law of `refusal`."
  [id refusal]
  (mapv (fn [law] {:subject {:machine id :law law} :reason :identifier-collision})
        (:laws refusal)))

(defn- takes-excluded?
  "True when port `check` accepts the excluded laws as a third argument: a
   variadic function, or one with a 3-arity. Asked of the function itself, so
   an ArityException raised INSIDE a 3-arity port is a failed re-check, not
   a port without one."
  [check]
  (or (instance? clojure.lang.RestFn check)
      (boolean (some (fn [^java.lang.reflect.Method method]
                       (and (= "invoke" (.getName method)) (= 3 (.getParameterCount method))))
                     (.getDeclaredMethods (class check))))))

(defn- rechecked
  "The `outcome` of a re-check of machine `id` without the laws `entry`
   refuted, or nil: TLC stops at the first violation, so the other laws of
   that run gave no verdict. Only a port that takes the excluded laws
   (`(check artifact id excluded)`) re-checks; one that does not is no
   re-check. A port that throws gave no verdict."
  [{:keys [check call artifact] :as context} id {:keys [verdict violated]}]
  (let [remaining (vec (remove (set violated) (:laws context)))]
    (when (and (= :violated verdict) (seq violated) (seq remaining) (takes-excluded? check))
      (outcome id (assoc context :laws remaining) (checked call artifact id violated)))))

(defn- recheck-failures
  "The pairs a re-check of machine `id` leaves: `:tlc-error` when it gave no
   verdict (a skip, a throw, a checker gone), `:tlc-violation` on the machine
   when it found a violation no law owns (a deadlock, an unknown name)."
  [id {:keys [entry failure tool]}]
  (cond-> []
    failure (conj failure)
    tool (conj {:subject {:machine id} :reason :tlc-error})
    (and (= :violated (:verdict entry)) (empty? (:violated entry)))
    (conj {:subject {:machine id} :reason :tlc-violation})))

(defn- with-recheck
  "`result` with what the re-check `recheck` of machine `id` gives: its entry
   under `:recheck`, and every pair it leaves, so no residue of the re-check
   is dropped without a trace."
  [id result recheck]
  (let [again (some-> (:entry result) recheck)
        failures (when again (recheck-failures id again))]
    (cond-> result
      (:entry again) (assoc-in [:entry :recheck] (:entry again))
      (seq failures) (update :failures (fnil into []) failures))))

(defn- ran
  "The outcome of machine `id`. A model the lowering refuses (two laws yield
   one component identifier) is not run: each colliding law is a failure.
   `checker` is the port as `:check` and, under its bound, as `:call`."
  [artifact checker id]
  (let [plan (model/plan (get-in artifact [:machines id]))
        law-ids (names/plan-law-ids plan)]
    (if-let [refusal (names/refusal law-ids)]
      {:failures (collision-failures id refusal)}
      (let [context {:laws (checked-laws artifact id)
                     :liveness (get-in artifact [:domain :machines id :liveness])
                     :temporal (:liveness plan)
                     :component->law (:component->law (names/table law-ids))}]
        (with-recheck id (outcome id context (checked (:call checker) artifact id))
          #(rechecked (merge context checker {:artifact artifact}) id %))))))

(defn- report
  "`:failures` carries only the runs that gave no verdict, and `:tools` says the
   checker was unavailable at most once: a verdict's failure pairs are derived
   from the bundle's own entries."
  [ran-by-machine]
  (let [tool (some :tool (vals ran-by-machine))]
    {:tools {:recife (or tool {:status :ran})}
     :model-checks (into (sorted-map)
                         (keep (fn [[id {:keys [entry]}]] (when entry [id entry])))
                         ran-by-machine)
     :failures (into [] (mapcat (fn [[_ {:keys [failure failures]}]]
                                  (cond-> (vec failures) failure (conj failure))))
                     ran-by-machine)}))

(defn- staged-check
  "`check` as a function that runs each call as the `:model-check` stage of
   `stages`, its overrun naming the machine. All calls share one gate: TLC
   keeps process-wide state, so no run starts beside an abandoned one."
  [stages check]
  (let [plan (assoc stages :gate (stage/gate))]
    (fn [artifact id & more]
      (stage/run (assoc plan :subject {:machine id}) :model-check
                 #(apply check artifact id more)))))

(defn model-checks
  "The model-check part of a bundle's data for `artifact`: `:model-checks`,
   `:tools` and the `:failures` that are no verdict. `check` is a port or
   `unavailable`; an unavailable checker is one `:tools` report, and the bundle
   derives its single `:tool-unavailable` failure from it. Each run is a stage
   of `stages` (a plan of `hive-domain.stage/run`): one past its bound gave no
   verdict, `:tlc-error`, never a pass."
  ([artifact check]
   (model-checks artifact check nil))
  ([artifact check stages]
   (if (tools/unavailable? check)
     {:tools {:recife {:status :unavailable :reason (:reason check)}}}
     (let [checker {:check check :call (staged-check stages check)}]
       (report (into (sorted-map)
                     (map (fn [id] [id (ran artifact checker id)]))
                     (keys (:machines artifact))))))))

;; -----------------------------------------------------------------------------
;; Mutants
;; -----------------------------------------------------------------------------

(defn- mutant-report
  "The report of one `machine`, as `mutants` describes it."
  [machine check]
  (let [{:keys [unjustified domain-exits negated]} (negate/report machine check)
        {:keys [unjustified equivalent refusal]} (negate/classify machine unjustified)]
    (evidence/mutant-report machine unjustified equivalent domain-exits
                            {:refusal refusal :negated negated})))

(defn mutants
  "Machine id -> mutant report of `artifact`, `check` being the mutant port
   (`hive-domain.mutate/unjustified`). Its survivors are split by
   `mutate.negate/classify`: a drop of a constant-true guard is `:equivalent`
   `:constant-true-guard`, the ones equivalent modulo stuttering are reported as
   `:equivalent` `:stutter-only`, the rest stay `:unjustified`. The ORIGINAL
   machine's own reachable domain exits are reported beside them
   (`mutate/report`), so a report never reads clean while the machine itself
   has a reachable state with no successor. The negate mutants (each
   transition disabled) are reported under `:negated` (`mutate.negate/negated`).

   When `mutate/classify` refuses the classification (an original that
   explores no move between distinct states), its `:refusal` is carried into
   the report by name, and every survivor stays `:unjustified`: a refusal
   explains why nothing was found equivalent, and is never a pass."
  [artifact check]
  (into (sorted-map)
        (map (fn [[id machine]] [id (mutant-report machine check)]))
        (:machines artifact)))

(defn- mutant-checks
  "`mutants` as bundle data, the report of each machine a stage of `stages`. A
   machine whose stage ran past its bound has no report and one
   `:mutant-error` failure: a check that did not end is never a clean one."
  [artifact check stages]
  (let [answered (fn [[id machine]]
                   (try {:mutants [id (stage/run (assoc stages :subject {:machine id}) :mutants
                                                 #(mutant-report machine check))]}
                        (catch clojure.lang.ExceptionInfo error
                          (when-not (stage/overrun-of error) (throw error))
                          {:failure {:subject {:machine id} :reason :mutant-error}})))
        rows (mapv answered (:machines artifact))
        failures (into [] (keep :failure) rows)]
    (cond-> {:mutants (into (sorted-map) (keep :mutants) rows)}
      (seq failures) (assoc :failures failures))))

;; -----------------------------------------------------------------------------
;; Pipeline
;; -----------------------------------------------------------------------------

(defn- merged
  [& parts]
  (apply merge-with (fn [a b] (if (map? a) (merge a b) (into a b))) parts))

(defn- claiming
  "Model-check `entry` (and its `:recheck`) claiming only the laws in `own`."
  [own entry]
  (let [narrow (fn [e]
                 (let [e (update e :laws #(filterv own %))
                       violated (filterv own (:violated e))]
                   (if (seq violated) (assoc e :violated violated) (dissoc e :violated))))]
    (cond-> (narrow entry) (:recheck entry) (update :recheck narrow))))

(defn- bounded
  "The supplied `data`, each part bounded to what `artifact` declares: a
   model-check, mutant or conformance entry of a declared machine only, a test
   of a declared law only, and a model check claims only the laws its machine
   checks. A merged result never claims more than its parts."
  [artifact data]
  (let [machines (set (keys (:machines artifact)))
        laws (set (keys (:laws artifact)))
        by-id (fn [m ids] (into (sorted-map) (filter (comp ids key)) m))
        checks (fn [m] (into (sorted-map)
                             (keep (fn [[id entry]]
                                     (when (machines id)
                                       [id (claiming (set (checked-laws artifact id)) entry)])))
                             m))]
    (cond-> data
      (contains? data :model-checks) (update :model-checks checks)
      (contains? data :mutants) (update :mutants by-id machines)
      (contains? data :conformance) (update :conformance by-id machines)
      (contains? data :tests) (update :tests by-id laws))))

(defn gather
  "The bundle data `artifact` earns from the supplied ports. Ports are read from
   `ports` (`:model-check`, `:mutants`); one that is absent is not run and not
   recorded. `:stages` beside them is the plan (`hive-domain.stage/run`) whose
   bounds they run under. Everything else in `data` is passed through, bounded to the ids
   the artifact declares (`bounded`), and a supplied `:tools` or `:failures`
   is kept beside the ones gathered.

   When a `:model-check` port is given, its runs are the only model checks:
   a supplied entry for a machine whose run gave no verdict (or whose checker
   was unavailable) is dropped, never kept as if the run had passed."
  [artifact ports data]
  (merged (cond-> (bounded artifact (select-keys data [:model-checks :mutants :tests :seeds
                                                       :conformance :tools :failures
                                                       :versions]))
            (contains? ports :model-check) (dissoc :model-checks))
          (when (contains? ports :model-check)
            (model-checks artifact (:model-check ports) (:stages ports)))
          (when-let [check (:mutants ports)]
            (mutant-checks artifact check (:stages ports)))))

(m/=> violated-components [:=> [:cat :map] [:vector :keyword]])
(m/=> outcome [:=> [:cat :qualified-keyword :map :map] :map])
(m/=> model-checks [:function
                    [:=> [:cat :map :any] :map]
                    [:=> [:cat :map :any [:maybe :map]] :map]])
(m/=> mutants [:=> [:cat :map ifn?] :map])
(m/=> gather [:=> [:cat :map :map :map] :map])
