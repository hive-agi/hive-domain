(ns hive-domain.glue.driver
  "Single-owner JVM interpreter for a checked glue plan. Effects run only on
   the runtime's dispatch worker; commands and the independent tick never run
   transport. See doc/glue.md for the trust boundary and journal protocol."
  (:require [hive-domain.glue :as glue]
            [hive-domain.glue.data :as data]
            [hive-domain.glue.fault :as fault]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private remedies
  "What to do about a runtime key that an earlier version took."
  {:failure-paths (str "A failure route is part of its :glue row now: write it there as"
                       " :failure {:transition .. :input ..} and regenerate.")})

(defn- invalid! [reason data]
  (throw (ex-info (str "Invalid glue driver: " (name reason) " " (pr-str data)
                       (some->> (remedies (:key data)) (str ". ")))
                  (assoc data :error ::invalid :reason reason))))

(def ^:private runtime-keys
  "Each runtime key with what its value must be."
  {:leaves map?
   :timeout-ns #(and (int? %) (pos? %))
   :clock #(or (nil? %) (fn? %))
   :report #(or (nil? %) (fn? %))
   :redact-refused #(or (nil? %) (fn? %))})

(defn- checked-leaves [effectful leaves]
  (let [required (into #{} (map (comp :effect val)) effectful)]
    (doseq [[id {:keys [effect]}] effectful
            :let [leaf (get leaves effect)]]
      ;; A var could be rebound after construction: pass the function itself.
      (when (var? leaf)
        (invalid! :leaf-is-a-var {:transition id :effect effect :var leaf}))
      (when-not (fn? leaf)
        (invalid! :missing-leaf {:transition id :effect effect})))
    (when-let [extra (first (remove required (keys leaves)))]
      (invalid! :extra-leaf {:effect extra}))
    (select-keys leaves required)))

(defn- checked-runtime
  [{:keys [manifest]} {:keys [leaves timeout-ns clock report redact-refused] :as runtime}]
  (when-not (map? runtime) (invalid! :bad-runtime {:key :runtime}))
  (when-let [key (or (first (remove runtime-keys (keys runtime)))
                     (some (fn [[key ok?]] (when-not (ok? (get runtime key)) key)) runtime-keys))]
    (invalid! :bad-runtime {:key key}))
  {:clock (or clock #(System/nanoTime)), :timeout-ns timeout-ns
   :report (or report (constantly nil)), :redact (or redact-refused identity)
   :leaves (checked-leaves (into (sorted-map) (remove #(= :pure (:effect (val %)))) (:transitions manifest))
                           leaves)})

(defn- append-row [owner {:keys [identity]} intent decision]
  (update owner :journal conj
          (merge identity
                 (select-keys intent [:intent-id :base-version :transition :input :effects :direction :deadline-ns])
                 {:state-version (:version owner)} decision)))

(defn- committed
  "`owner` in `state`, which is plain: it comes from `glue/fire`."
  [owner state]
  (-> owner (assoc :state state :pending nil) (update :version inc)))

(defn- terminate [owner {:keys [plan] :as ctx} {:keys [transition] :as intent} outcome]
  (let [failure-step (select-keys (get-in plan [:manifest :transitions transition :failure]) [:transition :input])
        success? (= :ack outcome)
        next (if success? (:next-state intent)
                 (:ok (glue/fire plan (:state owner) (:transition failure-step) (:input failure-step))))
        ;; Construction checks failure coverage. If the invariant is ever
        ;; broken, do not commit the speculative success state.
        quarantine? (or (nil? next) (contains? #{:ambiguous :expired} outcome))
        moved (cond-> (if next (committed owner next) (assoc owner :pending nil))
                quarantine? (assoc :quarantined? true))
        settled (assoc moved :last-settled {:intent-id (:intent-id intent) :transition transition
                                            :outcome outcome :version (:version moved)})]
    (append-row settled ctx intent
                (cond-> {:outcome outcome :quarantined? (:quarantined? settled)}
                  (not success?) (assoc :failure-step failure-step)
                  (nil? next) (assoc :reason :model-fault)))))

(defn- expire [owner ctx now]
  (let [{:keys [deadline-ns] :as intent} (:pending owner)]
    ;; Compare elapsed nanoTime values rather than absolute signs.
    (if (and intent (not (neg? (unchecked-subtract (long now) (long deadline-ns)))))
      (terminate owner ctx intent :expired)
      owner)))

(defn- redacted [{:keys [redact]} input]
  (fault/contained ::redacted #(data/plain (redact input))))

(defn- request
  "One submission as data. The redaction hook runs here, outside the owner
   lock; its answer is journaled only when the submission is refused. Neither
   the hook nor an input that cannot be read throws to the caller."
  [ctx direction [base id raw-input]]
  (let [[input error] (fault/contained [nil :invalid-input] #(vector (data/plain raw-input) nil))]
    {:base-version (when (int? base) base) :transition (when (keyword? id) id)
     :direction direction :effects [] :input input :input-error error
     :refused-input (when-not error (redacted ctx input))}))

(defn- refusal [owner plan {:keys [base-version transition direction input-error]}]
  (let [row (when (qualified-keyword? transition) (get-in plan [:manifest :transitions transition]))]
    (cond
      (:quarantined? owner) :quarantined
      (not= (:version owner) base-version) :stale-version
      (:pending owner) :busy
      (nil? row) :unknown-transition
      (not= direction (:direction row)) :wrong-direction
      :else input-error)))

(defn- decide [owner {:keys [plan timeout-ns] :as ctx} now request]
  (let [intent (-> request (dissoc :refused-input :input-error) (assoc :intent-id (:next-id owner)))
        counted (update owner :next-id inc)
        reason (refusal owner plan request)
        {:keys [ok effects error]} (when-not reason (glue/fire plan (:state owner) (:transition request) (:input request)))]
    (if-let [why (or reason error)]
      (append-row counted ctx (assoc intent :input (:refused-input request)) {:outcome :refused :reason why})
      (if (seq effects)
        (let [pending (assoc intent :next-state ok :effects effects
                             :deadline-ns (unchecked-add (long now) (long timeout-ns)))]
          (-> counted (assoc :pending pending) (append-row ctx pending {:outcome :reserved})))
        (append-row (committed counted ok) ctx intent {:outcome :ack})))))

(defn- claim [owner ctx]
  (let [{:keys [pending]} owner]
    (if (and pending (not (:claimed? pending)))
      [(-> owner (assoc-in [:pending :claimed?] true)
           (append-row ctx pending {:outcome :dispatched})) pending]
      [owner nil])))

(def ^:private reports
  "What a leaf may tell its done!."
  #{:ack :failure :ambiguous})

(defn- complete [owner ctx intent reported]
  (let [pending (:pending owner)
        outcome (if (and (keyword? reported) (reports reported)) reported :ambiguous)
        correlated? (and (:claimed? pending)
                         (= (:intent-id intent) (:intent-id pending))
                         (= (:version owner) (:base-version pending) (:base-version intent)))]
    (if correlated?
      (terminate owner ctx pending outcome)
      (append-row owner ctx intent {:outcome :fenced-late :reported outcome}))))

(defn- unreported
  "Journal an outcome a leaf returned instead of giving it to done!. It settles
   nothing; an asynchronous done! still can, before the deadline."
  [owner ctx intent returned]
  (if (= (:intent-id intent) (:intent-id (:pending owner)))
    (append-row owner ctx intent {:outcome :unreported :returned returned})
    owner))

(defn- invoke-leaf! [leaf intent done! unreported!]
  ;; No owner lock or retrying transaction; only this correlated done!
  ;; can report the result of the specific intent it was given.
  (try (let [returned (leaf (dissoc intent :next-state) done!)]
         (when (and (keyword? returned) (reports returned))
           (unreported! returned)))
       (catch InterruptedException _
         (.interrupt (Thread/currentThread))
         (done! :ambiguous))
       (catch Throwable error
         (done! :ambiguous)
         (when (fault/fatal? error) (throw error))))
  (:intent-id intent))

(defn- description [{:keys [manifest]}]
  {:id (:machine manifest)
   :operations (into {} (filter (fn [[_ row]] (= :command (:direction row)))) (:transitions manifest))})

(defn- report-rows! [report rows]
  (doseq [row rows :when (#{:failure :ambiguous :expired :unreported} (:outcome row))]
    (fault/contained nil #(report row))))

(defn- transact!
  "Settle an expired intent, then apply `f` (owner, {:now :expired}) ->
   [owner result], all under the lock. Rows that need attention are reported
   after it is released."
  [{:keys [clock report] :as ctx} lock owner f]
  (let [[rows result]
        (locking lock
          (let [now (clock)
                before @owner
                current (expire before ctx now)
                expired (when-not (identical? before current) (peek (:journal current)))
                [after result] (f current {:now now :expired expired})]
            (vreset! owner after)
            [(subvec (:journal after) (count (:journal before))) result]))]
    (report-rows! report rows)
    result))

(defn- snapshot
  "What a port may see. :in-flight is an effect without an outcome yet, and
   :last-settled says how the last one ended: a state alone cannot."
  [{:keys [state version quarantined? pending last-settled]}]
  {:state state :version version :quarantined? quarantined?
   :in-flight (some-> pending (select-keys [:intent-id :transition]))
   :last-settled last-settled})

(defn- owner-ports
  [{:keys [plan leaves] :as ctx}]
  (let [lock (Object.)
        owner (volatile! {:state (:initial plan) :version 0 :next-id 0
                          :quarantined? false :pending nil :last-settled nil :journal []})
        transact! (partial transact! ctx lock owner)
        with-row (juxt identity (comp peek :journal))]
    (letfn [(submit! [direction base id input]
              (let [command (request ctx direction [base id input])]
                (transact! #(with-row (decide %1 ctx (:now %2) command)))))
            (tick! [] (transact! (fn [current {:keys [expired]}] [current expired])))
            (complete! [intent outcome]
              (transact! (fn [current _] (with-row (complete current ctx intent outcome)))))
            (unreported! [intent returned]
              (transact! (fn [current _] [(unreported current ctx intent returned) nil])))
            (dispatch! []
              (when-let [intent (transact! (fn [current _] (claim current ctx)))]
                (invoke-leaf! (get leaves (first (:effects intent))) intent
                              (partial complete! intent) (partial unreported! intent))))]
      {:port {:description (description plan)
              :submit! (partial submit! :command)
              :snapshot (fn [] (locking lock (snapshot @owner)))}
       :runtime {:dispatch! dispatch! :tick! tick!
                 :observe! (partial submit! :observation)
                 :internal! (partial submit! :internal)
                 :journal (fn [] (locking lock (:journal @owner)))}})))

(defn- make-driver [plan runtime]
  (let [identity (assoc (select-keys (:manifest plan) [:spec-hash :binding-hash]) :driver data/driver-id)]
    (owner-ports (assoc (checked-runtime plan runtime) :plan plan :identity identity))))

(defn driver
  "Build from a compiled spec and trusted reviewed glue table. When a
   projection is supplied it is compared in full, not trusted for dispatch.

   Runtime: {:leaves {effect (fn [intent done!] ...)} :timeout-ns positive}, and
   optionally :clock (monotonic nanoTime fn), :report (fn [row], called for each
   :failure, :ambiguous, :expired and :unreported row) and :redact-refused
   (fn [input], what the journal keeps of a refused input). A trusted leaf
   reports :ack, :failure (definitely not applied) or :ambiguous using its own
   done!. Failure routes come from the reviewed table, never from here.

   Give application callers only :port; give an independently serviced
   worker/timer the :runtime controls, or use hive-domain.glue.host, which
   runs both. One in-flight intent, no retries."
  ([spec table runtime] (make-driver (glue/derive-plan spec table) runtime))
  ([spec table projection runtime] (make-driver (glue/derive-plan spec table projection) runtime)))
