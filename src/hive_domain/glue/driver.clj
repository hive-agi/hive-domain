(ns hive-domain.glue.driver
  "Single-owner JVM interpreter for a checked glue plan. Effects run only on
   the runtime's dispatch worker; commands and the independent tick never run
   transport. See doc/glue.md for the trust boundary and journal protocol."
  (:require [hive-domain.glue :as glue]
            [hive-domain.transition :as transition]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private driver-id :hive-domain.glue/driver-v1)

(defn- invalid! [reason data]
  (throw (ex-info (str "Invalid glue driver: " (name reason) " " (pr-str data))
                  (assoc data :error ::invalid :reason reason))))

(defn- edn-scalar? [x]
  (some #(% x) [nil? boolean? keyword? string? char? uuid? integer? decimal? float? ratio?]))

(defn- plain
  "Copy finite EDN values without metadata. Do not put opaque objects,
   records, lazy sequences or mutable dates in the journal."
  [x]
  (cond
    (and (map? x) (not (record? x))) (into {} (map (fn [[k v]] [(plain k) (plain v)])) x)
    (vector? x) (mapv plain x)
    (set? x) (into #{} (map plain) x)
    (list? x) (apply list (map plain x))
    (symbol? x) (with-meta x nil)
    (edn-scalar? x) x
    :else (throw (ex-info "Input must be finite plain EDN" {:error ::not-edn}))))

(defn- failure-input! [{:keys [rules manifest]} id {failure :transition input :input :as route}]
  (let [rule (when (qualified-keyword? failure) (get rules failure))
        row (when rule (get-in manifest [:transitions failure]))
        site {:transition id :failure-transition failure}]
    (when-not (and (map? route) (= #{:transition :input} (set (keys route)))
                   (= :internal (:direction row)) (= :pure (:effect row)))
      (invalid! :missing-failure-path site))
    (let [value (try (plain input) (catch clojure.lang.ExceptionInfo _ (invalid! :bad-failure-input site)))
          index (transition/domain-index rule)]
      (when-not (contains? (:input-domain index) value)
        (invalid! :bad-failure-input site))
      {:rule rule :index index :input value :site site})))

(defn- check-failure-coverage! [effect-rule {:keys [rule index input site]}]
  (let [effect-index (transition/domain-index effect-rule)]
    ;; Failure must be enabled before the effect, not only on hypothetical success.
    (doseq [before (:state-domain effect-rule)
            :when (some #(transition/enabled? effect-rule effect-index before %) (:input-domain effect-rule))]
      (let [after (transition/step rule index before input)]
        (when-not (and after (transition/in-state-domain? rule index after))
          (invalid! :disabled-failure-path (assoc site :state before)))))))

(defn- failure-paths! [{:keys [rules] :as plan} paths effectful]
  (doseq [[id _] effectful]
    (check-failure-coverage! (get rules id) (failure-input! plan id (get paths id))))
  (when-let [id (first (remove (set (keys effectful)) (keys paths)))]
    (invalid! :extra-failure-path {:transition id}))
  (plain paths))

(defn- valid-runtime? [{:keys [leaves failure-paths timeout-ns clock] :as runtime}]
  (and (map? runtime)
       (every? #{:clock :timeout-ns :leaves :failure-paths} (keys runtime))
       (map? leaves) (or (nil? failure-paths) (map? failure-paths))
       (int? timeout-ns) (pos? timeout-ns) (or (nil? clock) (fn? clock))))

(defn- checked-leaves [effectful leaves]
  (let [required (into #{} (map (comp :effect val)) effectful)]
    (doseq [[id {:keys [effect]}] effectful]
      (when-not (fn? (get leaves effect))
        (invalid! :missing-leaf {:transition id :effect effect})))
    (when-let [extra (first (remove required (keys leaves)))]
      (invalid! :extra-leaf {:effect extra}))
    (select-keys leaves required)))

(defn- checked-runtime
  [{:keys [manifest] :as plan} {:keys [leaves failure-paths timeout-ns clock] :as runtime}]
  (when-not (valid-runtime? runtime)
    (invalid! :bad-runtime {}))
  (let [effectful (into (sorted-map) (remove (fn [[_ row]] (= :pure (:effect row))))
                        (:transitions manifest))]
    {:clock (or clock #(System/nanoTime)), :timeout-ns timeout-ns
     :failures (failure-paths! plan (or failure-paths {}) effectful)
     :leaves (checked-leaves effectful leaves)}))

(defn- append-row [owner {:keys [identity]} intent decision]
  (update owner :journal conj
          (merge identity
                 (select-keys intent [:intent-id :base-version :transition :input :effects :direction :deadline-ns])
                 {:state-version (:version owner)} decision)))

(defn- committed [owner state]
  (-> owner (assoc :state (plain state) :pending nil) (update :version inc)))

(defn- terminate [owner {:keys [plan failures] :as ctx} intent outcome]
  (let [failure-step (get failures (:transition intent))
        success? (= :ack outcome)
        next (if success? (:next-state intent)
                 (:ok (glue/fire plan (:state owner) (:transition failure-step) (:input failure-step))))
        quarantine? (#{:ambiguous :expired} outcome)
        ;; Construction checks failure coverage. If the invariant is ever
        ;; broken, do not commit the speculative success state.
        settled (cond-> (if next (committed owner next) (assoc owner :pending nil))
                  (or quarantine? (nil? next)) (assoc :quarantined? true))]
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

(defn- request [direction base id raw-input]
  (let [decision {:base-version (when (int? base) base) :transition (when (keyword? id) id)
                  :direction direction :effects []}]
    (try (assoc decision :input (plain raw-input))
         (catch clojure.lang.ExceptionInfo _ (assoc decision :input nil :input-error :invalid-input)))))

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
  (let [intent (assoc request :intent-id (:next-id owner))
        counted (update owner :next-id inc)
        reason (refusal owner plan request)
        {:keys [ok effects error]} (when-not reason (glue/fire plan (:state owner) (:transition request) (:input request)))]
    (if-let [why (or reason error)]
      (append-row counted ctx intent {:outcome :refused :reason why})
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

(defn- complete [owner ctx intent reported]
  (let [pending (:pending owner)
        outcome (if (and (keyword? reported) (#{:ack :failure :ambiguous} reported)) reported :ambiguous)
        correlated? (and (:claimed? pending)
                         (= (:intent-id intent) (:intent-id pending))
                         (= (:version owner) (:base-version pending) (:base-version intent)))]
    (if correlated?
      (terminate owner ctx pending outcome)
      (append-row owner ctx intent {:outcome :fenced-late :reported outcome}))))

(defn- invoke-leaf! [leaf intent done!]
  ;; No owner lock or retrying transaction; only this correlated done!
  ;; can report the result of the specific intent it was given.
  (try (leaf (dissoc intent :next-state) done!)
       (catch InterruptedException _
         (.interrupt (Thread/currentThread))
         (done! :ambiguous))
       (catch Exception _ (done! :ambiguous)))
  (:intent-id intent))

(defn- description [{:keys [manifest]}]
  {:id (:machine manifest)
   :operations (into {} (filter (fn [[_ row]] (= :command (:direction row)))) (:transitions manifest))})

(defn- owner-ports
  [{:keys [clock plan leaves] :as ctx}]
  (let [lock (Object.)
        owner (volatile! {:state (plain (:initial plan)) :version 0 :next-id 0
                          :quarantined? false :pending nil :journal []})]
    (letfn [(submit! [direction base id input]
              (let [command (request direction base id input)]
                (locking lock
                  (let [now (clock)]
                    (-> (vreset! owner (decide (expire @owner ctx now) ctx now command))
                        :journal peek)))))
            (tick! []
              (locking lock
                (let [before @owner after (expire before ctx (clock))]
                  (when-not (identical? before after)
                    (vreset! owner after)
                    (peek (:journal after))))))
            (claim! []
              (locking lock
                (let [[after intent] (claim (expire @owner ctx (clock)) ctx)]
                  (vreset! owner after)
                  intent)))
            (complete! [intent outcome]
              (locking lock
                (-> (vreset! owner (complete (expire @owner ctx (clock)) ctx intent outcome))
                    :journal peek)))
            (dispatch! []
              (when-let [intent (claim!)]
                (invoke-leaf! (get leaves (first (:effects intent))) intent #(complete! intent %))))]
      {:port {:description (description plan)
              :submit! (partial submit! :command)
              :snapshot (fn [] (locking lock (select-keys @owner [:state :version :quarantined?])))}
       :runtime {:dispatch! dispatch! :tick! tick!
                 :observe! (partial submit! :observation)
                 :internal! (partial submit! :internal)
                 :journal (fn [] (locking lock (:journal @owner)))}})))

(defn- make-driver [plan runtime]
  (let [identity (assoc (select-keys (:manifest plan) [:spec-hash :binding-hash]) :driver driver-id)]
    (owner-ports (assoc (checked-runtime plan runtime) :plan plan :identity identity))))

(defn driver
  "Build from a compiled spec and trusted reviewed glue table. When a
   projection is supplied it is compared in full, not trusted for dispatch.

   Runtime: {:leaves {effect (fn [intent done!] ...)} :failure-paths
   {transition {:transition internal-pure-id :input edn}} :timeout-ns positive
   :clock optional-monotonic-nanoTime-fn}. A trusted leaf reports :ack,
   :failure (definitely not applied) or :ambiguous using its own done!.

   Give application callers only :port; give an independently serviced
   worker/timer the :runtime controls. One in-flight intent, no retries."
  ([spec table runtime] (make-driver (glue/derive-plan spec table) runtime))
  ([spec table projection runtime] (make-driver (glue/derive-plan spec table projection) runtime)))
