(ns hive-domain.autonomous.machine
  "A compiled domain machine as an autonomous MachinePort: its transitions are
   the operations, its guards decide, its evidence bundle is the assurance.
   The state stays in a Store the application owns."
  (:require [autonomous.domain.answer :as answer]
            [autonomous.specified-machine :as specified-machine]
            [clojure.string :as str]
            [hive-domain.autonomous.input :as input]
            [hive-domain.declared :as declared]
            [hive-domain.evidence :as evidence]
            [hive-domain.expr :as expr]
            [hive-domain.mutate :as mutate]
            [hive-domain.transition :as transition]
            [malli.util :as mu]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def Store
  "Where a machine's state lives. `:read` answers the current state.
   `:transact!` takes `decide`, (fn [state] Answer of the next state), and the
   caller's grant; it applies an accepted decision atomically, never a refused
   one, and answers Ok of `{:before :after :result}` or the refusal."
  [:map {:closed true} [:read fn?] [:transact! fn?]])

;; -----------------------------------------------------------------------------
;; Stores
;; -----------------------------------------------------------------------------

(defn- put-in
  "`assoc-in` that replaces the whole value at an empty path."
  [db path value]
  (if (seq path) (assoc-in db path value) value))

(defn atom-store
  "A Store over `state`, an atom that holds the machine's state, or holds it
   at `path` inside a larger value. A decision is taken on the value it
   replaces: a concurrent write makes it decide again."
  ([state] (atom-store state []))
  ([state path]
   (when-not (sequential? path)
     (throw (ex-info "the path of an atom-store is a vector of keys" {:path path})))
   {:read #(get-in @state path)
    :transact! (fn [decide _grant]
                 (loop []
                   (let [db @state
                         before (get-in db path)
                         decided (decide before)]
                     (cond
                       (not (answer/ok? decided)) decided
                       (compare-and-set! state db (put-in db path (:ok decided)))
                       (answer/ok {:before before :after (:ok decided) :result nil})
                       :else (recur)))))}))

(defn ->store
  "`x` as a Store: an atom is wrapped, a Store is itself."
  [x]
  (if (instance? clojure.lang.IAtom x) (atom-store x) x))

;; -----------------------------------------------------------------------------
;; Transitions
;; -----------------------------------------------------------------------------

(def ^:private shown-inputs
  "How many declared inputs a schema or a refusal lists as examples."
  8)

(defn- with-examples
  "`schema` with the inputs the transition declares as JSON Schema examples:
   the finite domain is narrower than the type, and only its values are ever
   accepted. A transition that takes nothing needs none."
  [schema inputs]
  (if (= [{}] inputs)
    schema
    (mu/update-properties schema assoc :json-schema/examples inputs)))

(defn- lowered
  "What one declared transition needs at call time, and whether it is
   `:reserved?`: its input names the caller (see `input/names-caller?`)."
  [types {:keys [input-domain] :as declaration}]
  (let [signatures [[(:input declaration)]]
        {:keys [from-arguments] :as passing} (input/of-signatures types signatures)]
    {:declaration declaration
     :reserved? (input/names-caller? types signatures input-domain)
     :index (transition/domain-index declaration)
     :argument (comp first (:arguments passing))
     :schema (with-examples (:schema passing)
               (mapv (comp from-arguments vector) (take shown-inputs input-domain)))}))

(defn lower
  "Transition id -> its call-time form, for the transitions `selected` (all
   of them when nil) of machine `machine-id` in `compiled`, by id."
  [compiled machine-id selected]
  (let [transitions (get-in compiled [:machines machine-id :transitions])]
    (into (sorted-map)
          (map (fn [[id declaration]] [id (lowered (:types compiled) declaration)]))
          (if selected (select-keys transitions selected) transitions))))

(defn enabled
  "Ids of the `transitions` (see `lower`) some declared input enables at
   `state`, in order."
  [transitions state]
  (into []
        (keep (fn [[id {:keys [declaration index]}]]
                (when (and (map? state)
                           (some #(transition/enabled? declaration index state %)
                                 (:input-domain declaration)))
                  id)))
        transitions))

;; -----------------------------------------------------------------------------
;; Refusals
;; -----------------------------------------------------------------------------

(defn- value-alone
  "What `conjunct` evaluates to on its own, or `::unreached` when that throws.
   A guard stops at its first conjunct that is false, so a later one may read
   what only holds when the earlier ones do, and the guard never got there."
  [conjunct environment]
  (try (expr/evaluate conjunct environment)
       (catch Exception _ ::unreached)))

(defn- conjuncts
  "The conjuncts of `guard`, those of a nested `:and` each on its own."
  [guard]
  (let [parts (mutate/conjuncts guard)]
    (if (= [guard] parts) parts (into [] (mapcat conjuncts) parts))))

(defn- unmet
  "`{:conjunct :value}` of each conjunct of `guard` that does not hold, as the
   domain wrote it; its value is false, nil or a fault."
  [guard environment]
  (into []
        (comp (map (fn [conjunct] {:conjunct conjunct :value (value-alone conjunct environment)}))
              (filter (fn [{:keys [value]}] (or (not value) (expr/fault? value)))))
        (conjuncts guard)))

(defn- faults
  "`{:conjunct :fault}` of each of `failing` (see `unmet`) that has no value,
   as one that reads what is not there."
  [failing]
  (into []
        (keep (fn [{:keys [conjunct value]}]
                (when (expr/fault? value) {:conjunct conjunct :fault value})))
        failing))

(defn- unmet-obstacle
  "The `obstacle` of `guard`, which does not hold."
  [guard environment]
  (let [failing (unmet guard environment)
        faulted (faults failing)
        joined (fn [parts] (str/join " and " (map (comp pr-str :conjunct) parts)))]
    [:hive-domain/guard-refused
     (str "its guard needs " (joined failing)
          (when (seq faulted) (str "; the current state gives no value to " (joined faulted))))
     (cond-> {:unmet (mapv :conjunct failing)}
       (seq faulted) (assoc :faults faulted))]))

(defn- guard-obstacle
  "The `obstacle` of a `declaration` no guard enables: its guard does not
   hold, or it declares none."
  [declaration environment]
  (if-let [[_ guard] (declared/guard declaration)]
    (unmet-obstacle guard environment)
    [:hive-domain/guard-refused "it declares no guard, so it is never enabled" nil]))

(defn- obstacle
  "What stops the transition at `state` under `argument`, as
   `[type message data]`."
  [{:keys [declaration index]} state argument]
  (cond
    (not (transition/in-state-domain? declaration index state))
    [:hive-domain/undeclared-state "the current state is not one the machine declares" nil]

    (not (contains? (:input-domain index) argument))
    [:hive-domain/undeclared-input "the input is not one the transition declares"
     {:accepts (vec (take shown-inputs (:input-domain declaration)))}]

    (not (transition/enabled? declaration index state argument))
    (guard-obstacle declaration {:state state :input argument})

    :else
    (let [after (transition/step declaration index state argument)
          faulted (into (sorted-map) (filter (comp expr/fault? val)) after)]
      (if (seq faulted)
        [:hive-domain/update-faulted
         (str "the current state gives no value to its update of " (str/join ", " (keys faulted)))
         {:faults faulted}]
        [:hive-domain/leaves-domain "the next state would not be one the machine declares" nil]))))

(defn- named-reason
  "The application's own reason for the refusal, or nil."
  [reason id state argument]
  (when reason
    (let [named (reason id state argument)]
      (when (qualified-keyword? named) named))))

(defn- refuse
  "The refusal of transition `id` at `state`: what stops it, and what the
   machine would accept instead."
  [{:keys [transitions reason]} id state input]
  (let [{:keys [argument] :as lowered} (get transitions id)
        [type message data] (obstacle lowered state (argument input))
        type (or (named-reason reason id state (argument input)) type)
        open (enabled transitions state)]
    (answer/refusal type
                    (str id " refused, " (name type) ": " message "; enabled now: "
                         (if (seq open) (str/join ", " open) "nothing"))
                    (merge {:operation id :before state :after state :input input :enabled open}
                           data))))

(defn- model-step
  "Ok of the next state, always one the machine declares, or a refusal.
   `transition/step` also answers a state that carries a fault; the
   application must never hold that one."
  [{:keys [transitions] :as machine} id state input]
  (if-let [{:keys [declaration index argument]} (get transitions id)]
    (let [after (when (map? state)
                  (transition/step declaration index state (argument input)))]
      (if (and after (transition/in-state-domain? declaration index after))
        (answer/ok after)
        (refuse machine id state input)))
    (answer/refusal :hive-domain/unknown-transition (str id " is not a transition of this machine")
                    {:operation id :before state :after state :input input})))

;; -----------------------------------------------------------------------------
;; Evidence
;; -----------------------------------------------------------------------------

(defn- transition-assurance
  "Transition id -> what the bundle reaches for it, of machine `machine-id`."
  [spec machine-id bundle]
  (into {}
        (keep (fn [{:keys [kind subject] :as row}]
                (when (and (= :transition kind) (= machine-id (:machine subject)))
                  [(:transition subject) (select-keys row [:reached :required :verdict])])))
        (:rows (evidence/assurance-report spec bundle))))

(defn- evidence-of
  "The evidence of machine `machine-id`. Only a bundle that is current for
   `spec` and claims nothing that its own data or `spec` contradicts speaks;
   one that overclaims is reported as stale. No certificate is checked again:
   that takes a kernel, and is `evidence/verify`."
  [spec machine-id bundle]
  (let [currency (evidence/status spec bundle)]
    (cond
      (not= :current currency) {:currency currency}
      (= :unsupported (evidence/run-verdict spec bundle)) {:currency :stale}
      :else {:currency :current
             :digest (:spec-hash bundle)
             :assurance (transition-assurance spec machine-id bundle)})))

;; -----------------------------------------------------------------------------
;; Port
;; -----------------------------------------------------------------------------

(defn- allowance
  "When the transition of `declaration` may run, as part of its description."
  [declaration]
  (if-let [[_ guard] (declared/guard declaration)]
    (if (= true guard) ", always allowed" (str ", allowed when " (pr-str guard)))
    ", never allowed, because it declares no guard"))

(defn- described
  "What an agent reads about one transition."
  [machine-id id {:keys [declaration schema]} override]
  (let [updates (:updates declaration)]
    (merge {:description (str "Transition " id " of machine " machine-id (allowance declaration)
                              (when (seq updates) (str "; it sets " (str/join ", " (sort (keys updates)))))
                              ".")
            :input schema}
           override)))

(defn port
  "The MachinePort of machine `machine-id` of `compiled`:

     :transitions  the transitions it offers (see `lower`)
     :store        the Store that holds its state
     :reason       (fn [transition-id state argument]) naming a refusal with a
                   qualified keyword, or nil to keep the derived reason
     :bundle       an evidence bundle, or a function answering one
     :tools        transition id -> what to change in its tool declaration"
  [compiled machine-id {:keys [transitions store reason bundle tools]}]
  (let [machine {:transitions transitions :reason reason}
        description {:id machine-id
                     :operations (into (sorted-map)
                                       (map (fn [[id lowered]]
                                              [id (described machine-id id lowered (get tools id))]))
                                       transitions)}]
    (reify specified-machine/MachinePort
      (-description [_] description)
      (-model-step [_ id state input] (model-step machine id state input))
      (-transact! [_ decide grant] ((:transact! store) decide grant))
      (-evidence [_] (evidence-of (:domain compiled) machine-id
                                  (if (fn? bundle) (bundle) bundle))))))

(defn state-tool
  "`[id ToolSpec]` of the read-only tool that answers the machine's current
   state and the transitions it enables."
  [machine-id {:keys [transitions store tools]}]
  (let [id (keyword (namespace machine-id) (str (name machine-id) "-state"))]
    [id (merge {:description (str "Read the current state of machine " machine-id
                                  " and which of its transitions are enabled now.")
                :read-only? true
                :handler (fn [_args _grant]
                           (let [state ((:read store))]
                             {:machine machine-id :state state :enabled (enabled transitions state)}))}
               (get tools id))]))
