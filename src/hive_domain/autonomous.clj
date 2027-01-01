(ns hive-domain.autonomous
  "One call that lets agents operate a DomainSpec, through the autonomous
   protocol. The application brings io.github.hive-agi/autonomous 0.3.7 or
   later; hive-domain does not depend on it, and only this namespace and the
   ones under it need it.

     (require '[hive-domain.autonomous :as agentic])

     (agentic/start! {:domain (todo/spec)})

   Everything an agent gets is derived from the domain:

   - every transition of every machine is a tool. Its guard decides; a refusal
     says which part of the guard does not hold and what is enabled instead.
   - every machine has a read-only tool answering its state and the enabled
     transitions, and an evidence resource answering what is proven about it.
   - every operation whose methods all name a handler is a tool, unless a
     machine names it in `:commands`. Its input is its signature; its result is
     checked against the output type and the law. No guard of a machine applies
     to it.

   Options of `start!` and `surface`, all but the first optional:

     :domain       the DomainSpec
     :app          {:name :description :version} agents read first
                                      [default: from the domain's id and version;
                                      a domain that declares none is 0.1.0]
     :state        machine id -> where its state lives: an atom, or a Store
                   (hive-domain.autonomous.machine/Store; `atom-store` makes one
                   over a path in a larger atom)
                                      [default: a new atom at the initial state]
     :transitions  ids of the transitions to offer             [default: all]
     :operations   ids of the operations to offer, also ones a machine commands
                                      [default: all that name their handlers and
                                      that no machine commands]
     :tools        tool id -> {:description :title :name :scopes :read-only?
                   :annotations}, what to change in a derived tool. A
                   transition writes, so `:read-only? true` is refused for one
     :reason       (fn [transition-id state input]) naming a refused
                   transition with a qualified keyword of the application
     :bundle       the evidence bundle, or a function answering it
     :bridge       options of autonomous.ws/connect!, to dial a bridge
                   (`start!` only)

   A transition or an operation whose input declares a field `:actor` or
   `:machine/actor` is refused: an agent does not say who it is."
  (:require [autonomous.core :as autonomous]
            [autonomous.domain.answer :as answer]
            [autonomous.runtime.registry :as registry]
            [autonomous.spi :as spi]
            [autonomous.surface :as surface]
            [autonomous.ws :as ws]
            [hive-domain.autonomous.input :as input]
            [hive-domain.autonomous.machine :as machine]
            [hive-domain.autonomous.operation :as operation]
            [hive-domain.autonomous.ownership :as ownership]
            [hive-domain.core :as domain]
            [malli.core :as m]
            [malli.error :as me]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private Ids [:sequential :qualified-keyword])

(def ^:private ToolChange
  "What `:tools` may change in a derived tool: never its input or handler."
  [:map {:closed true}
   [:description {:optional true} [:string {:min 1}]]
   [:title {:optional true} :string]
   [:name {:optional true} :string]
   [:scopes {:optional true} [:sequential :keyword]]
   [:read-only? {:optional true} :boolean]
   [:annotations {:optional true} :map]])

(def Options
  "Options of `start!`; closed, so a misspelled one is refused."
  [:map {:closed true}
   [:domain :map]
   [:app {:optional true} [:map {:closed true}
                           [:name {:optional true} [:string {:min 1}]]
                           [:description {:optional true} :string]
                           [:version {:optional true} :string]]]
   [:state {:optional true}
    [:map-of :qualified-keyword
     [:or machine/Store
      [:fn {:error/message "must be an atom or a Store"} #(instance? clojure.lang.IAtom %)]]]]
   [:transitions {:optional true} Ids]
   [:operations {:optional true} Ids]
   [:tools {:optional true} [:map-of :qualified-keyword ToolChange]]
   [:reason {:optional true} ifn?]
   [:bundle {:optional true} [:maybe [:or :map fn?]]]
   [:bridge {:optional true} [:maybe :map]]])

(def atom-store
  "`(atom-store state path)`: the Store of a machine whose state is at `path`
   inside atom `state`; see hive-domain.autonomous.machine/atom-store."
  machine/atom-store)

;; -----------------------------------------------------------------------------
;; Reading the options
;; -----------------------------------------------------------------------------

(defn- valid-options [opts]
  (if-let [problems (m/explain Options opts)]
    (answer/refusal :hive-domain/invalid-options "not options of hive-domain.autonomous/start!"
                    (me/humanize problems))
    (answer/ok opts)))

(defn- compiled-domain
  "Ok of the compiled domain, or the refusal of a domain that does not
   compile, carrying what the compiler said."
  [spec]
  (try
    (answer/ok (domain/compile-domain spec {:facets [:malli :hive-schemas :dispatch]}))
    (catch clojure.lang.ExceptionInfo e
      (answer/refusal :hive-domain/invalid-domain (ex-message e) (ex-data e)))))

(defn- transition-ids [compiled]
  (mapcat (comp keys :transitions) (vals (:machines compiled))))

(defn- runnable-ids [compiled]
  (keep (fn [[id op]] (when (operation/runnable? op) id)) (:operations compiled)))

(defn- known
  "Ok when every id the options name exists in the domain, else a refusal
   listing the ones that do not."
  [{:keys [state transitions operations]} compiled]
  (let [unknown (into []
                      (mapcat (fn [[option named existing]]
                                (map #(vector option %) (remove (set existing) named))))
                      [[:state (keys state) (keys (:machines compiled))]
                       [:transitions transitions (transition-ids compiled)]
                       [:operations operations (runnable-ids compiled)]])]
    (if (seq unknown)
      (answer/refusal :hive-domain/unknown-id
                      (str "the domain declares no such thing to offer: " (pr-str unknown))
                      {:unknown unknown})
      (answer/ok compiled))))

(defn- app-info
  "What agents read first about `domain`, the compiled one: compiling gives a
   domain that declares no version its default."
  [{:keys [app]} domain]
  (let [{:domain/keys [id version]} domain]
    (merge {:name (or (namespace id) (name id))
            :description (str "Operate domain " id ".")
            :version version}
           app)))

;; -----------------------------------------------------------------------------
;; Deriving the surface
;; -----------------------------------------------------------------------------

(defn- offered-machines
  "Machine id -> its options for `machine/port`, for every machine with a
   transition to offer. A machine the application keeps no state for starts at
   its initial state in a new atom."
  [{:keys [state transitions] :as opts} compiled]
  (into (sorted-map)
        (keep (fn [machine-id]
                (let [lowered (machine/lower compiled machine-id transitions)
                      held (or (get state machine-id)
                               (atom (get-in compiled [:domain :machines machine-id :initial])))]
                  (when (seq lowered)
                    [machine-id (merge (select-keys opts [:reason :bundle :tools])
                                       {:transitions lowered
                                        :held held
                                        :store (machine/->store held)})]))))
        (keys (:machines compiled))))

(defn- tools-surface
  "Ok of the surface of `[id ToolSpec]` pairs `specs`."
  [app specs]
  (answer/let-answer [tools (surface/compile-tools specs)]
    (surface/->surface {:app app :tools tools})))

(defn- machine-surface
  [app compiled [machine-id options]]
  (answer/let-answer [transitions (spi/derive-surface :specified-machine/source
                                                      (machine/port compiled machine-id options)
                                                      {:app app})
                      state (tools-surface app [(machine/state-tool machine-id options)])]
    (surface/merge-surfaces transitions state)))

(defn- all-ok
  "Ok of the vector of what each of `answers` holds, or the first refusal."
  [answers]
  (answer/reduce-answer (fn [acc a] (answer/bind a #(answer/ok (conj acc %)))) [] answers))

(defn- operations-surface
  "Ok of the surface of `operations`, ids."
  [app {:keys [tools]} compiled operations]
  (answer/let-answer [specs (all-ok (map #(operation/tool (:types compiled)
                                                          (get-in compiled [:operations %])
                                                          (get tools %))
                                         operations))]
    (tools-surface app specs)))

(defn- stray-overrides
  "A refusal when `:tools` names a tool the surface does not have, else Ok of
   the surface."
  [{:keys [tools]} derived]
  (let [ids (into #{} (map :id) (vals (:tools derived)))
        stray (vec (sort (remove ids (keys tools))))]
    (if (seq stray)
      (answer/refusal :hive-domain/unknown-id
                      (str ":tools names tools that are not derived: " (pr-str stray)
                           "; an operation that a machine commands is one only when :operations names it")
                      {:unknown stray :tools (vec (sort ids))})
      (answer/ok derived))))

(defn- offered-operations
  "Ids of the operations to offer: those the host names, else every runnable
   one that no machine commands. An operation tool asks no machine's guard."
  [{:keys [operations]} compiled]
  (let [commanded (into #{} (comp (mapcat (comp vals :commands)) (map :operation))
                        (vals (:machines compiled)))]
    (or operations (sort (remove commanded (runnable-ids compiled))))))

(defn- only-readers-read-only
  "Ok of `machines` (see `offered-machines`), or a refusal naming their
   transitions that `:tools` calls read-only."
  [{:keys [tools]} machines]
  (let [misnamed (filterv #(get-in tools [% :read-only?]) (mapcat (comp keys :transitions) (vals machines)))]
    (if (seq misnamed)
      (answer/refusal :hive-domain/invalid-options
                      (str ":tools calls " (pr-str misnamed) " read-only, but a transition writes")
                      {:read-only misnamed})
      (answer/ok machines))))

(defn- only-the-host-names-the-caller
  "Ok of `machines` (see `offered-machines`), or a refusal naming their
   transitions and those of `operations`, ids, whose input names the caller."
  [compiled machines operations]
  (let [reserved? #(input/names-caller? (:types compiled) (get-in compiled [:operations % :dispatch]))
        found (into {}
                    (filter (comp seq val))
                    {:transitions (into [] (comp (mapcat :transitions) (filter (comp :reserved? val)) (map key))
                                        (vals machines))
                     :operations (filterv reserved? operations)})]
    (if (seq found)
      (answer/refusal :hive-domain/reserved-input
                      (str "only the host names the actor, but these take it as input: " (pr-str found)
                           "; rename that input, or leave them out with :transitions or :operations")
                      found)
      (answer/ok machines))))

(defn- plan
  "Ok of `{:surface :state}`: what agents get and where each machine's state
   is held. Nothing is registered."
  [opts]
  (answer/let-answer [opts (valid-options opts)
                      compiled (compiled-domain (:domain opts))
                      compiled (known opts compiled)]
    (let [app (app-info opts (:domain compiled))
          operations (offered-operations opts compiled)]
      (answer/let-answer [machines (only-readers-read-only opts (offered-machines opts compiled))
                          machines (only-the-host-names-the-caller compiled machines operations)
                          parts (all-ok (cons (operations-surface app opts compiled operations)
                                              (map #(machine-surface app compiled %) machines)))
                          merged (apply surface/merge-surfaces parts)
                          derived (stray-overrides opts merged)]
        (answer/ok {:surface derived :state (update-vals machines :held)})))))

(defn surface
  "Ok of the autonomous Surface of a domain, or a refusal; see the namespace
   for `opts`. For a host that mounts a surface itself: source kind
   `:hive-domain/source` derives the same value. Registers nothing."
  [opts]
  (answer/bind (plan (dissoc opts :bridge)) #(answer/ok (:surface %))))

(spi/register-adapter!
 {:source-kind :hive-domain/source
  :derive (fn [opts {:keys [app]}] (surface (cond-> opts app (update :app #(merge app %)))))})

;; -----------------------------------------------------------------------------
;; Starting and stopping
;; -----------------------------------------------------------------------------

(defn- or-throw
  "The Ok value of `a`; throws a refusal as ex-info with the refusal's data."
  [a]
  (if (answer/ok? a)
    (:ok a)
    (throw (ex-info (get-in a [:error :message])
                    (merge {:error (get-in a [:error :type])}
                           (select-keys (:error a) [:data]))))))

(defn- offer!
  "Register everything of `start`, marked as its own."
  [{derived :surface :as start}]
  (doseq [tool (vals (:tools derived))]
    (autonomous/reg-tool (:id tool) (ownership/marked start tool)))
  (doseq [[uri resource] (:resources derived)]
    (autonomous/reg-resource uri (ownership/marked start resource))))

(defn- withdraw!
  "Take back `offers` (see `ownership/offers`)."
  [offers]
  (doseq [[kind x] (ownership/registry-keys (registry/surface-value) offers)]
    (case kind
      :tool (autonomous/unreg-tool x)
      :resource (autonomous/unreg-resource x))))

(defn- offering
  "`{:tools :resources}` that `starts` offer together, by tool name and URI."
  [starts]
  (apply merge-with merge {:tools {} :resources {}}
         (map #(select-keys (:surface %) [:tools :resources]) starts)))

(defn- replace!
  "Offer `starts` in the place of `replaced`. What both offer under one name is
   replaced where it stands, so no agent and no decorator of the host ever
   misses it; only then is withdrawn what `starts` leave out. A name that a tool
   gives up is free first: the registry holds one tool under each."
  [replaced starts]
  (let [before (offering replaced)
        after (offering starts)
        renamed (ownership/renamed before after)]
    (withdraw! renamed)
    (run! offer! starts)
    (withdraw! (remove (set renamed) (ownership/left-out before after)))))

(defn- fits
  "Ok when `derived` can join surface `held`, or a refusal naming what the
   application already registered under the same id, URI or tool name."
  [held derived]
  (let [ids #(map ownership/registered-as (ownership/offers %))
        taken (filterv (set (ids held)) (ids derived))]
    (if (seq taken)
      (answer/refusal :hive-domain/already-registered
                      (str "something else has registered " (pr-str taken) "; it is not replaced")
                      {:taken taken})
      (answer/reduce-answer surface/put-tool held (vals (:tools derived))))))

(def ^:private one-at-a-time
  "Held while the live registry is read and changed: `start!` and `stop!` each
   decide on what they read, in more steps than the registry's one."
  (Object.))

(defn- planned-change
  "Ok of what starting `derived` changes, or the refusal of `fits`:

     :start    the new start
     :earlier  the starts of the same domain it takes the place of, each with
               what it still owns
     :app      the application's new description, nil to leave it
     :was      its description until now"
  [{:keys [app domain]} derived]
  (let [live (registry/surface-value)
        domain-id (:domain/id domain)
        earlier (into [] (comp (filter #(= domain-id (:domain %))) (map #(ownership/still-held live %)))
                      (ownership/starts live))
        undescribed? (= (:app surface/empty-surface) (:app live))]
    (answer/bind (fits (ownership/apart-from live (mapv :id earlier)) derived)
                 (fn [_]
                   (answer/ok {:start {:id (random-uuid) :domain domain-id :surface derived
                                       :offers (ownership/offers derived) :ended (atom false)}
                               :earlier earlier
                               :app (when (or app undescribed?) (:app derived))
                               :was (:app live)})))))

(defn- end! [{:keys [ended]}] (reset! ended true))

(defn- within-this-registry
  "A function that calls its argument on the registry that is bound now, or on the
   one of the process, wherever it is called itself."
  []
  (let [bound registry/*state*]
    (fn [f] (registry/with-instance bound f))))

(defn- undo!
  "Take back what `change!` did of a planned change, all of it or a part."
  [{:keys [start earlier app was]}]
  (replace! [start] earlier)
  (when app (autonomous/set-app-info! was)))

(defn- change!
  "Make the planned change, then answer `(connect)`; the earlier starts have
   ended then. When any of it throws, it is undone and thrown on."
  [{:keys [start earlier app] :as planned} connect]
  (try
    (replace! earlier [start])
    (some-> app autonomous/set-app-info!)
    (let [connection (connect)]
      (run! end! earlier)
      connection)
    (catch Throwable t
      (undo! planned)
      (throw t))))

(defn start!
  "Let agents operate a domain; see the namespace for `opts`. Answers

     :start      a value naming this start
     :tools      the names of the tools, sorted
     :resources  the URIs of the resources, sorted
     :state      machine id -> the atom or Store that holds its state
     :bridge     the connection, when `:bridge` was given

   `stop!` takes that answer. When the options, the domain, a handler or the
   bridge's options are wrong it throws, and agents are offered what they were
   before. The app info is set when `:app` is given, or when nothing has set it.

   Starting a domain again replaces everything its earlier start offers, so
   what the new options leave out is gone. `stop!` the earlier start first: if
   you do not, its bridge stays open, and the agents on it reach the new tools.
   A start without `:state` begins with a new state; pass the `:state` of the
   earlier answer to go on with the old one.

   Another domain adds its own beside it. A tool or resource something else
   registered is never replaced: its id, its name or its URI is refused."
  [{:keys [bridge] :as opts}]
  (let [{derived :surface state :state} (or-throw (plan opts))]
    (locking one-at-a-time
      (let [planned (or-throw (planned-change opts derived))
            connection (change! planned #(some-> bridge ws/connect!))]
        (cond-> {:start (assoc (select-keys (:start planned) [:id :offers :ended]) :within (within-this-registry))
                 :tools (vec (sort (keys (:tools derived))))
                 :resources (vec (sort (keys (:resources derived))))
                 :state state}
          connection (assoc :bridge connection))))))

(defn stop!
  "Take back what `start!` answered and what is still this start's: its tools,
   its resources, its connection. What a later start has replaced since is that
   start's and stays; so does what the application itself registered under the
   same id, name or URI. A second `stop!` changes nothing. It acts on the
   registry the start was made in, whichever is bound now. The state is the
   caller's."
  [{:keys [bridge] {:keys [within] :as start} :start}]
  (some-> bridge ws/disconnect!)
  (when start
    (locking one-at-a-time
      (within #(withdraw! (ownership/held (registry/surface-value) start)))
      (end! start)))
  nil)
