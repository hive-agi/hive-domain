(ns hive-domain.premise
  "Whether the premise of a law can hold at all.

   A law whose `:when` holds nowhere is kept by everything: it enforces
   nothing, and a proof or a model check of it says nothing. So a premise that
   is false by its form is refused (`refusals`); one that evaluation finds
   true under no valuation of the variables it reads is VACUOUS, reported and
   given no evidence; and one that cannot be evaluated, because a type it
   reads has no finite enumeration, is UNKNOWN and reported as that.

   The valuations are those of every use the domain makes of the law: the
   states of a machine that keeps it, the states and inputs of the transition
   it is checked on, the arguments and result of a method that names it, or,
   for a law nothing uses, its own `:params`."
  (:require [hive-domain.declared :as declared]
            [hive-domain.expr :as expr]
            [hive-domain.facet :as facet]
            [hive-domain.state-domain :as state-domain]
            [hive-domain.law-parameter :as law-parameter]
            [malli.core :as m]
            [hive-domain.expr.reading :as reading]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def valuation-budget
  "Maximum valuations evaluated per distinct premise question. An unrelated
   question cannot change the answer by consuming its budget. Changing this
   number invalidates stored bundles: one whose premise lists differ from those
   computed under the new number is `:unsupported` until `prove` runs again."
  100000)

(defn false-by-form?
  "True for an expression that holds nowhere whatever it is evaluated in: nil
   and false, bare or as a literal."
  [expression]
  (contains? #{nil false [:literal nil] [:literal false]} expression))

(defn refusals
  "One error per law of the normalized `domain` whose premise is false by its
   form."
  [{:keys [laws]}]
  (vec (for [[id law] (sort-by key laws)
             :let [[_ expression :as premise] (declared/premise law)]
             :when (and premise (false-by-form? expression))]
         {:kind :law :subject [:law id :when] :reason :premise-never-holds
          :when expression})))

;; --- the valuations of one use -----------------------------------------------------
;; An axis binds one value to every name in `:names`. Its values are those the
;; domain declares at the paths in `:declared` and those of its `:type`;
;; `:refusal` says why they are not all there is. "Never" is said only of axes
;; without a refusal.

(defn- type-values
  [domain type-id]
  (let [{:keys [status values] :as derived} (state-domain/finite-domain domain type-id)]
    (if (= :derived status)
      {:values values}
      {:refusal (dissoc derived :status :schema)})))

(defn- state-axis
  "The states a law of the machine is read at.

   A law checked on a transition is read at the states that transition
   declares, or the machine's. Any other law is read wherever the machine can
   be: at the states the machine declares, those every transition declares
   for itself, and `:initial`, which together hold every reachable state. A
   machine that declares no states of its own has those of its type as well."
  [[machine-id machine] transition-id]
  (let [transition (get-in machine [:transitions transition-id])
        here [:machines machine-id]
        states-of #(conj here :transitions % :state-domain)
        own (cond
              (contains? transition :state-domain) (states-of transition-id)
              (contains? machine :state-domain) (conj here :state-domain))
        declared (if transition
                   (when own [own])
                   (concat [(conj here :state-domain)]
                           (map states-of (keys (:transitions machine)))
                           (when (some? (:initial machine)) [(conj here :initial)])))]
    (cond-> {:names #{:state} :declared (vec declared)}
      (nil? own) (assoc :type (:state machine)))))

(defn- machine-axes
  [[machine-id machine :as entry] law-id {:keys [checked-on]}]
  (let [transition-id (:transition checked-on)]
    (cond-> [(state-axis entry transition-id)]
      (get-in machine [:transitions transition-id])
      (conj {:names #{:input}
             :declared [(if (contains? checked-on :input)
                          [:laws law-id :checked-on :input]
                          [:machines machine-id :transitions transition-id :input-domain])]}))))

(defn- method-axes
  "The arguments and the result of a method, `:input` being the first argument
   too. `:args`, the whole argument vector, has no type of its own."
  [{:keys [signature output]}]
  (into [{:names #{:output} :type output}]
        (map-indexed (fn [position type-id]
                       {:type type-id
                        :names (cond-> #{(keyword (str "arg" position))}
                                 (zero? position) (conj :input))}))
        signature))

(defn- param-axes [law]
  (mapv (fn [[param type-id]] {:names #{param} :type type-id}) (:params law)))

(defn- machine-uses?
  [machine law-id law]
  (or (contains? (:transitions machine) (get-in law [:checked-on :transition]))
      (boolean (some #{law-id} (concat (:invariants machine) (:liveness machine))))))

(defn- method-uses-axes
  "The axes of a law named by `method`: the method's, after the parameters the
   law types itself. A parameter typed as the method types it is the same
   value (`:input` is `:arg0`), so the method's axis stands for it."
  [params method]
  (let [axes (method-axes method)
        same? (fn [{:keys [names type]}]
                (some #(and (= type (:type %)) (some (:names %) names)) axes))]
    (into (vec (remove same? params)) axes)))

(defn- machine-use
  "The use machine `machine-id` makes of the law. A law checked on a transition
   is bound there (`hive-domain.law-parameter/at-step`); one that cannot be,
   which `check` refuses, is read as written."
  [[machine-id machine :as entry] law-id {:keys [checked-on] :as law}]
  (let [transition (get-in machine [:transitions (:transition checked-on)])
        law (or (when transition
                  (:law (law-parameter/at-step law machine transition)))
                law)]
    {:machine machine-id
     :law law
     :axes (into (machine-axes entry law-id law) (param-axes law))}))

(defn- uses
  "`{:machine id :law law :axes [...]}` for each use of the law, `:law` being
   the law as that use reads it, `:machine` only for a machine's."
  [domain law-id law]
  (let [params (param-axes law)
        machines (for [entry (sort-by key (:machines domain))
                       :when (machine-uses? (val entry) law-id law)]
                   (machine-use entry law-id law))
        methods (for [method (facet/binding-methods domain law-id)]
                  {:law law :axes (method-uses-axes params method)})]
    (or (seq (concat machines methods)) [{:law law :axes params}])))

(defn- axis-of
  [axes variable]
  (or (first (filter #(contains? (:names %) variable) axes))
      {:names #{variable} :refusal {:reason :untyped-variable :variable variable}}))

(defn- environments
  "Lazily, every environment the `axes` give."
  [axes]
  (reduce (fn [found {:keys [names values]}]
            (for [environment found value values]
              (into environment (map (fn [n] [n value])) names)))
          [{}] axes))

(defn- declared-at
  "The values `domain` declares at `path`: those of a list, or the one value of
   a machine's `:initial` or of the `:input` a law is checked on."
  [domain path]
  (let [found (get-in domain path)]
    (if (contains? #{:initial :input} (peek path)) [found] found)))

(defn- joined
  "The `:values` of `lists`, one list after the other, and under `:read` how
   each value reads: a value is left out only after one that reads the same."
  [lists]
  (let [[kept readings]
        (reduce (fn [[kept readings seen :as found] [value reading]]
                  (if (contains? seen reading)
                    found
                    [(conj kept value) (conj readings reading) (conj seen reading)]))
                [[] [] #{}]
                (mapcat #(map vector (:values %) (:read %)) lists))]
    {:values kept :read readings}))

(defn- enumerator
  "A function from an axis to that axis with its `:values`, those declared for
   it, then those of its type, and under `:read` how each one reads
   (`hive-domain.expr.reading/as-read`). `:refusal` says the type has more
   values than these.

   How the values of a type read, or those of a list `domain` declares, is
   worked out once and shared by every law. A list is known by its path, not by
   its value: two lists that are `=` need not read the same."
  [domain]
  (let [known (volatile! {})
        one-object (fn [reading]
                     (or (get @known reading)
                         (do (vswap! known assoc reading reading) reading)))
        listed (fn [values]
                 {:values values :read (mapv (comp one-object reading/as-read) values)})
        at-path (memoize #(listed (declared-at domain %)))
        of-type (memoize #(let [found (type-values domain %)]
                            (merge found (listed (:values found)))))
        members (memoize (fn [paths type]
                           (let [typed (when type (of-type type))]
                             (merge (joined (concat (map at-path paths) [typed]))
                                    (select-keys typed [:refusal])))))]
    (fn [{:keys [declared type] :as axis}]
      (merge axis (members declared type)))))

(defn- read-axes
  "The axes `expression` reads, enumerated."
  [enumerated axes expression]
  (into []
        (comp (map #(axis-of axes %)) (distinct) (map enumerated))
        (sort (expr/variables-in expression))))

(defn- outcomes-of
  "Continue a question for at most `limit` valuations, stopping at a witness."
  [{:keys [axes outcome found spent] :as query} limit]
  (let [[seen n] (reduce (fn [[seen n] environment]
                           (let [answer (outcome environment)
                                 now [(conj seen answer) (inc n)]]
                             (if (= :holds answer) (reduced now) now)))
                         [found 0] (take limit (drop spent (environments axes))))]
    (assoc query :found seen :spent (+ spent n))))

(defn- probe
  "Give every distinct question a short first pass before any exhaustive pass."
  [{:keys [expression size] :as question}]
  (let [holds? (expr/compile-predicate expression)
        outcome #(try (if (holds? %) :holds :fails)
                      (catch #?(:clj Exception :cljs :default) _ :raised))
        query (assoc question :outcome outcome :found #{} :spent 0)]
    (outcomes-of query (min 4 size valuation-budget))))

(defn- verdict
  "Answer a sampled question. A witness is enough; a negative answer needs
   complete enumeration, with no refused axis or raised evaluation."
  [{:keys [axes size found spent]}]
  (let [refusal (some :refusal axes)]
    (cond
      (:holds found) {:premise :holds}
      refusal {:premise :unknown :why refusal}
      (:raised found) {:premise :unknown :why {:reason :evaluation-raised}}
      (> size spent) {:premise :unknown :why {:reason :budget :limit valuation-budget}}
      :else {:premise :never})))

(def ^:private product
  "Multiplication of axis sizes that cannot overflow on the JVM."
  #?(:clj *' :cljs *))

(defn- questions
  "One question per use of every law with a premise: the `:law`, its
   `:position` among the law's uses, the `:machine` of a machine's use, the
   premise `:expression` as that use reads it, the enumerated `:axes` it reads
   and the `:size` of their product."
  [domain]
  (let [enumerated (enumerator domain)]
    (for [[id law] (sort-by key (:laws domain))
          :when (declared/premise law)
          [position use] (map-indexed vector (uses domain id law))
          :let [[_ expression] (declared/premise (:law use))
                axes (read-axes enumerated (:axes use) expression)]]
      (merge (select-keys use [:machine])
             {:law id :position position :expression expression :axes axes
              :size (transduce (map (comp count :values)) product 1 axes)}))))

(defn- question-key
  "Identity of a question, independent of who asks it or names the value types.
   Questions with equal keys read one expression over the same values in the
   same order, which `=` of the two would not say."
  [{:keys [expression axes]}]
  [(reading/as-read expression)
   (mapv (fn [{:keys [names read refusal]}] [names read (reading/as-read refusal)]) axes)])

(defn- finish
  "Continue a probed question within its own remaining allowance."
  [{:keys [spent found size] :as query}]
  (verdict (if (or (:holds found) (= size spent))
             query
             (outcomes-of query (- valuation-budget spent)))))

(defn- verdicts
  "Law id -> its use verdicts, in order. Equal questions share an answer, never
   a budget with a different question. Probe all distinct questions first."
  [domain]
  (let [groups (group-by question-key (questions domain))
        probed (mapv (fn [uses] [(probe (first uses)) uses]) (vals groups))
        answers (for [[query uses] probed
                      :let [answer (finish query)]
                      {:keys [law position machine]} uses]
                  [law position (cond-> answer machine (assoc :machine machine))])]
    (update-vals (reduce (fn [by-law [law position answer]]
                           (assoc-in by-law [law position] answer))
                         {} answers)
                 (fn [uses] (mapv val (sort-by key uses))))))

;; --- what check and compilation read ---------------------------------------------------

(defn report
  "What the premises of the normalized `domain` can do: `:vacuous`, the laws
   whose premise holds under no valuation of any use; `:unknown`, law id -> why
   some use could not be decided; `:in`, machine id -> the laws vacuous on
   that machine, a law another machine gives a premise that holds included.

   Every premise is evaluated here and nowhere else: `check` and compilation
   make one report and pass it on."
  [domain]
  (reduce (fn [found [id outcomes]]
            (let [unknown (some :why outcomes)
                  nowhere (filter #(= :never (:premise %)) outcomes)]
              (cond-> (reduce #(update-in %1 [:in %2] (fnil conj #{}) id)
                              found (keep :machine nowhere))
                unknown (assoc-in [:unknown id] unknown)
                (= (count nowhere) (count outcomes)) (update :vacuous conj id))))
          {:vacuous [] :unknown (sorted-map) :in {}}
          (sort-by key (verdicts domain))))

(defn findings
  "The keys a `report` adds to what `check` answers, each only when it names a
   law."
  [{:keys [vacuous unknown]}]
  (cond-> {}
    (seq vacuous) (assoc :vacuous-premises vacuous)
    (seq unknown) (assoc :unknown-premises unknown)))

(defn recorded
  "`findings` as an evidence bundle records them: both lists, law id ->
   `{:reason ..}`, an empty one included."
  [{:keys [vacuous-premises unknown-premises]}]
  {:vacuous-premises (into (sorted-map) (map #(vector % {:reason :vacuous-premise}))
                           vacuous-premises)
   :unknown-premises (into (sorted-map) unknown-premises)})

(defn tests-on
  "`tests` (law id -> a test run) without those of the laws that prove nothing
   on machine `machine-id` of `artifact`: a test does not say which machine's
   states it drew, so there it earns the law nothing."
  [{:keys [report]} machine-id tests]
  (apply dissoc tests (get-in report [:machine-checks machine-id :vacuous-premises])))

;; --- no evidence for a vacuous law -------------------------------------------------------

(defn marked
  "`laws` (id -> law) with `:vacuous? true` on those `report` finds vacuous on
   machine `machine-id`. `hive-domain.lower.inductive` gives no step such a law
   as a hypothesis: it holds wherever the machine can be, so it adds nothing,
   and it is never proven, so what assumed it would stay open. A law whose
   premise is unknown is not marked."
  [report machine-id laws]
  (reduce (fn [found id]
            (cond-> found (contains? found id) (assoc-in [id :vacuous?] true)))
          laws
          (get-in report [:in machine-id])))

(defn withhold-law
  "`compiled`, a compiled law, its proof obligation refused when the premise
   `report` finds the law vacuous."
  [{:keys [vacuous]} {:keys [id ansatz] :as compiled}]
  (cond-> compiled
    (and ansatz (some #{id} vacuous))
    (update :ansatz assoc :status :unsupported :refusal {:reason :vacuous-premise})))

(defn withhold-inductive
  "`projection`, what the facets compile of machine `machine-id`, the inductive
   obligations of its vacuous invariants and the ranking obligations of its
   vacuous temporal laws refused."
  [report machine-id projection]
  (let [vacuous (get-in report [:in machine-id])]
    (cond-> projection
      (and (seq vacuous) (get-in projection [:ansatz :obligations]))
      (update-in [:ansatz :obligations] update-vals
                 #(cond-> % (contains? vacuous (or (:invariant %) (:liveness %)))
                          (assoc :status :unsupported :reason :vacuous-premise))))))

(defn marked-in
  "The laws of the compiled `artifact` as `marked` gave them to the lowering of
   machine `machine-id`, read back from the obligations `withhold-inductive`
   refused, so that no premise is evaluated again."
  [{:keys [laws machines]} machine-id]
  (transduce (comp (filter #(= :vacuous-premise (:reason %))) (keep :invariant))
             (completing #(assoc-in %1 [%2 :vacuous?] true))
             laws
             (vals (get-in machines [machine-id :ansatz :obligations]))))

(defn earned
  "`data`, what the runs over `artifact` found, without the claims a vacuous
   law would take from it: a test of the law, and its place among the laws a
   model check covered. A violation is kept as found."
  [{:keys [report]} data]
  (let [vacuous (set (:vacuous-premises report))
        covered (fn [ids run]
                  (cond-> (update run :laws #(filterv (complement ids) %))
                    (:recheck run) (update-in [:recheck :laws] #(filterv (complement ids) %))))
        checked (fn [[machine-id run]]
                  (let [here (get-in report [:machine-checks machine-id :vacuous-premises])]
                    [machine-id (covered (into vacuous here) run)]))]
    (cond-> data
      (:tests data) (update :tests #(apply dissoc % vacuous))
      (:model-checks data) (update :model-checks #(into {} (map checked) %)))))

(m/=> outcomes-of [:=> [:cat :map nat-int?] :map])
(m/=> probe [:=> [:cat :map] :map])
(m/=> verdict [:=> [:cat :map] :map])
(m/=> question-key [:=> [:cat :map] [:tuple :any [:vector [:tuple [:set :keyword] [:vector :any] :any]]]])
(m/=> finish [:=> [:cat :map] :map])
(m/=> verdicts [:=> [:cat :map] :map])
