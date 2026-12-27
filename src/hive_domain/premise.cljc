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
            [hive-domain.law-parameter :as law-parameter]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def valuation-budget
  "Most valuations the premises of one spec are evaluated under in one call,
   all of them together. What is left when it is spent is unknown."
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
;; An axis binds one value to every name in `:names`. Its values are those
;; `:declared` for it and those of its `:type`; `:refusal` says why they are not
;; all there is. "Never" is said only of axes without a refusal.

(defn- type-values
  [domain type-id]
  (let [{:keys [status values] :as derived} (state-domain/finite-domain domain type-id)]
    (if (= :derived status)
      {:values values}
      {:refusal (dissoc derived :status :schema)})))

(defn- state-axis
  "The states a law of `machine` is read at.

   A law checked on `transition` is read at the states that transition
   declares, or the machine's. Any other law is read wherever the machine can
   be: at the states the machine declares, those every transition declares
   for itself, and `:initial`, which together hold every reachable state. A
   machine that declares no states of its own has those of its type as well."
  [machine transition]
  (let [own (or (find transition :state-domain) (find machine :state-domain))
        declared (if transition
                   (some-> own val)
                   (concat (:state-domain machine)
                           (mapcat :state-domain (vals (:transitions machine)))
                           (some-> (find machine :initial) val vector)))]
    (cond-> {:names #{:state} :declared declared}
      (nil? own) (assoc :type (:state machine)))))

(defn- machine-axes
  [machine {:keys [checked-on]}]
  (let [transition (get-in machine [:transitions (:transition checked-on)])]
    (cond-> [(state-axis machine transition)]
      transition (conj {:names #{:input}
                        :declared (if (contains? checked-on :input)
                                    [(:input checked-on)]
                                    (:input-domain transition))}))))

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
  [[machine-id machine] {:keys [checked-on] :as law}]
  (let [transition (get-in machine [:transitions (:transition checked-on)])
        law (or (when transition
                  (:law (law-parameter/at-step law machine transition)))
                law)]
    {:machine machine-id
     :law law
     :axes (into (machine-axes machine law) (param-axes law))}))

(defn- uses
  "`{:machine id :law law :axes [...]}` for each use of the law, `:law` being
   the law as that use reads it, `:machine` only for a machine's."
  [domain law-id law]
  (let [params (param-axes law)
        machines (for [entry (sort-by key (:machines domain))
                       :when (machine-uses? (val entry) law-id law)]
                   (machine-use entry law))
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

(defn- enumerated
  "`axis` with its `:values`: those declared for it, then those of its type.
   `:refusal` says the type has more values than these."
  [values-of {:keys [declared type] :as axis}]
  (let [{:keys [values refusal]} (when type (values-of type))]
    (cond-> (assoc axis :values (into [] (comp cat (distinct)) [declared values]))
      refusal (assoc :refusal refusal))))

(defn- read-axes
  "The axes `expression` reads, enumerated."
  [values-of axes expression]
  (into []
        (comp (map #(axis-of axes %)) (distinct) (map #(enumerated values-of %)))
        (sort (expr/variables-in expression))))

(defn- outcomes-of
  "`[outcomes spent]`: what `expression` answers over the first `left`
   environments of `axes`, a set of `:holds`, `:fails` and `:raised`, and how
   many were evaluated. The first that holds decides."
  [expression axes left]
  (let [holds? (expr/compile-predicate expression)
        outcome #(try (if (holds? %) :holds :fails)
                      (catch #?(:clj Exception :cljs :default) _ :raised))]
    (reduce (fn [[found spent] environment]
              (let [seen (outcome environment)
                    now [(conj found seen) (inc spent)]]
                (if (= :holds seen) (reduced now) now)))
            [#{} 0] (take left (environments axes)))))

(defn- verdict
  "`[verdict left]` for one question (`questions`), asked with `left`
   valuations in the budget: `{:premise :holds}`, `{:premise :never}` or
   `{:premise :unknown :why ..}`. One valuation is enough for `:holds`.
   `:never` needs every one: where a type was not enumerated whole, one
   raised, or the budget ran out, a premise not seen to hold is unknown."
  [{:keys [expression axes size]} left]
  (let [[found spent] (outcomes-of expression axes left)
        refusal (some :refusal axes)]
    [(cond
       (:holds found) {:premise :holds}
       refusal {:premise :unknown :why refusal}
       (:raised found) {:premise :unknown :why {:reason :evaluation-raised}}
       (> size left) {:premise :unknown :why {:reason :budget :limit valuation-budget}}
       :else {:premise :never})
     (- left spent)]))

(def ^:private product
  "Multiplication of axis sizes that cannot overflow on the JVM."
  #?(:clj *' :cljs *))

(defn- questions
  "One question per use of every law with a premise: the `:law`, its
   `:position` among the law's uses, the `:machine` of a machine's use, the
   premise `:expression` as that use reads it, the enumerated `:axes` it reads
   and the `:size` of their product."
  [domain]
  (let [values-of (memoize #(type-values domain %))]
    (for [[id law] (sort-by key (:laws domain))
          :when (declared/premise law)
          [position use] (map-indexed vector (uses domain id law))
          :let [[_ expression] (declared/premise (:law use))
                axes (read-axes values-of (:axes use) expression)]]
      (merge (select-keys use [:machine])
             {:law id :position position :expression expression :axes axes
              :size (transduce (map (comp count :values)) product 1 axes)}))))

(defn- verdicts
  "Law id -> the verdict of each of its uses, in order, each with the
   `:machine` it is of. The questions share one `valuation-budget`, the
   smallest asked first, so a large premise leaves none for another large one
   and does not starve a small one."
  [domain]
  (let [ask (fn [[answers left] {:keys [law position] :as question}]
              (let [[answer left] (verdict question left)]
                [(assoc-in answers [law position]
                           (merge (select-keys question [:machine]) answer))
                 left]))
        [answers] (reduce ask [(sorted-map) valuation-budget]
                          (sort-by (juxt :size :law :position) (questions domain)))]
    (update-vals answers #(mapv val (sort-by key %)))))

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
   obligations of its vacuous invariants refused."
  [report machine-id projection]
  (let [vacuous (get-in report [:in machine-id])]
    (cond-> projection
      (and (seq vacuous) (get-in projection [:ansatz :obligations]))
      (update-in [:ansatz :obligations] update-vals
                 #(cond-> % (contains? vacuous (:invariant %))
                          (assoc :status :unsupported :reason :vacuous-premise))))))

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
