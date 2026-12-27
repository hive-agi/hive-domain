(ns hive-domain.flow
  "Information-flow labels over the DomainSpec IR.

   A domain may declare `:flow/lattice`, the order of its levels, lowest
   first. A variable — a state field, or an input field — may then carry a
   `:flow/level`. Two rules follow from that order:

   - a value of a HIGHER level may not reach a variable of a LOWER level,
     unless the subject declassifies that flow with `:declassify {:reason ...}`;
   - an updated variable declares the variables it may be derived from in
     `:derives`, and every dependency its expressions read must be one of them.

   A dependency is EXPLICIT when an update expression reads it and IMPLICIT
   when the guard reads it: a guard on a `:secret` variable decides, and so
   leaks into, the `:public` variable it guards, whether or not the update
   itself ever reads the secret.

   Everything here is pure and portable, and every check is silent about a
   domain that carries no flow annotation of its own.

   Known limits. The check is conservative: a record it cannot list field by
   field is one variable at the join of every label its schema reaches, and a
   read through a field takes the join of every label the types of that field
   reach, so it may refuse a lawful flow. It models the explicit flow of an
   update expression and the implicit flow of the guard into the updates it
   decides, nothing else: whether a transition fires at all, how long it takes
   and what lies outside the state and input records are not judged."
  (:require [hive-domain.expr :as expr]
            [malli.core :as m]
            [hive-domain.declared :as declared]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def reasons
  "The closed set of reasons a flow annotation is refused for."
  #{:unlawful-flow :undeclared-dependency :unknown-level :no-lattice
    :stray-derives :unlabelled})

(def Violation
  "One flow refusal. `:subject` is `[machine-id :transition id :updates]`, or
   `[:domain/id id]` for a domain-wide one. `:target` is the variable that
   receives the flow, `:source` the variable it comes from (`[:input f]` for an
   input field), and `:via` whether it arrived through the guard (implicit) or
   an update expression (explicit)."
  [:map
   [:kind [:= :flow]]
   [:reason (into [:enum] (sort reasons))]
   [:subject [:and vector? [:cat :keyword :keyword [:* any?]]]]
   [:target {:optional true} any?]
   [:target-level {:optional true} :keyword]
   [:source {:optional true} any?]
   [:source-level {:optional true} :keyword]
   [:via {:optional true} [:enum :guard :update]]
   [:field {:optional true} :keyword]
   [:message :string]])

(def ^:private any-level
  "The wildcard of a declassification edge."
  :any)

;; --- the lattice -------------------------------------------------------------

(defn lattice
  "`:flow/lattice` of `domain`, or nil when it declares none."
  [domain]
  (:flow/lattice domain))

(defn rank
  "The position of `level` in `levels`, or nil when it is not a level."
  [levels level]
  (first (keep-indexed (fn [index candidate]
                         (when (= candidate level) index))
                       levels)))

(defn- levelled-map?
  "True when `x` is a map carrying a level or field labels of its own."
  [x]
  (and (map? x) (or (contains? x :flow/level) (seq (:flow/fields x)))))

(defn- labelled-map?
  "True when `x` is a map carrying a flow annotation: a level, field labels or
   a declassification."
  [x]
  (or (levelled-map? x) (and (map? x) (contains? x :declassify))))

(defn labelled?
  "True when `domain` carries any flow annotation at all: a lattice, a level
   or field label on a type or machine, or a `:derives` or `:declassify`
   anywhere in a transition, an operation or a method. A domain carrying none
   is unlabelled and is never checked."
  [domain]
  (boolean
   (or (seq (:flow/lattice domain))
       (some labelled-map? (vals (:types domain)))
       (some (fn [operation]
               (some #(and (map? %) (or (contains? % :derives) (contains? % :declassify)))
                     (cons operation (when (map? operation) (:methods operation)))))
             (vals (:operations domain)))
       (some (fn [[_ machine]]
               (or (labelled-map? machine)
                   (some (fn [[_ transition]]
                           (and (map? transition)
                                (or (contains? transition :derives)
                                    (contains? transition :declassify))))
                         (:transitions machine))))
             (:machines domain)))))

;; --- variables and their levels ----------------------------------------------

(defn- field-entry
  "The field keyword one `:map` child declares, else nil: `[field schema]`,
   `[field properties schema]`, or a bare keyword `field`."
  [entry]
  (cond
    (keyword? entry) entry
    (vector? entry) (when (keyword? (first entry)) (first entry))
    :else nil))

(defn- record-fields
  "The field keywords a `:map` schema form declares, in order, or nil when the
   form is not a literal `:map` listable field by field: any other schema form,
   and a `[:map]` with no child."
  [schema]
  (when (and (vector? schema) (= :map (first schema)))
    (let [children (if (map? (second schema)) (drop 2 schema) (rest schema))]
      (seq (into [] (keep field-entry) children)))))

(defn- schema-parts
  "The schema forms `schema` is a conjunction of: the children of an
   `[:and ..]`, recursively, else `schema` itself."
  [schema]
  (if (and (vector? schema) (= :and (first schema)))
    (mapcat schema-parts (if (map? (second schema)) (drop 2 schema) (rest schema)))
    [schema]))

(defn- map-form?
  "True when `x` is a literal `[:map ..]` schema form."
  [x]
  (and (vector? x) (= :map (first x))))

(defn- record-definitions
  "`{:definitions :maps :opaque?}` of the type `type-id`: its definition and
   that of every type its `:schema` references, directly or inside an
   `[:and ..]`, each once, and the `:map` forms those schemas hold.

   `:opaque?` is true when a schema of that closure is neither a literal
   `:map` nor a reference, or a reference names no type declared as a map: its
   fields and labels cannot all be read here."
  [domain type-id]
  (loop [pending [type-id] seen #{} definitions [] maps [] opaque? false]
    (if-let [[id & more] (seq pending)]
      (let [definition (get-in domain [:types id])]
        (cond
          (contains? seen id)
          (recur (vec more) seen definitions maps opaque?)

          (not (map? definition))
          (recur (vec more) (conj seen id) definitions maps true)

          :else
          (let [parts (schema-parts (:schema definition))]
            (recur (into (vec more) (filter keyword?) parts)
                   (conj seen id)
                   (conj definitions definition)
                   (into maps (filter map-form?) parts)
                   (or opaque? (not-every? #(or (map-form? %) (keyword? %)) parts))))))
      {:definitions definitions :maps maps :opaque? opaque?})))

(defn- reachable-definitions
  "The definition of the type `type-id` and of every type its `:schema` names
   anywhere inside it, under any combinator, each once."
  [domain type-id]
  (loop [pending [type-id] seen #{} definitions []]
    (if-let [[id & more] (seq pending)]
      (let [definition (get-in domain [:types id])]
        (if (or (contains? seen id) (not (map? definition)))
          (recur (vec more) (conj seen id) definitions)
          (recur (into (vec more)
                       (filter keyword?)
                       (tree-seq coll? seq (:schema definition)))
                 (conj seen id)
                 (conj definitions definition))))
      definitions)))

(defn- join
  "The highest of the non-nil `candidates` in `levels`, or nil when there is
   none. A candidate `levels` does not hold is answered first, unranked."
  [levels candidates]
  (let [present (remove nil? candidates)]
    (or (first (remove #(rank levels %) present))
        (last (sort-by #(rank levels %) present)))))

(defn- record-level
  "The level of a whole read of the type `type-id`: the highest `:flow/level`
   and field label of its definition and of every type it references, or nil
   when none declares one."
  [domain levels type-id]
  (let [definitions (:definitions (record-definitions domain type-id))]
    (join levels (concat (map :flow/level definitions)
                         (mapcat (comp vals :flow/fields) definitions)))))

(defn- opaque?
  "True when the fields and labels of the type `type-id` cannot all be read
   here (see `record-definitions`)."
  [domain type-id]
  (:opaque? (record-definitions domain type-id)))

(defn- reachable-parts
  "`[{:level :definition}]`: every `:flow/level` and every `:flow/fields`
   value of the type `type-id` and of every type its `:schema` names anywhere
   inside it (see `reachable-definitions`), each with the definition carrying
   it."
  [domain type-id]
  (for [definition (reachable-definitions domain type-id)
        level (cons (:flow/level definition) (vals (:flow/fields definition)))
        :when (some? level)]
    {:level level :definition definition}))

(defn- reachable-labels
  "Every level `reachable-parts` answers for the type `type-id`."
  [domain type-id]
  (map :level (reachable-parts domain type-id)))

(defn- field-levels
  "`{field level}` of the record type `type-id`, whose fields are those its
   `:map` forms list and those a `:flow/fields` of it or of a type it
   references labels. A field takes its highest field label, else the type's
   level, else `fallback`. A declared level the lattice does not hold is
   reported by the caller, never corrected here."
  [domain levels type-id fallback]
  (let [{:keys [definitions maps]} (record-definitions domain type-id)
        declared (or (join levels (map :flow/level definitions)) fallback)
        labels (apply merge-with (fn [a b] (join levels [a b]))
                      (map :flow/fields definitions))
        fields (distinct (concat (mapcat record-fields maps)
                                 (keys labels)))]
    (into {} (map (fn [field] [field (or (get labels field) declared)])) fields)))

(defn- listable?
  "True when the `:schema` of the type `type-id` is itself a literal `:map`
   listing a field."
  [domain type-id]
  (boolean (record-fields (get-in domain [:types type-id :schema]))))

(defn- state-levels
  "`{state-field level}` of machine `machine` of `domain`, plus `[:state]` at
   the state type's own level when the type lists no field. An opaque state
   type (see `record-definitions`) lists none: its `[:state]` is the join of
   the machine's level and of every label reachable from the type."
  [domain levels machine lowest]
  (let [type-id (:state machine)
        own (:flow/level machine)
        fallback (or own lowest)]
    (if (opaque? domain type-id)
      {[:state] (join levels (cons own (reachable-labels domain type-id)))}
      (cond-> (field-levels domain levels type-id fallback)
        (not (listable? domain type-id))
        (assoc [:state] (or (record-level domain levels type-id) fallback))))))

(defn- input-levels
  "`{[input field] level}` of transition `transition` of `domain`, plus
   `[:input]` at the input type's own level when the type lists no field. An
   opaque input type (see `record-definitions`) lists none: its `[:input]` is
   the join of every label reachable from the type, or nil when none is."
  [domain levels transition lowest]
  (let [type-id (:input transition)]
    (if (opaque? domain type-id)
      {[:input] (join levels (reachable-labels domain type-id))}
      (cond-> (into {} (map (fn [[field level]] [[:input field] level]))
                    (field-levels domain levels type-id lowest))
        (not (listable? domain type-id))
        (assoc [:input] (or (record-level domain levels type-id) lowest))))))

(defn- read-variables
  "The variables one read path denotes: `[:state f]` is the state field `f`,
   `[:input f]` the input field `f`, and a whole-record read `[:state]` or
   `[:input]` every field of that record, or the record itself when its fields
   are not listed in `state` and `input`."
  [[root field] state input]
  (case root
    :state (cond (keyword? field) [field]
                 (contains? state [:state]) [[:state]]
                 :else (or (keys state) [[:state]]))
    :input (cond (keyword? field) [[:input field]]
                 (contains? input [:input]) [[:input]]
                 :else (or (keys input) [[:input]]))
    []))

(defn- reads
  "The variables `expression` reads, a whole-record read expanded over every
   field of `state` and `input`."
  [expression state input]
  (into #{} (mapcat #(read-variables % state input)) (expr/read-paths expression)))

(defn- input-read?
  "True when `variable` names an input, an input field `[:input f]` or the whole
   input `[:input]`."
  [variable]
  (and (vector? variable) (= :input (first variable))))

;; --- dependencies ------------------------------------------------------------

(defn dependencies
  "`{updated-variable #{variable ...}}`: what each variable a `transition`
   updates depends on.

   The update expression of a variable contributes its reads as EXPLICIT
   dependencies; the guard contributes its own reads to EVERY updated variable
   as IMPLICIT ones, since the guard decides whether any of them happens at
   all. Every updated variable is a key, even one with no dependency, and the
   value is a plain set, so `(get result variable)` is that update's whole
   dependency set. `state` and `input` are the `{field level}` maps of the
   transition's records, over which a whole-record read is expanded."
  ([transition] (dependencies transition {} {}))
  ([transition state input]
   (let [guard-reads (reads (declared/guard transition false) state input)]
     (into {}
           (map (fn [[field expression]]
                  [field (into (reads expression state input) guard-reads)]))
           (:updates transition)))))

;; --- declassification --------------------------------------------------------

(defn declassifications
  "Every declassification `subject` declares, as a vector of
   `{:from :to :reason}`, `:any` naming a wildcard.

   A bare `{:reason ...}` declassifies every flow of the subject, hence both
   wildcards; an `{:from :to :reason}` map, or a vector of them, declassifies
   each edge it names."
  [subject]
  (if-not (map? subject)
    []
    (let [declared (:declassify subject)
          edges (cond
                  (nil? declared) []
                  (map? declared) (if (contains? declared :reason)
                                    (if (or (contains? declared :from)
                                            (contains? declared :to))
                                      [declared]
                                      [{:from any-level :to any-level
                                        :reason (:reason declared)}])
                                    [])
                  (sequential? declared) (filter map? declared)
                  :else [])]
      (vec (map (fn [edge] {:from (get edge :from any-level)
                            :to (get edge :to any-level)
                            :reason (:reason edge)})
                edges)))))

(defn- declassifies?
  "True when one of `edges` covers a flow from level `from` to level `to`."
  [edges from to]
  (boolean
   (some (fn [{edge-from :from edge-to :to}]
           (and (or (= any-level edge-from) (= from edge-from))
                (or (= any-level edge-to) (= to edge-to))))
         edges)))

(defn- named
  "`edges` of `subject`, each naming `path` as its subject."
  [path subject]
  (map #(assoc % :subject path) (declassifications subject)))

(defn- sites
  "Every place of `domain` that may declare a declassification, as
   `[path subject]`: a type, an operation and its methods, a machine and its
   transitions."
  [domain]
  (concat
   (for [[id type] (sort-by key (:types domain))]
     [[:type id] type])
   (mapcat (fn [[id operation]]
             (cons [[:operation id] operation]
                   (keep-indexed (fn [index method]
                                   (when (map? method) [[:operation id :methods index] method]))
                                 (:methods operation))))
           (sort-by key (:operations domain)))
   (mapcat (fn [[id machine]]
             (cons [[:machine id] machine]
                   (map (fn [[transition-id transition]]
                          [[:machine id :transition transition-id] transition])
                        (sort-by key (:transitions machine)))))
           (sort-by key (:machines domain)))))

(defn declassifications-of
  "Every declassification `domain` declares, as data named by where it sits:
   `{:subject [section id ...] :from :to :reason}`.

   The compile report lists them, so a reader sees what a compile stepped
   over and why."
  [domain]
  (into [] (mapcat (fn [[path subject]] (named path subject)) (sites domain))))

(defn- command-declassifications
  "The declassifications on the operations `machine` commands and on their
   methods: a command names its operation, so the site is the same one."
  [domain machine]
  (into []
        (mapcat (fn [[_ {:keys [operation]}]]
                  (let [declared (get-in domain [:operations operation])]
                    (into (declassifications declared)
                          (mapcat declassifications (:methods declared))))))
        (:commands machine)))

(defn- declassification-edges
  "Every declassification covering one update of `transition`: the
   transition's own, its machine's, the commanded operations' and their
   methods', and both endpoint types'."
  [domain machine transition source]
  (let [source-type (if (input-read? source) (:input transition) (:state machine))]
    (into (vec (concat (declassifications transition)
                       (declassifications machine)
                       (command-declassifications domain machine)))
          (concat (declassifications (get-in domain [:types (:state machine)]))
                  (declassifications (get-in domain [:types source-type]))))))

(defn- field-schemas
  "`{field [schema ...]}`: the value schemas the `:map` forms `maps` give each
   field they list."
  [maps]
  (reduce (fn [acc entry]
            (if (and (vector? entry) (keyword? (first entry)) (< 1 (count entry)))
              (update acc (first entry) (fnil conj []) (peek entry))
              acc))
          {}
          (mapcat #(if (map? (second %)) (drop 2 %) (rest %)) maps)))

(defn- field-parts
  "`{field [{:level :definition}]}` of the fields the `:map` forms `maps` list
   whose value schema names a labelled type, under any combinator: the
   `reachable-parts` of every type it names."
  [domain maps]
  (into {}
        (keep (fn [[field schemas]]
                (when-let [parts (->> schemas
                                      (mapcat #(tree-seq coll? seq %))
                                      (filter keyword?)
                                      (mapcat #(reachable-parts domain %))
                                      distinct
                                      seq)]
                  [field (vec parts)])))
        (field-schemas maps)))

(defn- nested-parts
  "`{variable [{:level :definition}]}`: the labels the value types of the
   fields of `machine`'s state type and of `transition`'s input type carry (see
   `field-parts`), keyed `field` and `[:input field]`. An opaque record lists
   no field and contributes none."
  [domain machine transition]
  (let [parts (fn [type-id]
                (when-not (opaque? domain type-id)
                  (field-parts domain (:maps (record-definitions domain type-id)))))]
    (merge (parts (:state machine))
           (into {} (map (fn [[field p]] [[:input field] p])) (parts (:input transition))))))

;; --- violations --------------------------------------------------------------

(defn- violation
  [subject reason message witness]
  (merge {:kind :flow :reason reason :subject subject :message message}
         witness))

(defn- unknown-level
  "The violation of a level `subject` names that `levels` does not hold, or
   nil."
  [subject levels level field]
  (when (and (some? level) (nil? (rank levels level)))
    (violation subject :unknown-level
               (str "level " (pr-str level) " is not in the flow lattice")
               {:target field :target-level level})))

(defn- unlawful-flow
  "The violation of one dependency of `target` when it lowers the level and no
   declassification covers it, or nil."
  [levels subject target target-level source source-level via edges]
  (let [from (rank levels source-level)
        to (rank levels target-level)]
    (when (and (some? from) (some? to) (< to from)
               (not (declassifies? edges source-level target-level)))
      (violation subject :unlawful-flow
                 (str (pr-str source) " at " (name source-level)
                      " flows into " (pr-str target) " at " (name target-level)
                      " without a :declassify reason")
                 {:target target :target-level target-level
                  :source source :source-level source-level :via via}))))

(defn- undeclared-dependency
  "The violation of one dependency of `target` that `declared` leaves out, or
   nil."
  [subject target source via declared]
  (when-not (contains? (set declared) source)
    (violation subject :undeclared-dependency
               (str (pr-str target) " depends on " (pr-str source)
                    " and its :derives does not declare it")
               {:target target :source source :via via})))

(defn- level-of
  "The level of the variable `source` in `state` or `input`, or nil when it has
   none. A named field the record does not list takes the level of the whole
   record, `[:input]` or `[:state]`, which only an unlistable record has."
  [source state input]
  (if (input-read? source)
    (or (get input source) (get input [:input]))
    (or (get state source) (get state [:state]))))

(defn- written-level
  "The level of the state field `target` that one update of `machine` writes,
   or nil when it has none. A field of an opaque state type (see
   `record-definitions`) has none."
  [domain machine target state input]
  (when-not (opaque? domain (:state machine))
    (level-of target state input)))

(defn- unlabelled
  "The violation of a read source or write target of `subject` whose level
   cannot be established, or nil when `level` is known."
  [subject variable level role]
  (when (nil? level)
    (violation subject :unlabelled
               (str (pr-str variable) " has no level the flow check can establish")
               (if (= :target role) {:target variable} {:source variable}))))

(defn- source-parts
  "The nested parts (see `nested-parts`) a read of `source` reaches: those of
   the field it names, or, for a whole-record read and for a key resolved
   through the whole-record level, those of every field of that record."
  [nested state input source]
  (let [input? (input-read? source)
        listed (if input? input state)]
    (if (and (contains? listed source) (not (contains? #{[:input] [:state]} source)))
      (get nested source)
      (mapcat val (filter #(= input? (input-read? (key %))) nested)))))

(defn- source-level
  "The level of a read of `source` flowing into a variable at `target-level`:
   the join of its own level with every nested part (see `source-parts`) the
   declassifications of the type carrying that part do not cover, or nil when
   `source` has no level of its own."
  [levels nested state input source target-level]
  (when-let [own (level-of source state input)]
    (join levels
          (cons own
                (keep (fn [{:keys [level definition]}]
                        (when-not (declassifies? (declassifications definition)
                                                 level target-level)
                          level))
                      (source-parts nested state input source))))))

(defn- dependency-violations
  "Every violation of one dependency `source` of the update of `target`."
  [levels subject target target-level source via edges declared state input nested]
  (let [source-level (source-level levels nested state input source target-level)
        subject (conj subject target)
        known (and (some? source-level) (some? target-level))]
    (into []
          (remove nil?
                  [(unknown-level subject levels target-level target)
                   (if (some? source-level)
                     (unknown-level subject levels source-level source)
                     (unlabelled subject source source-level :source))
                   ;; An unreadable level still owes its :derives entry.
                   (when (or known (nil? target-level))
                     (undeclared-dependency subject target source via declared))
                   (when known
                     (unlawful-flow levels subject target target-level
                                    source source-level via edges))]))))

(defn- transition-violations
  "Every flow violation of one transition of `machine`."
  [domain machine machine-id transition lowest]
  (let [levels (:flow/lattice domain)
        state (state-levels domain levels machine lowest)
        input (input-levels domain levels transition lowest)
        nested (nested-parts domain machine transition)
        implicit (reads (declared/guard transition false) state input)
        subject [machine-id :transition (:id transition) :updates]]
    (into []
          (mapcat
           (fn [[target sources]]
             (let [target-level (written-level domain machine target state input)
                   declared (get-in transition [:derives target])]
               (into (vec (remove nil? [(unlabelled (conj subject target) target
                                                    target-level :target)]))
                     (mapcat
                      (fn [source]
                        (let [via (if (contains? implicit source) :guard :update)
                              edges (declassification-edges domain machine
                                                             transition source)]
                          (dependency-violations levels [machine-id :transition
                                                        (:id transition) :updates]
                                                 target target-level source via
                                                 edges declared state input nested))))
                     (sort-by pr-str sources)))))
          (let [dependencies (dependencies transition state input)]
            (map (fn [[target _]] [target (get dependencies target)])
                 (:updates transition))))))

(defn- stray-derives
  "`:derives` entries of a transition naming a field it does not update."
  [machine-id transition]
  (let [subject [machine-id :transition (:id transition) :derives]]
    (into []
          (keep (fn [[field _]]
                  (when-not (contains? (:updates transition) field)
                    (violation subject :stray-derives
                               (str ":derives names " (pr-str field)
                                    ", which the transition does not update")
                               {:field field}))))
          (:derives transition))))

(defn- unlabelled-machine?
  "True when nothing labels `machine`: neither the machine, nor the type of its
   state or a type it references carries a flow annotation, no transition
   declares a `:derives`, and no input type of its transitions, or type it
   references, carries a level or a field label."
  [domain machine]
  (and (not (labelled-map? machine))
       (not-any? labelled-map?
                 (reachable-definitions domain (:state machine)))
       (not-any? #(contains? % :derives) (vals (:transitions machine)))
       (not-any? (fn [[_ transition]]
                   (and (map? transition)
                        (some levelled-map?
                              (reachable-definitions domain (:input transition)))))
                 (:transitions machine))))

(defn- machine-violations
  "Every flow violation of one machine: its own level, then its transitions in
   order. An unlabelled machine has none."
  [domain machine-id machine lowest]
  (if (unlabelled-machine? domain machine)
    []
    (into (vec (remove nil?
                       [(unknown-level [machine-id :flow/level]
                                       (:flow/lattice domain) (:flow/level machine)
                                       nil)]))
          (mapcat (fn [[_ transition]]
                    (cond-> (transition-violations domain machine machine-id
                                                  transition lowest)
                      (contains? transition :derives)
                      (into (stray-derives machine-id transition)))))
          (sort-by key (:transitions machine)))))

(defn flow-violations
  "Every flow violation of `domain`, in a deterministic order.

   Refused: a flow from a higher level to a lower one that no `:declassify`
   covers, whether it arrives through an update expression (explicit) or
   through the guard of the transition (implicit); a dependency no `:derives`
   declares; a level the lattice does not hold; a `:derives` naming a field
   the transition does not update; and any level at all when the domain
   declares no lattice. A domain with no flow annotation has no violations,
   so an unlabelled spec keeps compiling."
  [domain]
  (if-not (labelled? domain)
    []
    (if-let [levels (seq (:flow/lattice domain))]
      (into []
            (mapcat (fn [[machine-id machine]]
                      (machine-violations domain machine-id machine
                                          (first levels))))
            (sort-by key (:machines domain)))
      [(violation [:domain/id (:domain/id domain)] :no-lattice
                  "a flow is declared but the domain has no :flow/lattice"
                  {})])))

(m/=> flow-violations [:=> [:cat :map] [:vector Violation]])
