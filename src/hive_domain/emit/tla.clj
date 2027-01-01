(ns hive-domain.emit.tla
  "Emit a finite machine as a plain TLA+ module and TLC configuration."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.walk :as walk]
            [hive-domain.core :as domain]
            [hive-domain.fs :as fs]
            [hive-domain.lower.tla :as lower]
            [hive-domain.module :as module]
            [hive-domain.state-domain :as state-domain]
            [malli.core :as m]
            [hive-domain.adapter.malli :as adapter]
            [hive-domain.declared :as declared]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- order-key [value]
  (binding [*print-length* nil *print-level* nil *print-meta* false *print-namespace-maps* false]
    (let [by-edn #(compare (pr-str %1) (pr-str %2))]
      (pr-str (walk/postwalk
               (fn [x]
                 (cond
                   (map? x) (into (sorted-map-by by-edn) x)
                   (set? x) (into (sorted-set-by by-edn) x)
                   :else x))
               value)))))

(defn- refuse! [reason context]
  (throw (ex-info "Cannot emit TLA+" (assoc context :status :unsupported :reason reason))))

(defn- lowered! [result context]
  (if (= :unsupported (:status result))
    (refuse! (:reason result) (merge context result))
    result))

(defn- expression! [form input {:keys [fields state-sequences]} context]
  (let [result (lowered! (lower/expression form (when (map? input) input)
                                          {:state-sequences state-sequences}) context)
        known (set fields)]
    (doseq [[op target key-expression] (filter vector?
                                              (tree-seq #(and (vector? %) (not= :literal (first %)))
                                                        rest form))
            :let [field (if (and (vector? key-expression) (= :literal (first key-expression)))
                          (second key-expression) key-expression)]
            :when (and (= :get op) (= [:var :state] target) (not (contains? known field)))]
      (refuse! :unknown-state-field (assoc context :field field)))
    result))

(defn- identifier [field]
  (lower/expression [:get [:var :state] field] nil))

(defn- module-name [machine-id]
  (let [title (->> (partition-by #{\_} (identifier (name machine-id)))
                   (remove #(= \_ (first %)))
                   (map #(apply str (Character/toUpperCase ^char (first %)) (rest %)))
                   (apply str))]
    (cond
      (#{"Integers" "Naturals" "Sequences"} title) (str "Machine_" title)
      (and (seq title) (Character/isLetter ^char (first title))) title
      :else (str "Machine_" title))))

(defn- finite-set! [values context]
  (if (seq values)
    ;; The explicit options map keeps a first record value from being read as
    ;; Malli enum properties.
    (:text (lowered! (lower/value-set (into [:enum {}] (sort-by order-key values))) context))
    "{}"))

(defn- record-expr [fields]
  (str "[" (str/join ", " (map #(str % " |-> " %) (map identifier fields))) "]"))

(defn- conjunction [op lines]
  (str op " ==\n" (str/join "\n" (map #(str "  /\\ " %) lines))))

(defn- update-line [{:keys [transition input context] :as ctx} field]
  (str (identifier field) "' = ("
       (expression! ((:updates transition) field) input ctx
                    (assoc context :part :update :field field)) ")"))

(defn- changed-fields [{:keys [fields transition]}]
  (let [updates (:updates transition)]
    (filter #(and (contains? updates %)
                  (not= (updates %) [:get [:var :state] %])) fields)))

(defn- action
  "One TLA+ action. :enabled-text is its precondition without the successor's domain."
  [{:keys [fields id transition input index domain-name] :as ctx}]
  (let [ctx (assoc ctx :context {:transition id :input input})
        changed (changed-fields ctx)
        kept (remove (set changed) fields)
        action-name (str "Action_" (identifier id) "_" index)
        guard (expression! (declared/guard transition false) input ctx
                           (assoc (:context ctx) :part :guard))]
    {:name action-name
     :enabled-text (str "(" domain-name " /\\ (" guard "))")
     :text (conjunction
            action-name
            (concat [domain-name (str "(" guard ")")]
                    (map (partial update-line ctx) changed)
                    (when (seq kept)
                      [(str "UNCHANGED <<" (str/join ", " (map identifier kept)) ">>")])
                    [(str domain-name "'")]))}))

(defn- check-transition! [fields schema-states id {:keys [state-domain updates] :as transition}]
  (when-not (every? schema-states state-domain)
    (refuse! :invalid-transition-state-domain {:part :state-domain :transition id}))
  (when-let [unknown (seq (remove (set fields) (sort-by str (keys updates))))]
    (refuse! :unknown-update-fields {:transition id :fields (vec unknown)}))
  (when (and (contains? transition :fairness)
             (not (#{:weak :strong} (:fairness transition))))
    (refuse! :unknown-fairness {:transition id :fairness (:fairness transition)})))

(defn- transition-plan [{:keys [fields states state-sequences]} id {:keys [state-domain input-domain] :as transition}]
  (check-transition! fields states id transition)
  (let [same-domain? (= states (set state-domain))
        domain-name (if same-domain? "TypeOK" (str "Domain_" (identifier id)))
        ctx {:fields fields :state-sequences state-sequences :id id :transition transition :domain-name domain-name}]
    (cond-> {:fairness (:fairness transition)
             :actions (mapv #(action (assoc ctx :index %1 :input %2))
                            (iterate inc 1) (sort-by order-key input-domain))}
      (not same-domain?)
      (assoc :domain-name domain-name
             :domain (str domain-name " == " (record-expr fields) " \\in "
                          (finite-set! state-domain {:part :state-domain :transition id}))))))

(defn- fairness-clauses [steps]
  (if-not (some :fairness steps)
    ["WF_vars(Next)"]
    (for [{:keys [fairness actions]} steps
          :when fairness
          action actions]
      (str (case fairness :weak "WF" :strong "SF") "_vars(" (:name action) ")"))))

(defn- law-plan [expected ids laws state]
  (mapv (fn [id]
          (let [{:keys [kind expression antecedent]} (get laws id)
                context {:part :law :law id}
                operand #(str "(" (expression! % nil state context) ")")]
            (when-not (if (= expected :invariant)
                        (= :invariant kind)
                        (#{:liveness :leads-to :always-eventually} kind))
              (refuse! :law-kind-mismatch (assoc context :expected expected :actual kind)))
            (let [[prefix body] (case kind
                                  :invariant ["Invariant_" (operand expression)]
                                  :liveness ["Eventually_" (str "<>" (operand expression))]
                                  :leads-to ["LeadsTo_" (str (operand antecedent) " ~> " (operand expression))]
                                  :always-eventually ["AlwaysEventually_" (str "[]<>" (operand expression))])
                  operator (str prefix (identifier id))]
              {:name operator :text (str operator " ==\n  " body)})))
        (sort-by str (distinct ids))))

(defn- collisions [names]
  (->> (frequencies names)
       (keep (fn [[name count]] (when (> count 1) name)))
       sort vec))

(def ^:private reserved-fields
  ;; Built-ins, reserved tokens, and operators imported by EXTENDS Integers.
  #{"ACTION" "ASSUME" "ASSUMPTION" "AXIOM" "BOOLEAN" "BY" "CASE" "CHOOSE"
    "CONSTANT" "CONSTANTS" "COROLLARY" "DEF" "DEFINE" "DOMAIN" "ELSE" "ENABLED"
    "EXCEPT" "EXTENDS" "FALSE" "HAVE" "HIDE" "IF" "IN" "INSTANCE" "LAMBDA"
    "LEMMA" "LET" "LOCAL" "MODULE" "NEW" "OBVIOUS" "OMITTED" "ONLY" "OTHER"
    "PICK" "PROOF" "PROPOSITION" "PROVE" "QED" "RECURSIVE" "SF_" "STATE"
    "STRING" "SUBSET" "SUFFICES" "TAKE" "TEMPORAL" "THEN" "THEOREM" "TRUE"
    "UNCHANGED" "UNION" "USE" "VARIABLE" "VARIABLES" "WF_" "WITH" "WITNESS"
    "Nat" "Int" "Infinity"})

(def ^:private sequences-fields
  "Named operators imported by EXTENDS Sequences."
  #{"Seq" "Len" "Append" "Head" "Tail" "SubSeq" "SelectSeq"})

(defn- extends-sequences? [{:keys [actions safety properties]}]
  (boolean (some #(str/includes? (:text %) "Len(") (concat actions safety properties))))

(m/=> extends-sequences? [:=> [:cat :map] :boolean])

(defn- state-plan [initial state-schema]
  (let [context {:part :state-type}
        states (lowered! (lower/values state-schema) context)
        fields (when (map? initial) (vec (sort-by str (keys initial))))
        field-set (set fields)
        names (mapv identifier fields)
        bad-names (remove #(and (some (fn [c] (Character/isLetter ^char c)) %)
                                (not (reserved-fields %))) names)]
    (when-not (seq fields)
      (refuse! :state-must-be-a-nonempty-record {:part :init}))
    (when-not (every? #(and (map? %) (= field-set (set (keys %)))) states)
      (refuse! :non-fixed-state-fields context))
    (when-not (some #(= initial %) states)
      (refuse! :initial-outside-state-type {:part :init}))
    (when (seq bad-names)
      (refuse! :invalid-field-identifiers {:part :state-type :names (vec bad-names)}))
    {:fields fields :states (set states) :text (finite-set! states context)}))

(defn- declared-sequences
  "The fields a `:map` state schema declares `:vector`, whatever properties
   the map or its entries carry. Any other state schema declares none."
  [schema]
  (when (and (vector? schema) (= :map (first schema)))
    (into #{}
          (comp (filter vector?)
                (keep (fn [entry]
                        (when (= :list (:kind (adapter/raise (peek entry))))
                          (first entry)))))
          (rest schema))))

(defn- module-plan
  "Collect every lowered part of a machine into one plan map; throws a refusal."
  [{:keys [id initial commands transitions invariants liveness]} laws state-schema]
  (when (and (seq commands) (empty? transitions))
    (refuse! :missing-declarative-transitions {:machine id}))
  (let [{:keys [fields text] :as state} (assoc (state-plan initial state-schema)
                                             :state-sequences (declared-sequences state-schema))
        steps (mapv (fn [[tid spec]] (transition-plan state tid spec))
                    (sort-by (comp str key) transitions))]
    {:id id :name (module-name id) :initial initial :fields fields :states-text text
     :steps steps :actions (vec (mapcat :actions steps))
     :safety (law-plan :invariant invariants laws state)
     :properties (law-plan :liveness liveness laws state)}))

(defn- check-sequences-fields! [{:keys [fields] :as plan}]
  (when (extends-sequences? plan)
    (let [names (filterv sequences-fields (map identifier fields))]
      (when (seq names)
        (refuse! :invalid-field-identifiers {:part :state-type :names names})))))

(m/=> check-sequences-fields! [:=> [:cat :map] :nil])

(defn- check-collisions! [{:keys [id fields steps actions safety properties]}]
  (let [names (map identifier fields)
        generated (filter #(re-matches #"expr_q[0-9]+" %) names)]
    (when-let [duplicate (seq (collisions
                                (concat names generated (keep :domain-name steps)
                                        (map :name (concat actions safety properties))
                                        ["vars" "TypeOK" "Init" "Next" "Spec" "StaysInDomain"])))]
      (refuse! :identifier-collision {:machine id :names (vec duplicate)}))))

(defn- variables [{:keys [fields]}]
  (str/join ", " (map identifier fields)))

(defn- header-section [{:keys [name] :as plan}]
  [(str "---- MODULE " name " ----\nEXTENDS Integers"
        (when (extends-sequences? plan) ", Sequences"))])

(defn- variables-section [plan]
  [(str "VARIABLES " (variables plan))
   (str "vars == <<" (variables plan) ">>")])

(defn- type-ok-section [{:keys [fields states-text]}]
  [(str "TypeOK ==\n  " (record-expr fields) " \\in " states-text)])

(defn- init-section [{:keys [fields initial] :as plan}]
  [(conjunction "Init"
                (map #(str (identifier %) " = "
                           (expression! [:literal (get initial %)] nil plan
                                        {:part :init :field %}))
                     fields))])

(defn- actions-section [{:keys [steps actions]}]
  (concat (keep :domain steps) (map :text actions)))

(defn- next-section [{:keys [actions]}]
  [(if (seq actions)
     (str "Next ==\n" (str/join "\n" (map #(str "  \\/ " (:name %)) actions)))
     "Next == FALSE")])

(defn- spec-section [{:keys [steps]}]
  [(str "Spec == Init /\\ [][Next]_vars /\\ "
        (str/join " /\\ " (fairness-clauses steps)))])

(defn- stays-in-domain-section
  "StaysInDomain: every action whose domain and guard hold is ENABLED, so a
   step whose successor leaves its domain is a violation, not a silent drop."
  [{:keys [actions]}]
  [(conjunction "StaysInDomain"
                (if (seq actions)
                  (map #(str (:enabled-text %) " => ENABLED " (:name %)) actions)
                  ["TRUE"]))])

(defn- laws-section [{:keys [safety properties]}]
  (concat (map :text safety) (map :text properties)))

(def ^:private module-sections
  [header-section variables-section type-ok-section init-section
   actions-section next-section spec-section stays-in-domain-section laws-section
   (constantly ["====\n"])])

(defn- module-text [plan]
  (str/join "\n\n" (mapcat #(% plan) module-sections)))

(defn- indented [names]
  (map #(str "  " %) names))

(defn- cfg-text [{:keys [safety properties]}]
  (str/join "\n"
            (concat ["SPECIFICATION Spec"
                     "CHECK_DEADLOCK TRUE"
                     "INVARIANTS" "  TypeOK" "  StaysInDomain"]
                    (indented (map :name safety))
                    (when (seq properties)
                      (cons "PROPERTIES" (indented (map :name properties))))
                    [""])))

(defn- refusal-or-throw [e]
  (let [refusal (ex-data e)]
    (if (= :unsupported (:status refusal)) refusal (throw e))))

(defn render
  "Render a compiled machine and laws as {:status :rendered :name :tla :cfg}.

   Two arguments select a machine ID from a compiled DomainSpec; the named
   domain types its state schema references are resolved first, as the
   derived state domain resolves them. Three take a
   compiled machine with :initial, :invariants and :liveness attached, a map
   of compiled laws keyed by ID, and the Malli state schema. A refusal has
   :status :unsupported and :reason, without output text. With explicit
   :fairness, each input action of an annotated transition has its own WF/SF
   clause and other actions are unconstrained; otherwise the legacy
   WF_vars(Next) applies."
  ([{:keys [domain machines laws]} id]
   (if-let [machine (get machines id)]
     (let [definition (get-in domain [:machines id])
           state-schema (state-domain/resolve-state-schema domain (:state machine))]
       (render (merge definition machine) laws state-schema))
     {:status :unsupported :reason :unknown-machine :machine id}))
  ([machine laws state-schema]
   (try
     (let [plan (module-plan machine laws state-schema)]
       (check-sequences-fields! plan)
       (check-collisions! plan)
       {:status :rendered :name (:name plan) :tla (module-text plan) :cfg (cfg-text plan)})
     (catch clojure.lang.ExceptionInfo e
       (refusal-or-throw e)))))

(defn refusals
  "Check whether an artifact's machines can be emitted, without writing or
   claiming any TLC verdict. Each refused machine reports the site at which
   its lowering stopped."
  [artifact]
  (into []
        (keep (fn [id]
                (let [{:keys [status part] :as result} (render artifact id)]
                  (when (= :unsupported status)
                    (assoc (select-keys result [:reason :law :transition :input :field])
                           :machine id :status :unproven :site (or part :machine))))))
        (sort (keys (:machines artifact)))))

(defn emit!
  "Write a .tla/.cfg pair per machine under the module's output directory.

   Returns a vector of emission summaries, or just the refusals if any machine
   cannot be rendered. A lowering refusal writes no files for the module."
  [module]
  (let [artifact (domain/compile-domain (module/read-spec module) {:facets []})
        results (mapv (fn [id]
                        (assoc (render artifact id)
                               :module (:name module) :machine id))
                      (sort (keys (:machines artifact))))
        refusals (filterv #(= :unsupported (:status %)) results)
        duplicates (collisions (keep :name results))]
    (cond
      (seq refusals) refusals
      (seq duplicates) [{:status :unsupported :reason :module-name-collision
                         :module (:name module) :names duplicates}]
      :else (mapv (fn [{:keys [name tla cfg] :as result}]
                    (let [dir (module/output-dir module)]
                      (-> result
                          (dissoc :tla :cfg)
                          (assoc :status :emitted
                                 :output-file (fs/write-text! (io/file dir (str name ".tla")) tla)
                                 :config-file (fs/write-text! (io/file dir (str name ".cfg")) cfg)))))
                  results))))

(def ^:private RenderResult
  [:or [:map [:status [:= :rendered]] [:name :string] [:tla :string] [:cfg :string]]
   [:map [:status [:= :unsupported]] [:reason :keyword]]])

(m/=> render
  [:function
   [:=> [:cat :map :qualified-keyword] RenderResult]
   [:=> [:cat [:map [:id :qualified-keyword] [:initial :any]] :map :any] RenderResult]])
(m/=> emit! [:=> [:cat :map] [:vector :map]])
