(ns hive-domain.check-machine
  "Check each machine of a normalized DomainSpec against its declared types.

   Static part: every field a guard, update, invariant or law reads exists in
   its type, comparison operands agree, a guard is boolean, an update writes a
   declared field with a value that can fit it. Bounded part, over the
   machine's finite state domain and each transition's input domain: domain
   elements and the initial state lie in their types, the initial state keeps
   every invariant, a transition is not dead, no enabled step from a
   reachable state leaves the finite state domain, and a law checked on a
   transition (`:checked-on`) has a premise that covers the guard.

   Every refusal is a `Violation` value; `check` also reports, as data, the
   pairs a type silently disables and the premises no state satisfies."
  (:require [hive-domain.deadlock :as deadlock]
            [hive-domain.expr :as expr]
            [hive-domain.state-domain :as state-domain]
            [hive-domain.transition :as transition]
            [malli.core :as m]
            [malli.error :as me]
            [hive-domain.adapter.malli :as adapter]
            [hive-domain.core.schema-type :as neutral-schema-type]
            [hive-domain.declared :as declared]
            [hive-domain.expr.collection :as collection]
            [hive-domain.premise :as premise]
            [hive-domain.law-parameter :as law-parameter]
            [hive-domain.step-law :as step-law]
            [hive-domain.check-machine.declared-value :as declared-value]
            [hive-domain.check-machine.reached-law :as reached-law]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def reasons
  "The closed set of reasons a machine declaration is refused for."
  #{:unknown-field :type-mismatch :guard-not-boolean :update-unknown-field
    :update-outside-type :initial-outside-type :initial-violates-invariant
    :initial-not-in-domain :input-domain-outside-type :state-domain-outside-type
    :liveness-names-invariant :law-premise-narrower-than-guard :law-not-evaluable
    :transition-dead :unknown-type :unknown-input :unknown-variable
    :terminal-not-boolean :enabled-transition-leaves-finite-state-domain
    :terminal-covers-every-state :check-raised-error :next-state-outside-type
    :law-parameter-ambiguous :law-param-type-differs :law-parameter-shared
    :transition-state-differs :law-kind-mismatch :list-not-vector :float-not-double
    :reachable-violates-invariant :step-violates-law :law-not-decided})

(def listed-kinds
  "The kinds of law a machine may list, by the list. A `:relation` law speaks of
   one call or one step, not of the states of a machine, and is in neither."
  {:invariants #{:invariant}
   :liveness #{:liveness :leads-to :always-eventually}})

(def Violation
  "One refusal: `:subject` is the vector `[machine-id kind id ...]`, `:reason`
   one of `reasons`; the other keys are its witness."
  [:map
   [:subject [:and vector?
              [:cat :qualified-keyword
               [:enum :transition :law :initial :state-domain :invariants :liveness :terminal]
               [:* [:or :keyword :string :int]]]]]
   [:reason (into [:enum] (sort reasons))]])

(defn- violation
  [subject reason witness]
  (merge witness {:subject subject :reason reason}))

;; --- schemas as expression types ---------------------------------------------

(defn- resolved
  "`form` with named type references followed; nil on a reference cycle."
  [types form]
  (loop [form form seen #{}]
    (cond
      (contains? seen form) nil
      (and (keyword? form) (contains? types form))
      (recur (get-in types [form :schema]) (conj seen form))
      :else form)))

(defn- children
  [form]
  (if (map? (second form)) (drop 2 form) (rest form)))

(defn- map-entries
  "`{field schema}` of a `:map` form; a bare keyword child `field` is
   `{field :any}`."
  [form]
  (into {}
        (map (fn [entry]
               (if (keyword? entry) [entry :any] [(first entry) (peek entry)])))
        (children form)))

(def ^:private integer-forms
  #{:int 'int? int? :nat-int 'nat-int? nat-int? :pos-int 'pos-int? pos-int?})

(defn- enum-type
  "An enum of keywords is an enum; one of integers or booleans is that kind."
  [members]
  (cond
    (every? keyword? members) {:kind :enum :members (set members)}
    (every? integer? members) {:kind :int}
    (every? boolean? members) {:kind :boolean}
    :else {:kind :any}))

(defn- schema-type
  "Keep a vector's declared length bound and element sort for collection
   operations. Other schemas use the neutral expression type as before. A
   reference is followed in the forms (`resolved`), so only the type asked for
   is raised, never every type of the domain."
  [types form]
  (let [raised #(some-> (resolved types %) adapter/raise)
        kind #(if % (neutral-schema-type/expression-type {} #{} adapter/lower %) {:kind :any})
        found (raised form)
        element (:element found)]
    (if (= :list (:kind found))
      {:kind :vector :max (:max found)
       :element (kind (if (= :ref (:kind element)) (raised (:id element)) element))}
      (kind found))))

(defn- value-type
  "The expression type of a literal value."
  [value]
  (cond
    (boolean? value) {:kind :boolean}
    (integer? value) {:kind :int}
    (keyword? value) {:kind :enum :members #{value} :literal? true}
    :else {:kind :any}))

(defn- compatible?
  "True when a value of type `a` can equal a value of type `b`. Two keyword
   literals always compare: their comparison is a constant, not a mistake."
  [a b]
  (let [kinds (hash-set (:kind a) (:kind b))]
    (cond
      (contains? kinds :any) true
      (and (:literal? a) (:literal? b)) true
      (= #{:enum} kinds) (boolean (some (:members a) (:members b)))
      :else (= 1 (count kinds)))))

;; --- typing an expression ------------------------------------------------------

(declare infer)

(def ^:private int-type {:kind :int})
(def ^:private boolean-type {:kind :boolean})
(def ^:private any-type {:kind :any})

(defn- typed
  "`[type errors]` of `args`, each inferred under `ctx`."
  [ctx args]
  (let [results (map #(infer ctx %) args)]
    [(mapv first results) (vec (mapcat second results))]))

(defn- mismatches
  "A :type-mismatch for each of `arg-types` not compatible with `wanted`."
  [expression wanted arg-types]
  (into [] (keep (fn [found]
                   (when-not (compatible? wanted found)
                     {:reason :type-mismatch :expression expression
                      :expected (:kind wanted) :found (:kind found)})))
        arg-types))

(defn- operands-of
  "Typing rule: every argument of `expression` is `wanted`; the result is
   `result`."
  [wanted result]
  (fn typing [ctx [_ & args :as expression]]
    (let [[found errors] (typed ctx args)]
      [result (into errors (mismatches expression wanted found))])))

(defn- equality
  "Typing rule of `:=` and `:not=`: the operands agree in type."
  [ctx [_ & args :as expression]]
  (let [[found errors] (typed ctx args)]
    [boolean-type (into errors (mismatches expression (first found) (rest found)))]))

(defn- static-field
  "The field keyword `key-expression` names statically, or nil."
  [key-expression]
  (if (vector? key-expression)
    (when (= :literal (first key-expression)) (second key-expression))
    key-expression))

(defn- field-access
  "Typing rule of `:get`: a statically named field must exist in a record."
  [ctx [_ target key-expression :as expression]]
  (let [[[target-type] errors] (typed ctx [target key-expression])
        field (static-field key-expression)
        fields (:fields target-type)]
    (cond
      (not= :record (:kind target-type)) [any-type errors]
      (contains? fields field) [(schema-type (:types ctx) (get fields field)) errors]
      :else [any-type (conj errors {:reason :unknown-field :expression expression
                                    :field field
                                    :known (vec (sort (keys fields)))})])))

(defn- variable
  "Typing rule of `:var`: the type the context binds. In a closed context
   (a transition or a machine's law, `law-env`) any other name is refused."
  [{:keys [env closed?]} [_ name :as expression]]
  (if (or (contains? env name) (not closed?))
    [(get env name any-type) []]
    [any-type [{:reason :unknown-variable :expression expression
                :known (vec (sort (keys env)))}]]))

(defn- literal
  [_ctx [_ value]]
  [(value-type value) []])

(defn- membership
  "Typing rule of `:in`: a literal member set must hold values of the type."
  [ctx [_ value members :as expression]]
  (let [[[value-t] errors] (typed ctx [value members])
        literal-set (static-field members)]
    [boolean-type
     (into errors (when (set? literal-set)
                    (mismatches expression value-t (map value-type literal-set))))]))

(defn- conditional
  [ctx [_ condition then else :as expression]]
  (let [[[condition-t then-t else-t] errors] (typed ctx [condition then else])]
    [(if (= then-t else-t) then-t any-type)
     (into errors (mismatches expression boolean-type [condition-t]))]))

(defn- collection-errors [expression t]
  (case (:kind t)
    :any []
    :vector (when-not (nat-int? (:max t))
              [{:reason :type-mismatch :expression expression
                :expected :bounded-vector :found :unbounded-vector}])
    [{:reason :type-mismatch :expression expression
      :expected :bounded-vector :found (:kind t)}]))

(defn- bounded-quantifier
  "Read sources outside binder scope; the body must be a proposition."
  [ctx [_ binding body :as expression]]
  (let [{:keys [name refusal kind]} (collection/binder binding)]
    (if refusal
      [boolean-type [{:reason :type-mismatch :expression expression
                      :expected :binder :found refusal}]]
      (let [[sources errors] (typed ctx (rest binding))
            range? (= :range kind)
            element (if range? int-type (:element (first sources) any-type))
            problems (if range? (mismatches expression int-type sources)
                         (collection-errors expression (first sources)))
            [result body-errors] (infer (assoc-in ctx [:env name] element) body)]
        [boolean-type (vec (concat errors problems body-errors
                                   (mismatches expression boolean-type [result])))]))))

(defn- count-rule [ctx [_ target :as expression]]
  (let [[t errors] (infer ctx target)]
    [int-type (into errors (collection-errors expression t))]))

(defn- nth-rule [ctx [_ source index :as expression]]
  (let [[[t i] errors] (typed ctx [source index])]
    [(:element t any-type) (vec (concat errors (collection-errors expression t)
                                        (mismatches expression int-type [i])))]))

(def ^:private typing-rules
  "Operator -> typing rule `(fn [ctx expression] [type errors])`."
  (merge (zipmap [:+ :- :* :min :max] (repeat (operands-of int-type int-type)))
         (zipmap [:< :<= :> :>=] (repeat (operands-of int-type boolean-type)))
         (zipmap [:and :or :not :implies] (repeat (operands-of boolean-type boolean-type)))
         {:= equality :not= equality :get field-access :var variable
          :literal literal :in membership :if conditional
          :count count-rule :nth nth-rule
          :every bounded-quantifier :some bounded-quantifier}))

(defn infer
  "`[type errors]` of `expression` under `ctx` (`{:types :env}`, `:env` mapping
   a variable to its expression type). Errors are partial violations with
   `:reason` `:unknown-field` or `:type-mismatch`."
  [ctx expression]
  (if (vector? expression)
    ((get typing-rules (first expression) (constantly [any-type []])) ctx expression)
    [(value-type expression) []]))

(defn environment
  "`{:types :env}` binding each `{variable type-id}` of `bindings`."
  [types bindings]
  {:types types
   :env (update-vals bindings #(schema-type types %))})

;; --- the machine context ---------------------------------------------------------

(defn- registry-of
  [types]
  {:registry (merge (m/default-schemas) (update-vals types :schema))})

(defn- state-derivation
  "`{:values states}` of the machine's finite state domain, declared or
   derived, else the refusal of the derivation without its schema."
  [domain {:keys [state] :as machine}]
  (if (contains? machine :state-domain)
    {:values (:state-domain machine)}
    (let [{:keys [status] :as derived} (state-domain/finite-domain domain state)]
      (if (= :derived status)
        (select-keys derived [:values])
        {:refusal (dissoc derived :schema :status)}))))

(defn- machine-laws
  "`[law-id law]` of every law checked on one of `transitions`."
  [laws transitions]
  (filter (fn [[_ law]] (contains? transitions (get-in law [:checked-on :transition])))
          (sort-by key laws)))

(defn- invariant-asserts
  "What each machine invariant claims (`hive-domain.declared/claim`)."
  [{:keys [domain machine]}]
  (into []
        (comp (keep #(declared/claim (get-in domain [:laws %]))) (map :expression))
        (:invariants machine)))

(defn- predicate
  "`hive-domain.expr/compile-predicate` of `expression`, made at the first
   question. A malformed expression that nothing asks does not throw."
  [expression]
  (let [compiled (delay (expr/compile-predicate expression))]
    (fn [environment] (@compiled environment))))

(defn- kept-states
  "The elements of `states` at which every machine invariant holds, each
   invariant validated once, when a state first asks it."
  [ctx states]
  (let [keeps (mapv predicate (invariant-asserts ctx))]
    (filterv (fn [state] (every? #(% {:state state}) keeps)) states)))

(defn- remembering
  "`f` of one collection, evaluated once per collection OBJECT. Equality is too
   coarse a key: a list equals a vector with the same elements, yet an
   expression can read them differently."
  [f]
  (let [seen (atom [])]
    (fn [asked]
      (if-let [[_ found] (first (filter #(identical? asked (first %)) @seen))]
        found
        (let [found (f asked)]
          (swap! seen conj [asked found])
          found)))))

(defn context
  "What every check of machine `machine-id` of the normalized `domain` reads.
   `:kept` answers the elements of a vector of states at which every machine
   invariant holds, evaluating each vector object once. It holds the
   invariants the context was built with: build a new context for other ones.
   A context without `:kept` evaluates them at every question."
  [domain machine-id machine]
  (let [types (:types domain)
        {:keys [values refusal]} (state-derivation domain machine)
        ctx {:domain domain
             :types types
             :machine-id machine-id
             :machine machine
             :options (registry-of types)
             :transitions (sort-by key (:transitions machine))
             :checked-laws (machine-laws (:laws domain) (:transitions machine))
             :states values
             :domain-refusal refusal}]
    (assoc ctx :kept (remembering (partial kept-states ctx)))))

(defn- valid?
  "True when `value` conforms to type `type-id`; an unresolvable type is false."
  [{:keys [options]} type-id value]
  (try (m/validate type-id value options)
       (catch #?(:clj Exception :cljs :default) _ false)))

(defn- explained
  [{:keys [options]} type-id value]
  (try (me/humanize (m/explain type-id value options))
       (catch #?(:clj Exception :cljs :default) _ :unresolvable-type)))

(declare holds?)

(defn- invariant-states
  "The elements of `states` at which every machine invariant holds. A fault
   (an invariant reading an unbound path) is false, so a state keeps nothing
   it cannot decide. The context remembers them (`:kept`); one without
   `:kept` has them evaluated here."
  [{:keys [kept] :as ctx} states]
  (if kept (kept states) (kept-states ctx states)))

;; --- static checks -----------------------------------------------------------------

(defn- located
  "The typing `errors` of one part as violations under `subject`."
  [subject errors]
  (mapv #(violation subject (:reason %) (dissoc % :reason)) errors))

(defn- transition-env
  [{:keys [types machine]} transition]
  (assoc (environment types {:state (:state machine) :input (:input transition)})
         :closed? true))

(defn- role-type-violations
  "A transition whose `:state` or `:input` names no declared type (typed as
   anything, it would let every field pass), or whose `:state` is not the
   machine's type id, whether a law is checked on it or not: an invariant is
   proven over the machine's type, and a wider transition leaves it."
  [{:keys [machine-id machine types transitions]}]
  (for [[id transition] transitions
        role [:state :input]
        :let [type-id (get transition role)
              subject [machine-id :transition id role]]
        found (if (contains? types type-id)
                (when (= :state role)
                  (for [problem (law-parameter/step-differs machine transition)]
                    (violation subject (:reason problem)
                               (select-keys problem [:transition :expected :declared]))))
                [(violation subject :unknown-type {:type type-id})])]
    found))

(defn- guard-violations
  [{:keys [machine-id transitions] :as ctx}]
  (for [[id transition] transitions
        :let [guard (declared/guard transition nil)
              [found errors] (infer (transition-env ctx transition) guard)
              subject [machine-id :transition id :guard]]
        v (cond-> (located subject errors)
            (not (compatible? boolean-type found))
            (conj (violation subject :guard-not-boolean
                             {:guard guard :found (:kind found)})))]
    v))

(defn- terminal-violations
  "A declared `:terminal` is a predicate over the state alone: typed like a
   guard in a context that binds only `:state`, and its type must be
   `:boolean` exactly. A literal or field of unknown type is not a predicate.
   Nothing is evaluated, so the check holds on an unbounded state type and
   on a machine without transitions."
  [{:keys [machine-id machine types]}]
  (when (contains? machine :terminal)
    (let [terminal (:terminal machine)
          subject [machine-id :terminal]
          [found errors] (infer (assoc (environment types {:state (:state machine)})
                                       :closed? true)
                                terminal)]
      (cond
        (seq errors) (located subject errors)
        (not= :boolean (:kind found))
        [(violation subject :terminal-not-boolean
                    {:terminal terminal :found (:kind found)})]))))

(defn- state-fields
  [{:keys [types machine]}]
  (:fields (schema-type types (:state machine))))

(defn- literal-value
  "`[value]` when `expression` is a value known statically, else nil."
  [expression]
  (cond
    (not (vector? expression)) [expression]
    (= :literal (first expression)) [(second expression)]
    :else nil))

(defn- update-violation
  "The violation of one update `[field expression]`, or nil."
  [ctx subject fields [field expression]]
  (let [schema (get fields field)
        [value :as known] (literal-value expression)]
    (cond
      (not (contains? fields field))
      (violation (conj subject field) :update-unknown-field
                 {:field field :known (vec (sort (keys fields)))})
      (and known (not (valid? ctx schema value)))
      (violation (conj subject field) :update-outside-type
                 {:field field :value value :type schema}))))

(defn- update-violations
  [{:keys [machine-id transitions] :as ctx}]
  (let [fields (state-fields ctx)]
    (for [[id transition] transitions
          :let [subject [machine-id :transition id :updates]
                env (transition-env ctx transition)]
          [field expression] (sort-by key (:updates transition))
          v (if-let [found (update-violation ctx subject fields [field expression])]
              [found]
              (let [[found errors] (infer env expression)]
                (cond-> (located (conj subject field) errors)
                  (not (compatible? (schema-type (:types ctx) (get fields field)) found))
                  (conj (violation (conj subject field) :type-mismatch
                                   {:field field :found (:kind found)})))))]
      v)))

(defn- law-env
  "The typing context of a law bound at its use on the machine, closed over
   what its evaluators bind: `:state`, and for a law checked on a transition
   also `:input`, each of the type it has there. Any other variable is refused
   as `:unknown-variable`, never left for an evaluator or a lowering to read
   as something else."
  [{:keys [types machine]} {:keys [checked-on]}]
  (let [transition (get-in machine [:transitions (:transition checked-on)])]
    (assoc (environment types (if transition
                                (law-parameter/step-types machine transition)
                                {:state (:state machine)}))
           :closed? true)))

(defn- law-at
  "Law `id` bound at its use on the machine, `{:law ..}`, or the `:problems`
   that keep it from being bound there (`hive-domain.law-parameter`)."
  [{:keys [machine domain]} id {:keys [checked-on] :as law}]
  (let [transition (get-in machine [:transitions (:transition checked-on)])
        answered (if transition
                   (law-parameter/at-step law machine transition)
                   (law-parameter/on-machine law (:state machine)))]
    (cond->> answered
      (contains? (law-parameter/operation-laws (:operations domain)) id)
      (law-parameter/unshared law))))

(defn- law-violations
  "Static typing of every invariant, liveness and checked law of the machine,
   once each of its parameters has one role there (`law-at`). A problem of the
   binding is reported at the `:part` of the law it names, else at `:params`."
  [{:keys [machine-id machine domain checked-laws] :as ctx}]
  (let [ids (distinct (concat (:invariants machine) (:liveness machine)
                              (map key checked-laws)))]
    (for [id ids
          :let [law (get-in domain [:laws id])]
          :when law
          :let [{bound :law problems :problems} (law-at ctx id law)]
          v (if problems
              (mapcat (fn [{:keys [part] :or {part :params} :as problem}]
                        (located [machine-id :law id part]
                                 [(assoc (dissoc problem :part) :law id)]))
                      problems)
              (for [[k expression] (keep #(% bound) [declared/premise declared/assertion])
                    v (located [machine-id :law id k]
                               (second (infer (law-env ctx bound) expression)))]
                v))]
      v)))

(defn- reference-violations
  "Every law the machine lists where its kind does not belong (`listed-kinds`).
   An undeclared law id is a reference error, reported before this runs."
  [{:keys [machine-id machine domain]}]
  (for [bucket [:invariants :liveness]
        id (get machine bucket)
        :let [kind (get-in domain [:laws id :kind])
              subject [machine-id bucket id]]
        :when (and kind (not (contains? (listed-kinds bucket) kind)))]
    (if (= [:liveness :invariant] [bucket kind])
      (violation subject :liveness-names-invariant {:law id})
      (violation subject :law-kind-mismatch
                 {:law id :actual kind :expected (vec (sort (listed-kinds bucket)))}))))

;; --- bounded checks ----------------------------------------------------------------

(defn- initial-violations
  "The initial state lies in its type and keeps every invariant. An invariant
   with a `:when` is read as `[:implies when assert]`
   (`hive-domain.declared/claim`), so it is refused at `:initial` only where
   its `:when` holds, and the refusal names the `:when` it read."
  [{:keys [machine-id machine domain] :as ctx}]
  (let [{:keys [initial state]} machine
        subject [machine-id :initial]]
    (if-not (valid? ctx state initial)
      [(violation subject :initial-outside-type
                  {:initial initial :errors (explained ctx state initial)})]
      (for [id (:invariants machine)
            :let [law (get-in domain [:laws id])
                  premise (declared/premise law)
                  claim (declared/claim law)]
            :when (and claim (not (holds? (:expression claim) {:state initial})))]
        (violation (conj subject id) :initial-violates-invariant
                   (cond-> {:initial initial :law id}
                     premise (conj premise)))))))

(defn- outside
  "The first element of `values` outside type `type-id`, as `[value errors]`."
  [ctx type-id values]
  (some #(when-not (valid? ctx type-id %) [% (explained ctx type-id %)]) values))

(defn- domain-violations
  [{:keys [machine-id machine transitions] :as ctx}]
  (concat
   (when-let [[value errors] (outside ctx (:state machine) (:state-domain machine))]
     [(violation [machine-id :state-domain] :state-domain-outside-type
                 {:value value :errors errors})])
   (for [[id transition] transitions
         :let [[value errors] (outside ctx (:state transition (:state machine))
                                       (:state-domain transition))]
         :when (some? errors)]
     (violation [machine-id :transition id :state-domain] :state-domain-outside-type
                {:value value :errors errors}))
   (for [[id transition] transitions
         :let [[value errors] (outside ctx (:input transition) (:input-domain transition))]
         :when (some? errors)]
     (violation [machine-id :transition id :input-domain] :input-domain-outside-type
                {:value value :errors errors}))))

(defn- transition-states
  [{:keys [states]} transition]
  (or (:state-domain transition) states))

(defn- holds?
  "Whether `expression` holds in `environment` (`hive-domain.expr/holds?`): a
   fault, a nil and a false do not, so an unbound path never reads as a
   satisfied guard or a kept invariant. What a MISSING expression reads as is
   the caller's to say, through `hive-domain.declared`."
  [expression environment]
  (expr/holds? expression environment))

(defn- next-state
  "The state `transition` moves to. A fault stands in the value position as
   its map (`hive-domain.transition/step`), never as a nil."
  [{:keys [updates]} state input]
  (merge state (update-vals updates #(expr/evaluate % {:state state :input input}))))

(defn- enabled-steps
  "`{:state :input :next}` of every pair of `states` x the input domain at
   which `transition`'s guard holds."
  [transition states]
  (let [enabled? (predicate (declared/guard transition false))]
    (for [state states
          input (:input-domain transition)
          :when (enabled? {:state state :input input})]
      {:state state :input input :next (next-state transition state input)})))

(defn- in-type?
  [{:keys [machine] :as ctx} step]
  (valid? ctx (:state machine) (:next step)))

(defn- transition-units
  "One unit per transition, over the states it is checked at."
  [{:keys [machine-id transitions] :as ctx}]
  (for [[id transition] transitions]
    {:subject [machine-id :transition id]
     :states (transition-states ctx transition)
     :transition transition}))

(defn- dead-violation
  "A transition enabled somewhere whose next state is never in the type."
  [{:keys [machine] :as ctx} {:keys [subject states transition]}]
  (let [steps (enabled-steps transition states)]
    (when (and (seq steps) (not-any? #(in-type? ctx %) steps))
      (violation subject :transition-dead
                 (assoc (first steps) :errors (explained ctx (:state machine)
                                                         (:next (first steps))))))))

(defn- checked-transitions
  "Transition id -> declaration, each with the states it is checked over as
   its `:state-domain`."
  [{:keys [machine] :as ctx}]
  (update-vals (:transitions machine) #(assoc % :state-domain (transition-states ctx %))))

(defn- reachable-order
  "The states reachable from the machine's `:initial`, breadth first
   (`hive-domain.deadlock/reachable`), each transition stepping inside the
   states it is checked over. Those states bound the exploration, so it
   visits every reachable one."
  [{:keys [machine] :as ctx}]
  (let [transitions (checked-transitions ctx)
        bound (inc (count (into #{} (mapcat :state-domain) (vals transitions))))]
    (:states (deadlock/reachable (assoc machine :transitions transitions) bound))))

(defn- reachable-states
  "`reachable-order` as a set."
  [ctx]
  (set (reachable-order ctx)))

(defn- exit-units
  "One unit per transition, over the states it is checked at, with the
   machine's `:reachable` states (a delay: one exploration serves every
   unit). Reachability is the machine's, so when one transition has no
   finite states, no unit has."
  [ctx]
  (let [units (transition-units ctx)
        reachable (delay (reachable-states ctx))]
    (if (every? :states units)
      (map #(assoc % :reachable reachable) units)
      (map #(assoc % :states nil) units))))

(defn- exit-violation
  "The first enabled step of a transition, from a reachable state, that
   lands outside the finite state domain it is checked over
   (`hive-domain.transition/domain-exits`), with its `:state`, `:input` and
   `:next`. Such a step is no dead end and no successor
   (`hive-domain.transition/step` answers nil), so unrefused it is seen only
   by a model check or a proof. A step from an unreachable state is not
   refused."
  [_ctx {:keys [subject states reachable transition]}]
  (when-let [exit (first (filter (comp @reachable :state)
                                 (transition/domain-exits
                                  (assoc transition :state-domain states))))]
    (violation subject :enabled-transition-leaves-finite-state-domain exit)))

(defn- terminal-units
  "One unit for a machine that declares `:terminal` and has transitions, over
   the states its transitions are checked at; none otherwise. Without finite
   states for every transition the reachable states are unknown, so the unit
   has none and is skipped."
  [{:keys [machine-id machine transitions] :as ctx}]
  (when (and (contains? machine :terminal) (seq transitions))
    (let [units (transition-units ctx)]
      [{:subject [machine-id :terminal]
        :states (when (every? :states units) (into [] (comp (mapcat :states) (distinct)) units))}])))

(defn- moving-transitions
  "Sorted ids of the transitions with an enabled step from `state` that
   changes it. A step that leaves the state as it is is no move, as for a
   dead end (`hive-domain.deadlock/dead-end?`)."
  [transitions state]
  (vec (sort (for [[id transition] transitions
                   :when (some #(and (transition/enabled? transition state %)
                                     (not= state (next-state transition state %)))
                               (:input-domain transition))]
               id))))

(defn- terminal-coverage-violation
  "A `:terminal` that holds at every reachable state of a machine that moves
   declares every state an accepted end, which turns the deadlock check off
   by declaration (`:terminal true` is the plain case). Refused, naming the
   first reachable state with a move and the transitions that move it. A
   terminal that leaves some reachable state non-terminal is accepted, also
   where a move is still enabled in a terminal state."
  [{:keys [machine] :as ctx} {:keys [subject]}]
  (let [transitions (checked-transitions ctx)
        reachable (reachable-order ctx)]
    (when (every? #(deadlock/terminal? machine %) reachable)
      (when-let [[state moving] (first (keep (fn [state]
                                               (let [moving (moving-transitions transitions state)]
                                                 (when (seq moving) [state moving])))
                                             reachable))]
        (violation subject :terminal-covers-every-state
                   {:terminal (:terminal machine) :state state :transitions moving})))))

(defn- closure-units
  "One unit per transition, over the states it is checked at, with the
   machine's `:reachable` states (a delay; empty when some transition has no
   finite states, so only the invariant states of a unit are asked)."
  [ctx]
  (let [units (transition-units ctx)
        reachable (delay (if (every? :states units) (reachable-states ctx) #{}))]
    (map #(assoc % :reachable reachable) units)))

(defn- asked-states
  "The states of a closure unit the strict rule asks: every state of `states`
   that is reachable or keeps every invariant, in domain order."
  [ctx states reachable]
  (let [kept (set (invariant-states ctx states))]
    (filterv #(or (contains? reachable %) (contains? kept %)) states)))

(defn- closure-violation
  "Strict mode (`:next-in-state-type`): the first enabled step of a
   transition, from a reachable state or one that keeps every invariant,
   whose next state is outside the machine's state type. Without strict mode
   `hive-domain.transition/step` disables such a step silently, so the
   effective guard is stronger than the declared one and the default check
   only counts it under `:implicitly-disabled`. The witness names the
   `:transition`, `:state`, `:input`, the offending `:next`, whether the state
   is `:reachable?`, and the type's `:errors`."
  [{:keys [machine] :as ctx} {:keys [subject states reachable transition]}]
  (let [reachable @reachable]
    (when-let [step (first (remove #(in-type? ctx %)
                                   (enabled-steps transition
                                                  (asked-states ctx states reachable))))]
      (violation subject :next-state-outside-type
                 (assoc step
                        :transition (peek subject)
                        :reachable? (contains? reachable (:state step))
                        :errors (explained ctx (:state machine) (:next step)))))))

(defn- checked-inputs
  [transition {:keys [checked-on]}]
  (if (contains? checked-on :input)
    [(:input checked-on)]
    (:input-domain transition)))

(defn- premise-pairs
  "`{:state :input :premise?}` for each invariant state of `states` and
   checked input at which the transition's guard holds, with `:nil-paths` where
   the premise has no value (`hive-domain.step-law/outcome`). A law that
   declares no premise has one that always holds; a declared nil never does, nor
   does the premise of a law that cannot be bound at the transition, which the
   static `:laws` row refuses by name."
  [{:keys [machine] :as ctx} law states]
  (let [transition (get-in machine [:transitions (get-in law [:checked-on :transition])])
        {bound :law} (law-parameter/at-step law machine transition)
        premise (step-law/reader (if bound (declared/premise bound true) false))
        enabled? (predicate (declared/guard transition false))]
    (for [state (invariant-states ctx states)
          input (checked-inputs transition law)
          :let [environment {:state state :input input}]
          :when (enabled? environment)
          :let [found (premise environment)]]
      (cond-> (assoc environment :premise? (= :holds found))
        (map? found) (merge found)))))

(defn- input-violations
  "A law checked on an input its transition does not take."
  [{:keys [machine-id machine checked-laws]}]
  (for [[id law] checked-laws
        :let [{:keys [transition input] :as on} (:checked-on law)
              inputs (get-in machine [:transitions transition :input-domain])]
        :when (and (contains? on :input) (not-any? #(= input %) inputs))]
    (violation [machine-id :law id :checked-on] :unknown-input
               {:transition transition :input input})))

(defn- premise-units
  "One unit per law checked on a transition, over that transition's states,
   with the machine's `:reachable` states in order (a delay). When some
   transition has no finite states the reachable ones are unknown: only the
   premise of a unit is asked, and a unit whose claim is not is `:partly?`."
  [{:keys [machine-id machine checked-laws] :as ctx}]
  (let [finite? (every? :states (transition-units ctx))
        reachable (delay (if finite? (reachable-order ctx) []))]
    (for [[id law] checked-laws
          :let [transition (get-in machine [:transitions (get-in law [:checked-on :transition])])]]
      {:subject [machine-id :law id :checked-on]
       :states (transition-states ctx transition)
       :partly? (and (not finite?) (= :relation (:kind law)))
       :reachable reachable
       :law law})))

(defn- valueless-step
  "The first step the machine takes from a reachable state at which the
   `:relation` law of a premise unit has no value, as `{:state :input
   :nil-paths}`, or nil: the steps `hive-domain.certificate` reads the law at."
  [{:keys [machine]} {:keys [states reachable law]}]
  (let [transition (assoc (get-in machine [:transitions (get-in law [:checked-on :transition])])
                          :state-domain states)
        index (transition/domain-index transition)
        {bound :law} (law-parameter/at-step law machine transition)
        {:keys [expression]} (when (and bound (= :relation (:kind law))) (declared/claim bound))]
    (when (some? expression)
      (let [claim (step-law/reader expression)]
        (first (for [state @reachable
                     input (checked-inputs transition law)
                     :when (transition/enabled? transition index state input)
                     :let [step {:state state :input input}
                           found (claim step)]
                     :when (map? found)]
                 (merge step found)))))))

(defn- reached-units
  "The units of `hive-domain.check-machine.reached-law`, sharing one walk of at
   most `:exploration-limit` states."
  [{:keys [machine exploration-limit] :as ctx}]
  (let [transitions (checked-transitions ctx)]
    (reached-law/units
     ctx transitions
     (when (every? #(some? (:state-domain %)) (vals transitions))
       (delay (deadlock/reachable (assoc machine :transitions transitions)
                                  (or exploration-limit deadlock/exploration-limit)))))))

(defn- premise-violation
  "The violation of one law checked on a transition, or nil: a premise that does
   not cover the guard, or a law that has no value at a step
   (`:law-not-evaluable`, with the `:nil-paths` it reads there)."
  [ctx {:keys [subject states law] :as unit}]
  (when-let [gap (or (first (remove :premise? (premise-pairs ctx law states)))
                     (valueless-step ctx unit))]
    (violation subject
               (if (contains? gap :nil-paths) :law-not-evaluable :law-premise-narrower-than-guard)
               (assoc (select-keys gap [:state :input :nil-paths])
                      :transition (get-in law [:checked-on :transition])))))

;; --- the table -------------------------------------------------------------------

(defn- initial-units
  [{:keys [machine-id states]}]
  [{:subject [machine-id :initial] :states states}])

(defn- initial-domain-violation
  [{:keys [machine]} {:keys [subject states]}]
  (when-not (some #(= (:initial machine) %) states)
    (violation subject :initial-not-in-domain {:initial (:initial machine)})))

(def checks
  "The checks, in report order. The static ones come first; a bounded check
   runs only when no static check refused the machine, so it never evaluates
   an expression that reads a field that does not exist. A `:steps` row has
   `:units` (ctx -> `{:subject :states ...}`) and `:check` (ctx, unit ->
   violation or nil): a unit with no finite `:states` is skipped and named in
   the report."
  [{:id :references :stage :static :violations reference-violations}
   {:id :input-types :stage :static :violations role-type-violations}
   {:id :guards :stage :static :violations guard-violations}
   {:id :updates :stage :static :violations update-violations}
   {:id :laws :stage :static :violations law-violations}
   {:id :terminal :stage :static :violations terminal-violations}
   {:id :domains :stage :values :violations domain-violations}
   {:id :initial :stage :values :violations initial-violations}
   {:id :checked-inputs :stage :values :violations input-violations}
   {:id :lists :stage :values :violations declared-value/list-violations}
   {:id :floats :stage :values :violations declared-value/float-violations}
   {:id :initial-in-domain :stage :steps :units initial-units :check initial-domain-violation}
   {:id :dead-transitions :stage :steps :units transition-units :check dead-violation}
   {:id :domain-exits :stage :steps :units exit-units :check exit-violation}
   {:id :law-premises :stage :steps :units premise-units :check premise-violation}
   {:id :terminal-coverage :stage :steps :units terminal-units :check terminal-coverage-violation}
   {:id :reached-laws :stage :steps :units reached-units :check reached-law/violation}])

(def next-in-state-type
  "The strict row: every enabled step from a reachable or invariant state
   lands in the machine's state type (`closure-violation`). Not in `checks`:
   it is opt-in, through `strict` or `hive-domain.core/check`'s `:strict?`."
  {:id :next-in-state-type :stage :steps :units closure-units :check closure-violation})

(defn strict
  "`table` with the strict row `next-in-state-type` appended, once."
  [table]
  (if (some #(= :next-in-state-type (:id %)) table)
    (vec table)
    (conj (vec table) next-in-state-type)))

(def strict-checks
  "`checks` in strict mode."
  (strict checks))

(def ^:private stages
  "Stages in order: a later stage runs only when every earlier one passed, so
   no step is ever evaluated over a value outside its type."
  [:static :values :steps])

(def CheckRow
  "One row of a check table, a closed shape whose `:stage` is one of
   `stages`. A `:static` or `:values` row has `:violations` (ctx ->
   violations); a `:steps` row has `:units` and `:check`."
  (let [whole-machine (fn [stage]
                        [stage [:map {:closed true}
                                [:id :keyword]
                                [:stage [:= stage]]
                                [:violations fn?]]])]
    [:and map?
     [:multi {:dispatch :stage}
      (whole-machine :static)
      (whole-machine :values)
      [:steps [:map {:closed true}
               [:id :keyword]
               [:stage [:= :steps]]
               [:units fn?]
               [:check fn?]]]]]))

(defn- bad-key
  "The row key a `CheckRow` explanation error names: an unknown or missing
   `:stage` fails the dispatch and is named `:stage`."
  [error]
  (if (= ::m/invalid-dispatch-value (:type error))
    :stage
    (first (:in error))))

(defn checked-table
  "`table` when every row is a `CheckRow`. A table outside that shape is a
   programming error and throws `:hive-domain/invalid-check-table` naming
   the first bad row's `:check` id and its `:key`, so no row is ever
   dropped without a word."
  [table]
  (when-not (sequential? table)
    (throw (ex-info "check-machine table is not a sequence of rows"
                    {:error :hive-domain/invalid-check-table :check nil :key nil
                     :table table})))
  (doseq [row table]
    (when-let [error (first (:errors (m/explain CheckRow row)))]
      (let [check (when (map? row) (:id row))
            k (bad-key error)]
        (throw (ex-info (str "check-machine table row " check " has an invalid " k)
                        {:error :hive-domain/invalid-check-table
                         :check check
                         :key k
                         :explanation (me/humanize (m/explain CheckRow row))})))))
  table)

(defn- validated
  "`violation` of check `check-id` of machine `machine-id`; a violation
   outside `Violation` is a programming error and throws naming both."
  [check-id machine-id violation]
  (when-not (m/validate Violation violation)
    (throw (ex-info (str "check-machine check " check-id " of machine " machine-id
                         " answered a violation outside its schema")
                    {:error :hive-domain/invalid-violation
                     :check check-id
                     :machine machine-id
                     :violation violation
                     :explanation (me/humanize (m/explain Violation violation))})))
  violation)

(defn- runnable-units
  "The units of bounded row `units` on `ctx` that have finite `:states`:
   exactly the units a bounded row executes, and the only evidence that it
   ran."
  [units ctx]
  (filter #(some? (:states %)) (units ctx)))

(defn- executed?
  "Whether bounded row `units` executed on `ctx`: it ran at least one unit,
   or it had no unit at all (nothing to check, nothing skipped). A row
   whose every unit was skipped did not execute."
  [units ctx]
  (or (empty? (units ctx)) (boolean (seq (runnable-units units ctx)))))

(defn- unit-violation
  "`(check ctx unit)` of bounded row `id`. A unit whose check raises an
   `Error` that is not a resource failure (an AssertionError, say) is
   answered as a `:check-raised-error` refusal of the unit's subject, naming
   the check and the error, so the machine fails closed instead of the JVM
   error escaping without a name. A `VirtualMachineError` (out of memory,
   stack overflow) is a resource failure of the host, not a finding about the
   machine: it is never turned into data and propagates as raised. An
   `Exception` is left to `row-violations`."
  [ctx id check unit]
  #?(:clj (try (check ctx unit)
               (catch VirtualMachineError e (throw e))
               (catch Exception e (throw e))
               (catch Error e
                 (violation (:subject unit) :check-raised-error
                            {:check id :error (.getName (class e)) :message (ex-message e)})))
     :cljs (check ctx unit)))

(defn- row-violations
  "The validated violations of row `id` on one machine context. A row that
   throws an `Exception` is a programming error of the table: rethrown as
   `:hive-domain/check-threw` naming the check and the machine, the
   original exception as its cause. An `Error` of a bounded unit is a named
   refusal (`unit-violation`)."
  [ctx {:keys [id units check violations]}]
  (let [found (try
                (doall (if units
                         (keep #(unit-violation ctx id check %) (runnable-units units ctx))
                         (violations ctx)))
                (catch #?(:clj Exception :cljs :default) e
                  (throw (ex-info (str "check-machine check " id " of machine "
                                       (:machine-id ctx) " threw: " (ex-message e))
                                  {:error :hive-domain/check-threw
                                   :check id
                                   :machine (:machine-id ctx)}
                                  e))))]
    (mapv #(validated id (:machine-id ctx) %) found)))

(defn- stage-violations
  [table ctx stage]
  (into [] (comp (filter #(= stage (:stage %)))
                 (mapcat #(row-violations ctx %)))
        table))

(defn- skipped-units
  "`{:check :subject}` of every unit of `table` that has no finite states, or
   of which only a part was asked (`:partly?`)."
  [table ctx]
  (for [{:keys [id units]} table
        :when units
        unit (units ctx)
        :when (or (nil? (:states unit)) (:partly? unit))]
    {:check id :subject (:subject unit)}))

(defn- context-violations
  "The violations of the first stage of one machine context that has any.
   A bounded unit runs over its own finite states, or is skipped."
  [table ctx]
  (or (some #(not-empty (stage-violations table ctx %)) stages) []))

(defn- contexts
  [domain]
  (map (fn [[machine-id machine]] (context domain machine-id machine))
       (sort-by key (:machines domain))))

(defn violations
  "Every Violation of every machine of the normalized, structurally valid
   `domain`, in a deterministic order, under the check `table` (default
   `checks`). A table outside `CheckRow` throws (`checked-table`). The laws are
   asked at `limit` reachable states at most (default
   `hive-domain.deadlock/exploration-limit`)."
  ([domain] (violations domain checks))
  ([domain table] (violations domain table deadlock/exploration-limit))
  ([domain table limit]
   (let [table (checked-table table)]
     (into [] (mapcat #(context-violations table (assoc % :exploration-limit limit)))
           (contexts domain)))))

;; --- reports (data, never refusals) ------------------------------------------------

(defn- implicitly-disabled-row
  [ctx transition]
  (let [leaving (remove #(in-type? ctx %)
                        (enabled-steps transition (invariant-states ctx (:states ctx))))]
    (cond-> {:count (count leaving)}
      (seq leaving) (assoc :first (first leaving)))))

(defn- implicitly-disabled
  "Transition id -> the enabled pairs from an invariant state whose next state
   leaves the state type, which `hive-domain.transition/step` disables."
  [{:keys [transitions] :as ctx}]
  (into (sorted-map)
        (map (fn [[id transition]] [id (implicitly-disabled-row ctx transition)]))
        transitions))

(defn- vacuous-premises
  "Ids of the laws that prove nothing on this machine: a law checked on a
   transition whose premise never holds at that guard's invariant pairs, and a
   law of any kind whose premise holds at no state, as `premises`
   (`hive-domain.premise/report`) found."
  [premises {:keys [checked-laws machine machine-id] :as ctx}]
  (let [idle? (fn [law]
                (let [transition (get-in machine [:transitions
                                                  (get-in law [:checked-on :transition])])]
                  (not-any? :premise? (premise-pairs ctx law (transition-states ctx transition)))))]
    (vec (sort (into (set (get-in premises [:in machine-id]))
                     (keep (fn [[id law]] (when (idle? law) id)))
                     checked-laws)))))

(defn- machine-report
  "What the bounded checks measured, or which of them were skipped, for
   which subject, and why. `:ran` names the bounded rows of `table` that
   executed (`executed?`: a unit ran, or the row had none), never a row merely
   present in the table; a unit that did not run is named under
   `:skipped`. No bounded row executed: `:status :none-ran`."
  [table premises ctx]
  (if (:states ctx)
    (let [ran (into [] (comp (filter :units)
                             (filter #(executed? (:units %) ctx))
                             (map :id))
                    table)
          skipped (vec (skipped-units table ctx))]
      {:bounded-checks (cond-> {:status (if (seq ran) :ran :none-ran) :ran ran}
                         (seq skipped) (assoc :skipped skipped))
       :implicitly-disabled (implicitly-disabled ctx)
       :vacuous-premises (vacuous-premises premises ctx)})
    {:bounded-checks {:status :skipped :reason (:domain-refusal ctx)
                      :skipped (vec (skipped-units table ctx))}}))

(defn report
  "Machine id -> `{:bounded-checks :implicitly-disabled :vacuous-premises}`
   of a domain that passes `violations` under the check `table` (default
   `checks`). A table outside `CheckRow` throws (`checked-table`).
   `premises` is the domain's `hive-domain.premise/report`, made here when the
   caller has none."
  ([domain] (report domain checks))
  ([domain table] (report domain table (premise/report domain)))
  ([domain table premises]
   (let [table (checked-table table)]
     (into (sorted-map)
           (map (fn [ctx] [(:machine-id ctx) (machine-report table premises ctx)]))
           (contexts domain)))))

(m/=> violations [:function [:=> [:cat :map] [:vector Violation]]
                  [:=> [:cat :map [:sequential :map]] [:vector Violation]]
                  [:=> [:cat :map [:sequential :map] pos-int?] [:vector Violation]]])
