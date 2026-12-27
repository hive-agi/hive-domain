(ns hive-domain.compat
  "The required-versus-provided obligation pair of behavioural subtyping.

   A caller requires a contract, a provider supplies one. The provider may be
   used wherever the caller expects a function of that shape only when it
   honours the caller exactly as far as the caller asked:

     pre   the caller's required precondition IMPLIES the provider's provided
           precondition (the provider refuses no call the caller can make)
     post  the provider's provided postcondition IMPLIES the caller's required
           postcondition (the provider promises at least what the caller needs)

   A provider that STRENGTHENS its precondition breaks the first; one that
   WEAKENS its postcondition breaks the second. Nothing else is stated, and no
   other shape is invented (composition 1.2).

   The two assertions speak of values, so the pair also states which values
   pass: every parameter the caller gives is one the provider takes, by its
   declared type, and every answer is one the caller asked for, by `:output`.
   Where the caller's type is the wider one, the pre obligation has to show the
   difference from the caller's precondition; what cannot be shown is refused
   (`hive-domain.compat.signature`). A parameter only one side has, two names
   mapped onto one, and a provider that may change state outside the caller's
   `:frame` are refused as well.

   Both obligations are produced in the shape `hive-domain.proof/obligation`
   gives a law, so `hive-domain.proof/attempt` takes them unchanged.

   Parameter names are mapped, never assumed equal: `param-map` is required
   variable -> provided variable, and the required side is renamed through it
   (simultaneously, `hive-domain.expr` data throughout) before the implication
   is stated. The result needs no mapping: it is `:result`, or `:output` as an
   alias, or the one name of the postcondition that nothing on either side
   places elsewhere, and both sides call it `:result` first. A name in a
   `:frame`, or mapped onto one, is state and never the result
   (`hive-domain.compat.names`). A parameter is never guessed."
  (:require [hive-domain.compat.signature :as signature]
            [hive-domain.expr :as expr]
            [hive-domain.lower.bounds :as bounds]
            [hive-domain.schema :as hs]
            [malli.core :as m]
            [clojure.string :as str]
            [hive-domain.compat.names :as names]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; ---------------------------------------------------------------- schemas

(def Contract
  "One side of a compatibility check: what a caller requires, or what a
   provider supplies. An open map, so a caller's own extras pass through.

   `:params` is parameter name -> type id, as a law's `:params` is, or a bare
   vector of parameter NAMES for a side that declares no types (as
   `hive-domain.examples.refine`'s own `:params` is). A vector element is bound
   with `untyped`, which names no schema and so places no bound.
   `:types` is the domain type table the bounds of those parameters are read
   from, and is optional; an id only one side defines means the same on both.
   `:output` is the type id of the result, as a method's is: a caller that
   names one asks for no other answer, so the provider has to name one too.
   `:frame` is the state a call may change; a caller without one holds nothing
   unchanged. `:name` (or `:id`) names the side in the obligation ids.
   `:param-map` is required variable -> provided variable, honoured by
   `compatibility-obligations` when its own `param-map` argument is absent.

   Everything without a type is read as an INTEGER: a parameter neither side
   types, a result without an `:output`, a type id no table defines, and every
   state variable, before the call (`:old/n`) and after it, since a contract has
   no place for the type of a state variable. An answer about a state that holds
   other values says nothing of them.

   A parameter is not state: one that is in a `:frame`, or whose old value is
   read, is refused."
  [:map
   [:name {:optional true} :keyword]
   [:id {:optional true} :keyword]
   [:params {:optional true} [:or [:map-of :keyword :qualified-keyword]
                              [:vector :keyword]]]
   [:types {:optional true} [:map-of :qualified-keyword :map]]
   [:output {:optional true} :qualified-keyword]
   [:frame {:optional true} [:set :keyword]]
   [:param-map {:optional true} [:map-of :keyword :keyword]]
   [:pre {:optional true} hs/Expression]
   [:post {:optional true} hs/Expression]])

(def Obligation
  "One compatibility obligation, in the shape `hive-domain.proof/attempt`
   accepts: `:law` names it, `:status :ready-to-lower` unless the expression
   leaves the Ansatz subset (then `:unsupported` with its `:refusal`), and
   `:role` says which half of the pair it is."
  [:map {:closed true}
   [:law :keyword]
   [:kind [:= :compatibility]]
   [:role [:enum :pre :post]]
   [:status [:enum :ready-to-lower :unsupported]]
   [:required {:optional true} :keyword]
   [:provided {:optional true} :keyword]
   [:binders [:map-of :keyword :qualified-keyword]]
   [:bounds [:map-of [:vector :any] :map]]
   [:encodings {:optional true} [:map-of [:vector :any] [:vector :any]]]
   [:operators [:set :keyword]]
   [:checked {:optional true} [:enum :model :lower :proof]]
   [:expression hs/Expression]
   [:reason {:optional true} :keyword]
   [:refusal {:optional true} :map]])

(def Result
  "What `check-compatibility` answers. `:compatible?` is true only when BOTH
   obligations were discharged; `:open` names every obligation that was not.
   `:undefined-types` are the type ids no table defines: the answer reads their
   values as integers."
  [:map {:closed true}
   [:compatible? :boolean]
   [:obligations [:map-of :qualified-keyword Obligation]]
   [:results [:map-of :qualified-keyword :map]]
   [:open [:vector :qualified-keyword]]
   [:counterexamples [:map-of :qualified-keyword :map]]
   [:unmapped {:optional true} [:vector :keyword]]
   [:undefined-types {:optional true} [:vector :qualified-keyword]]])

(def untyped
  "The binder type of a parameter a side declares by name alone (a vector
   `:params`, as `hive-domain.examples.refine` states them). It names no
   schema, so `hive-domain.lower.bounds` places no bound on it: a side that
   declares no type is bound, untyped and unbounded, and never guessed at."
  signature/untyped)

(defn- declared
  "`params` as parameter name -> type id. A vector of names is bound `untyped`;
   a map is taken as it stands."
  [params]
  (if (sequential? params)
    (zipmap params (repeat untyped))
    (into {} params)))

;; ---------------------------------------------------------- substitution

(defn- var-node? [e] (and (vector? e) (= :var (first e))))
(defn- literal-node? [e] (and (vector? e) (= :literal (first e))))

(defn subst
  "`expression` with every free `[:var x]` bound in `bindings` replaced by
   its expression, all at once and capture-avoiding
   (`hive-domain.expr/substitute`): a literal is a value and is left alone,
   a quantifier's binder shadows a binding of the same name in its body, and
   a binder that would capture a free variable of a replacement is renamed."
  [expression bindings]
  (expr/substitute expression bindings))

(defn rename
  "`expression` renamed from `from` names to `to` names, simultaneously."
  [expression from->to]
  (subst expression (into {} (map (fn [[from to]] [from [:var to]])) from->to)))

;; ------------------------------------------------------------- contracts

(defn- pre-of [contract] (get contract :pre true))
(defn- post-of [contract] (get contract :post true))

(defn- canonical
  "`[required provided param-map]` in one vocabulary: `:params` maps, the result
   of both sides called `:result`, and the explicit map or the caller's own."
  [required provided param-map]
  (let [typed #(cond-> % (sequential? (:params %)) (update :params declared))]
    (names/canonical-pair (typed required) (typed provided)
                          (or param-map (:param-map required) {}))))

(defn- side-name
  "The keyword `contract` is named by in an obligation id."
  [contract fallback]
  (or (:name contract) (:id contract) fallback))

(defn- slug [x] (-> (name x) (str/replace #"[^A-Za-z0-9]+" "-")))

(defn- obligation-id
  [role required provided]
  (keyword "hive-domain.compat"
           (str (name role) "-" (slug (side-name required :required))
                "--" (slug (side-name provided :provided)))))

;; ---------------------------------------------------------- obligations

(defn- mapping
  "The required -> provided renaming of a canonical pair: `param-map`, plus the
   identity for a parameter both sides declare. A name in neither stands for
   itself."
  [required provided param-map]
  (let [shared (filter (set (keys (:params provided))) (keys (:params required)))]
    (merge (zipmap shared shared) param-map)))

(def ambient-namespaces
  "Name namespaces whose variables the ENVIRONMENT binds rather than a side's
   `:params`: `old` for values before a call and `refine` for variant
   snapshots (`hive-domain.examples.refine` reserves both). A contract reads
   them without declaring them, so they are bound and need no partner."
  names/ambient-namespaces)

(defn ambient?
  "True when `x` is an ambient name, which no side has to declare."
  [x]
  (names/ambient? x))

(defn- provided-vars
  "Every variable `provided` reads."
  [provided]
  (into (set (expr/variables-in (pre-of provided)))
        (expr/variables-in (post-of provided))))

(defn- bound?*
  "True when `name` is bound on the provider side: declared as a parameter,
   read there, or ambient. `:result` is the compared value, not a parameter,
   and needs no binding."
  [name bound read]
  (or (= :result name) (contains? bound name) (contains? read name) (ambient? name)))

(defn- covered?
  "True when `name` can be stated against `provided`: it is bound there, or
   `param-map` renames it onto a name that is.

   A rename onto a name the provider neither declares nor reads is NOT covered:
   the rename makes the required demand speak of a variable nothing on the
   provider side constrains, so the implication holds for free and says
   nothing — the silent vacuity this exists to catch."
  [name map* bound read]
  (or (bound?* name bound read)
      (when-let [target (get map* name)]
        (bound?* target bound read))))

(defn unmapped
  "The variables `required` reads that `param-map` leaves without a partner in
   `provided`, sorted: the names the stated implication may mis-relate.

   Unmapped includes a name mapped onto a target the provider declares
   nothing of, which would otherwise be silently vacuous."
  ([required provided] (unmapped required provided (:param-map required)))
  ([required provided param-map]
   (let [[required provided param-map] (canonical required provided param-map)
         map* (mapping required provided param-map)
         bound (set (keys (:params provided)))
         read-by-provider (provided-vars provided)
         read (into (set (expr/variables-in (pre-of required)))
                    (expr/variables-in (post-of required)))]
     (vec (sort (remove #(covered? % map* bound read-by-provider) read))))))

(defn- statement-refusal
  "Why `expression`, its paths typed by `reads` and coded by `encodings`, is not
   a statement the lowering can take, or nil.

   A name the PROVIDER side names nothing of — neither a parameter it declares
   nor a name it reads — is an `:unbound-variable`: over an unbound name the
   implication is vacuous. A path has to be an integer or a closed encoding
   (`bounds/type-refusal`)."
  [provided expression reads encodings]
  (let [named (set (keys (:params provided)))
        read (provided-vars provided)
        names (sort (expr/variables-in expression))
        typed? (fn [{:keys [types params]} path] (contains? types (get params (first path))))]
    (or (expr/ansatz-refusal expression)
        (when-let [unbound (first (remove #(bound?* % named read) names))]
          {:reason :unbound-variable :variable unbound})
        ;; A contract may leave a parameter or its result untyped: the pair is
        ;; then stated of integers alone.
        (some (fn [{:keys [types params] :as table}]
                (bounds/type-refusal types params encodings
                                     (filterv #(typed? table %) (expr/read-paths expression))))
              reads))))

(defn- together
  "`assertion`, and each of `more` beside it."
  [assertion more]
  (if (seq more) (into [:and assertion] more) assertion))

(defn- obligation
  "The obligation `role` states between the two contracts: `premise` implies
   `conclusion`, with what the signatures assume of the names read and what they
   owe beside the conclusion (`half`, one half of `signature/agreement`).

   The obligation is `:ready-to-lower` unless that cannot be stated
   (`statement-refusal`) or the signatures already part (the `:refusal` of
   `half`); then it is `:unsupported` and carries the refusal. It is never
   approximated."
  [role [required provided] [premise conclusion] {:keys [reads assumed owed] :as half}]
  (let [conclusion (together conclusion owed)
        read (sort (expr/variables-in [:implies premise conclusion]))
        expression [:implies (together premise (keep assumed read)) conclusion]
        paths (mapv vector read)
        encodings (select-keys (:encodings half) paths)
        refusal (or (statement-refusal provided expression reads encodings) (:refusal half))]
    (cond-> {:law (obligation-id role required provided)
             :kind :compatibility
             :role role
             :status (if refusal :unsupported :ready-to-lower)
             :binders (select-keys (into {} (mapcat :params) reads) read)
             :bounds (into {} (mapcat #(bounds/of-paths (:types %) (:params %) paths)) reads)
             :operators (expr/operators-in expression)
             :expression expression}
      (side-name required nil) (assoc :required (side-name required nil))
      (side-name provided nil) (assoc :provided (side-name provided nil))
      (seq encodings) (assoc :encodings encodings)
      refusal (assoc :reason :outside-the-ansatz-subset :refusal refusal))))

(defn compatibility-obligations
  "The two obligations a provider must meet to be used where a caller requires
   its shape: `[:pre :post]`, in the order the pair is stated.

   The pre obligation is `required-pre` IMPLIED BY ... namely
   `(required-pre -> provided-pre)`; the post obligation is
   `(provided-post -> required-post)`. The required side is renamed through
   `param-map` (required variable -> provided variable) first, so two sides may
   name their parameters differently.

   Each half is stated for the values that pass: the pre half reads a parameter
   under the caller's type, the post half the result under the provider's. Where
   the type on the receiving side is narrower, its bounds stand beside the
   assertion to be shown; where the signatures cannot agree at all the half is
   `:unsupported`, its `:refusal` naming why (`signature/agreement`).

   An invalid contract yields `{:error :invalid-contract :explain ...}` instead
   of obligations; `unmapped` lists required variables left without a partner."
  ([required provided] (compatibility-obligations required provided nil))
  ([required provided param-map]
   (if-let [bad (first (keep (fn [[which contract]]
                               (when-let [explain (m/explain Contract contract)]
                                 {:error :invalid-contract
                                  :which which
                                  :explain explain}))
                             [[:required required] [:provided provided]]))]
     bad
     (let [[required provided param-map] (canonical required provided param-map)
           map* (mapping required provided param-map)
           agreed (signature/agreement required provided #(get map* % %))
           sides [required provided]]
       [(obligation :pre sides [(rename (pre-of required) map*) (pre-of provided)]
                    (:pre agreed))
        (obligation :post sides [(post-of provided) (rename (post-of required) map*)]
                    (:post agreed))]))))

;; ------------------------------------------------------------- discharge

#?(:clj
   (defn- attempted
     "`obligation` discharged by a real proof backend (`hive-domain.proof`)."
     [backend obligation]
     ((requiring-resolve 'hive-domain.proof/attempt) backend obligation)))

(defn- holds? [expression state]
  (true? (expr/evaluate expression state)))

(defn- states
  "Every map from `vars` to a value of its domain, in a stable order. A domain
   that leaves a variable out is the default `-2..2`: a bounded check never
   silently ranges over nothing."
  [vars domain]
  (let [domain (cond (fn? domain) domain
                     (map? domain) #(get domain %)
                     (sequential? domain) (constantly domain)
                     (nil? domain) (constantly (range -2 3))
                     :else (constantly nil))]
    (reduce (fn [acc x] (for [s acc d (or (seq (domain x)) (range -2 3))] (assoc s x d)))
            [{}] (sort vars))))

(defn- refuting-state
  "The first state over `domain` where `expression` does not hold, or nil."
  [expression domain]
  (first (remove #(holds? expression %) (states (expr/variables-in expression) domain))))

(defn- unsupported-result
  "The `:unsupported` result for `obligation`, keeping the reason and refusal
   its statement carried. `:outside-the-ansatz-subset` when it carried none.
   A refusal whose reason is the precise cause (`:unbound-variable`) is
   reported by that reason, so a caller can tell the two apart."
  [obligation]
  (let [refusal (:refusal obligation)
        precise (:reason refusal)]
    (cond-> {:law (:law obligation)
             :status :unsupported
             :reason (if (and precise (not= :outside-the-ansatz-subset precise))
                       precise
                       (or (:reason obligation) :outside-the-ansatz-subset))}
      refusal (assoc :refusal refusal))))

(defn- checked
  "`obligation` checked against `backend`: a proof backend through
   `hive-domain.proof`, a bounded `:model` domain by enumeration (so a
   refutation carries the state that broke it), otherwise the lowering alone —
   which reports whether the obligation can be lowered at all and discharges
   nothing.

   An obligation its statement already refused (`:unsupported`) is never
   reported `:proven`, whatever the backend: no lowering states the law, so a
   bounded check passing proves that bounded check, not the law. It stays
   `:unsupported`, keeping the reason and refusal its statement carried — a
   proof backend is not asked to lower a law the statement already refused, so
   the precise cause is not flattened into a lowering refusal. A state that
   does break it is kept as a `:counterexample` beside that status, since a
   refutation is sound even where a proof is not."
  [backend obligation]
  (let [expression (:expression obligation)
        refused (= :unsupported (:status obligation))]
    (cond
      (and refused (contains? backend :model))
      (cond-> (assoc (unsupported-result obligation) :checked :model)
        (refuting-state expression (:model backend))
        (assoc :counterexample (refuting-state expression (:model backend))))

      refused (unsupported-result obligation)

      (and backend (:prove backend))
      #?(:clj (attempted backend obligation)
         :cljs {:law (:law obligation) :status :unsupported
                :reason :no-proof-backend})

      (contains? backend :model)
      (if-let [state (refuting-state expression (:model backend))]
        {:law (:law obligation) :status :refuted :counterexample state}
        {:law (:law obligation) :status :proven :checked :model})

      (contains? backend :lower)
      (let [refusal (expr/ansatz-refusal expression)]
        (if refusal
          (-> (unsupported-result obligation) (assoc :refusal refusal))
          {:law (:law obligation) :status :lowered :checked :lower}))

      :else
      {:law (:law obligation) :status :unsupported :reason :no-backend})))

(defn- undefined-types
  "The type ids the two contracts name for a parameter or the result and neither
   defines in its `:types`, sorted. Their values are read as integers."
  [required provided]
  (let [named (mapcat (fn [{:keys [params output]}] (cons output (vals (declared params))))
                      [required provided])]
    (->> named
         (remove #(or (contains? #{nil untyped} %)
                      (contains? (:types required) %)
                      (contains? (:types provided) %)))
         distinct sort vec)))

(defn- remarks
  "What a report on the pair says beside its verdict, each key only when there
   is something to say."
  [required provided param-map]
  (into {} (filter (comp seq val))
        {:unmapped (unmapped required provided param-map)
         :undefined-types (undefined-types required provided)}))

(defn- counterexamples
  "Obligation id -> the state that broke it, for each of `results` with one."
  [results]
  (into {} (keep (fn [[id result]]
                   (when-let [state (:counterexample result)] [id state])))
        results))

(defn check-compatibility
  "Discharge both obligations of `required` against `provided` through
   `backend`, by obligation id.

   `backend` is one of:

     {:prove f :verify g}  a `hive-domain.proof` backend; only a kernel-verified
                           certificate is `:proven`, and a refutation keeps the
                           counterexample the backend gave.
     {:model domain}       a bounded check by enumeration, `domain` a collection
                           of values, a variable -> values function, or a map;
                           variables it leaves out range over -2..2. A state
                           where an obligation fails is the counterexample.
     {:lower true}         the lowering alone: `:lowered` or `:unsupported`,
                           nothing proven.

   An obligation its statement refused (`:unsupported`: outside the Ansatz
   subset, or reading a variable the provider declares nothing of) is never
   counted discharged, whatever the backend — a proof backend is not asked to
   lower a law the statement already refused. Enumeration proves the
   enumeration; the law the obligation states may be a weaker thing than what
   the theorem would have said, so the obligation stays open, `:unsupported`,
   and names its reason — unless the enumeration refutes it, which outranks it.

   `:compatible?` is true only when EVERY obligation is `:proven` (or
   `:lowered`, under `:lower`) and none is open. `:open` names the rest.

   `:undefined-types` lists the type ids neither side defines. The answer holds
   only if their values are integers: that is how they were read."
  ([backend required provided] (check-compatibility backend required provided nil))
  ([backend required provided param-map]
   (let [obligations (compatibility-obligations required provided param-map)]
     (if (map? obligations)
       (assoc obligations :compatible? false :open [] :results {} :counterexamples {})
       (let [by-id (into {} (map (juxt :law identity)) obligations)
             results (into {} (map (fn [o] [(:law o) (checked backend o)])) obligations)
             passing? (if (contains? backend :lower)
                        #(#{:proven :lowered} (:status %))
                        #(= :proven (:status %)))
             open (->> obligations
                       (map :law)
                       (filter #(not (passing? (get results %))))
                       vec)]
         (merge {:compatible? (empty? open)
                 :obligations by-id
                 :results results
                 :open open
                 :counterexamples (counterexamples results)}
                (remarks required provided param-map)))))))

(defn compatible?
  "True when `check-compatibility` discharged every obligation of `backend`."
  ([backend required provided] (compatible? backend required provided nil))
  ([backend required provided param-map]
   (true? (:compatible? (check-compatibility backend required provided param-map)))))

(m/=> subst [:=> [:cat hs/Expression [:map-of :keyword hs/Expression]] hs/Expression])
(m/=> rename [:=> [:cat hs/Expression [:map-of :keyword :keyword]] hs/Expression])
(m/=> compatibility-obligations
  [:=> [:cat Contract Contract [:maybe [:map-of :keyword :keyword]]]
   [:or [:vector Obligation] [:map [:error [:= :invalid-contract]]]]])
(m/=> check-compatibility
  [:=> [:cat [:maybe :map] Contract Contract [:maybe [:map-of :keyword :keyword]]] :map])
