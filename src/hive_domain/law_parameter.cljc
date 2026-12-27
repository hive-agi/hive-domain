(ns hive-domain.law-parameter
  "Which value each parameter of a law stands for, at one use of the law.

   A parameter has a ROLE: the machine state, the input of a step, or an
   argument or the result of a method. Its type is another fact, and names the
   role only where one parameter alone has that type and no other role does.
   Wherever two names could take one role, or one name either of two, the
   answer is a problem, never a choice.

   An invariant or liveness law has one role, the state: `bind` calls its
   parameter `:state` once, when the domain is normalized. A law checked on a
   transition has two, the state and the input, and an operation may name the
   same law, so the spec keeps it as written and each reader asks `at-step`
   for the law bound at that transition.

   Both `on-machine` and `at-step` answer `{:law bound}` or `{:problems [..]}`,
   a problem being `{:reason :parameters :roles ..}`."
  (:require [hive-domain.declared :as declared]
            [hive-domain.expr :as expr]
            [hive-domain.lower.bounds :as bounds]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- expressions
  "The entries `[field expression]` of the premise and the assertion of `law`."
  [law]
  (keep #(% law) [declared/premise declared/assertion]))

(defn- reads?
  "Whether `law` reads the variable `variable`."
  [law variable]
  (boolean (some (fn [[_ expression]] (contains? (expr/variables-in expression) variable))
                 (expressions law))))

(defn- of-type
  "The parameters `params` declares with type `type-id`."
  [params type-id]
  (keep (fn [[parameter found]] (when (= found type-id) parameter)) params))

(defn- standing-for
  "The names that stand for `role`: the `declared-names`, and the role's own
   name when the law reads it without declaring it."
  [law role declared-names]
  (vec (sort (cond-> (set declared-names) (reads? law role) (conj role)))))

(defn- differs
  "The problem of `role` declared with a type that is not the one at the use.
   The two must be the same type: a law proven for a narrower one says nothing
   of the other values. A law on a part of the values declares a `:when`."
  [role expected found]
  {:reason :law-param-type-differs :role role :expected expected :declared found
   :parameters [role] :roles [role]})

(defn- wrong-types
  "A problem for each role in `types` (role -> its type) that `params` declares
   with another type."
  [params types]
  (for [[role expected] types
        :let [found (get params role expected)]
        :when (not= expected found)]
    (differs role expected found)))

(defn- ambiguous [parameters roles]
  {:reason :law-parameter-ambiguous :parameters (vec parameters) :roles roles})

(defn- crowded
  "A problem for each role that more than one name stands for."
  [names]
  (for [[role standing] names :when (next standing)]
    (ambiguous standing [role])))

(defn- renamed
  "`law` reading and declaring each role of `names` (role -> `[name]`) under
   the role's own name."
  [law names]
  (let [roles (into {} (for [[role [parameter]] names
                             :when (and parameter (not= role parameter))]
                         [parameter role]))
        variables (update-vals roles #(vector :var %))]
    (if (empty? roles)
      law
      (into (update law :params update-keys #(get roles % %))
            (map (fn [[field expression]] [field (expr/substitute expression variables)]))
            (expressions law)))))

(defn- answer [law names problems]
  (if (seq problems) {:problems (vec problems)} {:law (renamed law names)}))

(defn on-machine
  "`law`, an invariant or liveness law, bound on a machine of state type
   `state`. Its one parameter of that type may have any name."
  [{:keys [params] :as law} state]
  (let [names {:state (standing-for law :state (of-type params state))}]
    (answer law names (concat (wrong-types params {:state state}) (crowded names)))))

(defn unshared
  "`bound`, an answer for `law`, unless an operation names the law too and the
   binding gave a parameter another name: a method binds its own names only,
   so its relation would read a variable nothing binds."
  [{:keys [params]} {bound :law :as answered}]
  (let [aliases (when bound (remove #(contains? (:params bound) %) (keys params)))]
    (if (seq aliases)
      {:problems [{:reason :law-parameter-shared :parameters (vec (sort aliases))
                   :roles (vec (sort (remove #(contains? params %) (keys (:params bound)))))}]}
      answered)))

(defn- method-name?
  "Whether only a method binds `parameter`: `:output`, `:args` or `:argN`."
  [parameter]
  (and (nil? (namespace parameter))
       (some? (re-matches #"output|args|arg\d+" (name parameter)))))

(defn step-types
  "Role -> type-id of a step of `transition` on `machine`, the state first. The
   state is the MACHINE's: the transition fires at every state the machine
   reaches, whatever type it declares (`at-step` refuses another)."
  [machine transition]
  (array-map :state (:state machine) :input (:input transition)))

(defn- at-types
  "`law` bound at a step whose roles have `types` (`step-types`). When the two
   types are equal only the names `:state` and `:input` tell the roles apart."
  [{:keys [params] :as law} {:keys [state input] :as types}]
  (let [one-type? (= state input)
        free (fn [type-id]
               (sort (remove #(or (contains? types %) (method-name? %))
                             (of-type params type-id))))
        names (into (array-map)
                    (for [[role type-id] types]
                      [role (standing-for law role
                                          (cond-> (if one-type? [] (free type-id))
                                            (= type-id (get params role)) (conj role)))]))
        unplaced (when one-type? (free state))]
    (answer law names
            (concat (wrong-types params types)
                    (crowded names)
                    (when (seq unplaced) [(ambiguous unplaced [:state :input])])))))

(defn step-differs
  "The problems, at most one, of a claim about a `transition` that declares
   another state type than `machine`: no one type covers the states it fires
   at. The machine's is `:expected`, for that is the one to declare."
  [machine {:keys [id state]}]
  (when (and state (not= state (:state machine)))
    [{:reason :transition-state-differs :part :checked-on :transition id
      :role :state :expected (:state machine) :declared state
      :parameters [:state] :roles [:state]}]))

(defn at-step
  "`law`, checked on `transition` of `machine`, bound there (`at-types`). A
   transition over another state type than the machine's binds no law
   (`step-differs`)."
  [law machine transition]
  (let [bound (at-types law (step-types machine transition))]
    (if-let [differing (step-differs machine transition)]
      {:problems (into differing (:problems bound))}
      bound)))

(defn- relation
  "The entry `machine` carries for the step law `law-id`, checked on its
   transition `declared`: `{:transition :expression :state-params}`, and
   `:input` when it is checked on one input only. The expression reads the step
   as `:state` and `:input`. Throws when the law cannot be bound there: a reader
   that no check ran before must not choose."
  [law-id {:keys [checked-on] :as law} machine declared]
  (let [{[problem :as problems] :problems bound :law} (at-step law machine declared)
        transition (:transition checked-on)]
    (when problem
      (throw (ex-info (str "Law " law-id " cannot be bound at " transition ": "
                           (:reason problem) " " (:parameters problem))
                      (assoc problem :error :hive-domain/law-parameter :law law-id
                             :transition transition :problems problems))))
    (cond-> {:transition transition
             :expression (:expression (declared/claim bound))
             :state-params (if (contains? (:params bound) :state) [:state] [])}
      (contains? checked-on :input) (assoc :input (:input checked-on)))))

(defn relations
  "Law id -> `relation` of every `:relation` law of `laws` checked on a
   transition of the machine."
  [laws {:keys [transitions] :as machine}]
  (into (sorted-map)
        (for [[id {:keys [kind checked-on] :as law}] laws
              :let [transition (get transitions (:transition checked-on))]
              :when (and transition (= :relation kind))]
          [id (relation id law machine transition)])))

(defn operation-laws
  "The ids of the laws the methods of `operations` name."
  [operations]
  (into #{} (comp (mapcat (comp :methods val)) (keep :law)) operations))

(defn- method-types
  "One error per parameter `law` declares with another type than `method` gives
   it, `:expected` nil when the method has no such argument. The kernel
   quantifies over the declared type, so a proof of the law would say nothing
   of the method's other values. `:state` is no value of a method; a law a
   machine uses as well may declare it."
  [{:keys [params kind checked-on]} types]
  (for [[parameter found] (sort-by key params)
        :when (and (not= found (get types parameter))
                   (not (and (= :state parameter) (or checked-on (not= :relation kind)))))]
    (assoc (differs parameter (get types parameter) found) :part :params)))

(defn- unbound-reads
  "One error per variable `law` reads that the method does not bind: a relation
   reading one is false of every call, whatever is proven of the law."
  [law types]
  (for [[field expression] (expressions law)
        variable (sort (remove #(or (contains? types %) (= :args %))
                               (expr/variables-in expression)))]
    {:reason :unknown-variable :variable variable :part field
     :known (vec (sort (conj (keys types) :args)))}))

(defn method-refusals
  "The errors of every law under each method that names it: a declared type that
   is not the method's (`method-types`), a variable the method does not bind
   (`unbound-reads`)."
  [{:keys [laws operations]}]
  (vec (distinct
        (for [[operation-id {:keys [methods]}] (sort-by key operations)
              {law-id :law :as method} methods
              :let [law (get laws law-id)
                    types (bounds/method-params method)]
              {:keys [part] :as problem} (concat (method-types law types)
                                                 (unbound-reads law types))]
          (merge (dissoc problem :part)
                 {:kind :law :subject [:law law-id part] :law law-id
                  :operation operation-id})))))

(defn- listed-states
  "Law id -> the state types of the machines that list the law as an invariant
   or a liveness law."
  [machines]
  (reduce (fn [acc [law-id state]] (update acc law-id (fnil conj #{}) state))
          {}
          (for [{:keys [state invariants liveness]} (vals machines)
                law-ids [invariants liveness]
                :when (coll? law-ids)
                law-id law-ids]
            [law-id state])))

(defn bind
  "`domain` with every invariant and liveness law of a machine reading the
   state as `:state`. A law that cannot be bound, or that machines of different
   state types list, stays as written, and the check refuses it by name. So
   does a `:relation` law: see `at-step`."
  [{:keys [machines operations laws] :as domain}]
  (let [shared (operation-laws operations)]
    (update domain :laws into
            (for [[id states] (listed-states machines)
                  :let [law (get laws id)]
                  :when (and (map? law) (map? (:params law)) (= 1 (count states))
                             (not= :relation (:kind law)))
                  :let [{bound :law} (cond->> (on-machine law (first states))
                                       (contains? shared id) (unshared law))]
                  :when bound]
              [id bound]))))
