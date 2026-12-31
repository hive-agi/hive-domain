(ns hive-domain.lower.inductive
  "Lower a machine's invariants to inductive proof obligations.

   For each invariant of a machine with declared transitions there is one
   `:inductive-init` obligation, the invariant at the initial state, and one
   `:inductive-step` obligation per transition and declared input: every
   machine invariant and the guard at a state imply the invariant at the next
   state. Together they state the invariant for every reachable state, however
   many there are.

   An obligation is the portable expression AST, with the next state written
   in terms of the current one by substituting each update for the field it
   assigns. `hive-domain.lower.ansatz` lowers it like any other law.

   A transition fires only when the next state lies in the state type
   (`hive-domain.transition/step`), so the integer bounds of the state type on
   an updated field are hypotheses of the step, and the bounds on the current
   state enter through `:bounds`.

   Liveness is out of reach of this lowering. Anything it cannot state exactly
   is REFUSED with a reason."
  (:require [hive-domain.lower.obligation-id :as oid]
            [hive-domain.expr :as expr]
            [hive-domain.lower.bounds :as bounds]
            [malli.core :as m]
            [hive-domain.declared :as declared]
            [hive-domain.expr.collection :as collection]
            [hive-domain.lower.ansatz :as ansatz]
            [clojure.string :as str]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private state-variable [:var :state])
(def ^:private input-variable [:var :input])

(defn- static-key
  "`[k]` when `expression` is a statically known key, else nil."
  [expression]
  (if (vector? expression)
    (when (= :literal (first expression)) [(second expression)])
    [expression]))

(defn- literal
  "`value` as an expression. A vector is an operator application unless wrapped."
  [value]
  (if (vector? value) [:literal value] value))

(defn- field-read
  "`[k]` when `expression` reads state field `k`, else nil."
  [expression]
  (when (and (vector? expression)
             (= :get (first expression))
             (= state-variable (second expression)))
    (static-key (nth expression 2))))

(defn- projected
  "`[:get [:literal m] k]` reduced to the value it names; anything else as is."
  [expression]
  (let [[op target key] expression
        k (when (= :get op) (static-key key))]
    (if (and k (vector? target) (= :literal (first target)) (map? (second target)))
      (literal (get (second target) (first k)))
      expression)))

(declare rewrite)

(defn- rewrite-quantifier [expression fields input]
  (let [[op [name & sources] body] (collection/avoid-binder-capture expression (vals fields))]
    [op (into [name] (map #(rewrite % fields input)) sources)
     (rewrite body
              (if (= :state name) {} fields)
              (if (= :input name) ::none input))]))

(defn rewrite
  "Replace free state field and input reads simultaneously. A quantifier's
   binder scopes only its body, and cannot capture a free name of an update."
  [expression fields input]
  (cond
    (not (vector? expression)) expression
    (= :literal (first expression)) expression
    (= input-variable expression) (if (= ::none input) expression [:literal input])
    (collection/quantifier? (first expression)) (rewrite-quantifier expression fields input)
    :else
    (let [read (field-read expression)]
      (cond
        (and read (contains? fields (first read))) (get fields (first read))
        read expression
        :else (projected (into [(first expression)]
                               (map #(rewrite % fields input))
                               (rest expression)))))))

(defn- reads-whole-state?
  "True when `expression` uses the state other than through a named field."
  [expression]
  (cond
    (not (vector? expression)) false
    (= :literal (first expression)) false
    (= state-variable expression) true
    (field-read expression) false
    :else (boolean (some reads-whole-state? (rest expression)))))

(defn- conjuncts
  [expression]
  (if (and (vector? expression) (= :and (first expression)))
    (mapcat conjuncts (rest expression))
    [expression]))

(defn- implication
  "`hypotheses` implying `goal`, one antecedent each, in order."
  [hypotheses goal]
  (reduce (fn [consequent hypothesis] [:implies hypothesis consequent])
          goal
          (reverse hypotheses)))

(defn obligation-id
  "The id of one obligation of `invariant-id` on `machine-id`. `parts` name it
   within the invariant: `[\"init\"]`, or `[\"step\" transition index]` with the
   transition's own id. Different obligations have different ids
   (`hive-domain.lower.obligation-id`)."
  [machine-id invariant-id parts]
  (oid/machine-id :inductive machine-id invariant-id parts))

(defn successor
  "`expression` stated of the state `updates` produce from the current state
   under `input`: each field an update assigns is read through the update."
  [expression updates input]
  (rewrite expression
           (update-vals updates #(rewrite % {} input))
           ::none))

(defn- next-state-bounds
  "The state type's bounds on the fields `updates` compute, as hypotheses over
   the current state. A literal or unchanged field adds nothing."
  [types state-type updates input]
  (for [[field update] (sort-by (comp str key) updates)
        :let [value (rewrite update {} input)]
        :when (and (vector? value)
                   (not= :literal (first value))
                   (not= [field] (field-read value)))
        [side op] [[:min :>=] [:max :<=]]
        :let [limit (get-in (bounds/of-paths types {:state state-type}
                                             [[:state field]])
                            [[:state field] side])]
        :when limit]
    [op value limit]))

(defn- stated
  "The obligation map for `expression`, or for a refusal `{:reason ...}`. An
   expression inside the kernel's fragment that reads a field the state type
   does not hold to an integer or a closed encoding is refused too."
  [base types state-type expression]
  (if (and (map? expression) (:reason expression))
    (merge base {:status :unsupported} expression)
    (let [read (expr/read-paths expression)
          params {:state state-type}
          refusal (expr/ansatz-refusal expression)
          encodings (bounds/encodings types params read)
          untyped (when-not refusal (bounds/type-refusal types params encodings read))]
      (if untyped
        (merge base {:status :unsupported} untyped)
        (cond-> (merge base
                       {:status (if (nil? refusal)
                                  :ready-to-lower
                                  :unsupported)
                        :binders {:state state-type}
                        :operators (expr/operators-in expression)
                        :expression expression
                        :bounds (bounds/of-paths types params read)})
          (seq encodings) (assoc :encodings encodings)
          refusal (assoc :refusal refusal))))))

(defn- initial-claim
  [invariant initial]
  (cond
    (reads-whole-state? invariant) {:reason :whole-state-read :part :invariant}
    (not (map? initial)) {:reason :initial-is-not-a-record}
    :else
    (let [claim (rewrite invariant (update-vals initial literal) ::none)
          ;; free reads only: a quantifier's binder is bound in its body
          unbound (expr/read-paths claim)]
      (if (seq unbound)
        {:reason :initial-leaves-paths-unbound :paths unbound}
        claim))))

(defn- encoded-update-refusal
  "A refusal for the first update that assigns an encoded field something
   other than one of its members or a state field of the same members, else
   nil."
  [types state-type updates input]
  (some (fn [[field update]]
          (let [members-of #(get (bounds/encodings types {:state state-type} [%]) %)]
            (when-let [members (members-of [:state field])]
              (let [value (rewrite update {} input)
                    read (field-read value)
                    member (if (vector? value) (second value) value)]
                (cond
                  read
                  (when (not= members (members-of [:state (first read)]))
                    {:reason :update-mixes-encodings
                     :part [:update field]
                     :paths [[:state field] [:state (first read)]]})

                  (and (vector? value) (not= :literal (first value)))
                  {:reason :encoded-update-not-a-member
                   :part [:update field]}

                  (not (some #(= member %) members))
                  {:reason :literal-outside-encoding
                   :part [:update field]
                   :value member
                   :members members})))))
        (sort-by (comp str key) updates)))

(defn- step-claim
  "The step of `invariant` over one `transition` and `input`, or a refusal. The
   bounds of `state-type` are hypotheses on the state before and after, so a
   transition declared over another state type is refused: it fires at states
   outside them. A transition that declares no guard contributes no hypothesis;
   a declared nil is one outside the kernel fragment, so the step is refused."
  [types state-type hypotheses invariant {:keys [state updates] :as transition} input]
  (let [guard (declared/guard transition true)
        opaque (some (fn [[part expression]]
                       (when (reads-whole-state? expression) part))
                     (concat [[:invariant invariant] [:guard guard]]
                             (map (fn [[field update]] [[:update field] update])
                                  updates)))]
    (cond
      opaque {:reason :whole-state-read :part opaque}
      (and state (not= state state-type)) {:reason :transition-state-differs :part state}
      :else
      (or (encoded-update-refusal types state-type updates input)
          (implication
           (->> (concat hypotheses
                        (conjuncts (rewrite guard {} input))
                        (next-state-bounds types state-type updates input))
                (remove true?)
                distinct)
           (successor invariant updates input))))))

(defn- invariant-obligations
  "The initial obligation and the steps of one invariant. `siblings` holds the
   `:hypotheses` every step is given, under `:assumes` the invariants they come
   from, and under `:suffix` what tells its theorem from the one that assumes
   every invariant, nil for that one."
  [types machine-id {:keys [state initial transitions]} siblings invariant-id law]
  (let [{:keys [assumes hypotheses suffix]} siblings
        base {:machine machine-id :invariant invariant-id}
        named (fn [parts extra]
                (let [id (obligation-id machine-id invariant-id parts)]
                  (merge base {:law id} extra)))
        step (fn [parts extra]
               (let [{:keys [law] :as found} (named parts extra)]
                 (cond-> found
                   suffix (assoc :theorem-name
                                 (symbol (str (ansatz/theorem-symbol law) suffix))))))
        init (named ["init"] {:kind :inductive-init :assumes []})]
    (if (not= :invariant (:kind law))
      [(stated init types state
               {:reason :not-an-invariant :law-kind (:kind law)})]
      (cons
       (stated init types state (initial-claim (:expression law) initial))
       (for [[transition-id transition] (sort-by (comp str key) transitions)
             [index input] (map-indexed vector (:input-domain transition))]
         (stated (step ["step" transition-id (inc index)]
                       {:kind :inductive-step
                        :transition transition-id
                        :input input
                        :assumes assumes})
                 types state
                 (step-claim types state hypotheses (:expression law)
                             transition input)))))))

(defn- assumptions
  "The hypotheses the steps of a machine take from its `invariants`, those in
   `kept` alone. The `:suffix` numbers the invariants left out by their place
   in sorted order, so theorems from different hypotheses never share a name:
   the kernel remembers names."
  [invariants laws kept]
  (let [usable (->> (distinct invariants)
                    (filter #(= :invariant (:kind (get laws %))))
                    (remove #(:vacuous? (get laws %)))
                    (remove #(reads-whole-state? (:expression (get laws %)))))
        used (filter kept usable)
        dropped (keep-indexed (fn [index id] (when-not (kept id) (inc index)))
                              (sort usable))]
    {:assumes (vec (sort used))
     :hypotheses (mapcat #(conjuncts (:expression (get laws %))) used)
     :suffix (when (seq dropped) (str "_without_" (str/join "_" dropped)))}))

(defn obligations
  "Every inductive obligation of `machine`, by obligation id.

   `types` is the domain's normalized `:types`; `machine` carries `:state`,
   `:initial`, `:invariants` and `:transitions`; `laws` holds, for each
   invariant id, at least `:kind` and `:expression`. Every invariant of the
   machine but a `:vacuous?` one (`hive-domain.premise/marked`) is a hypothesis
   of every step, so the invariants are proved inductive together, and
   `:assumes` names them on each obligation: a proven step establishes its
   invariant only when every one of them is established too
   (`hive-domain.induction`). When `machine` carries `::assuming`, a set of
   invariant ids, the steps assume those of them alone, under theorem names of
   their own (see `restating`). A machine without transitions has no
   obligations: its behaviour is not declared, so nothing inductive can be said
   of it."
  [types machine-id {:keys [invariants transitions] ::keys [assuming] :as machine} laws]
  (if (empty? transitions)
    (sorted-map)
    (let [types (bounds/raised types)
          siblings (assumptions invariants laws (or assuming (constantly true)))]
      (oid/distinct-index
       (sorted-map)
       (for [invariant-id (distinct invariants)
             obligation (invariant-obligations types machine-id machine siblings
                                               invariant-id (get laws invariant-id))]
         [(:law obligation) obligation])))))

(defn restating
  "`(fn [machine-id assumes])` answering the `obligations` of a machine of
   `machines` whose steps assume the invariants `assumes` alone, nil for a
   machine that is not there. `laws-on` answers the laws for a machine id, its
   vacuous ones marked (`hive-domain.premise/marked`). Answers are remembered:
   a machine has one obligation per certificate and few distinct sets of
   assumptions."
  [types machines laws-on]
  (let [stated (memoize (fn [machine-id kept]
                          (when-let [machine (get machines machine-id)]
                            (obligations types machine-id
                                         (assoc machine ::assuming kept)
                                         (laws-on machine-id)))))]
    (fn [machine-id assumes] (stated machine-id (set assumes)))))

(defn as-assumed
  "`obligation` as `restate` (see `restating`) states it under the invariants
   `certificate` says it assumed, when that is a list of other invariants than
   the ones `obligation` assumes; else `obligation` itself. A record that names
   an unknown invariant, or lists them in another order, equals the `:assumes`
   of no obligation this answers. An `obligation` that is refused, as that of a
   vacuous invariant is, is answered as it is: it is never proven again."
  [restate {:keys [law machine assumes status] :as obligation} certificate]
  (let [recorded (:assumes certificate)]
    (or (when (and machine (= :ready-to-lower status)
                   (vector? recorded) (not= assumes recorded))
          (get (restate machine recorded) law))
        obligation)))

(m/=> as-assumed [:=> [:cat ifn? [:maybe :map] [:maybe :map]] [:maybe :map]])

(m/=> restating [:=> [:cat [:maybe :map] [:maybe :map] ifn?] ifn?])

(m/=> obligation-id
  [:=> [:cat :keyword :keyword [:sequential [:or :string :keyword pos-int?]]] :keyword])
(m/=> successor [:=> [:cat :any [:map-of :any :any] :any] :any])
(m/=> obligations
  [:=> [:cat [:maybe :map] :keyword :map [:maybe :map]]
   [:map-of :keyword [:map [:law :keyword] [:status :keyword]]]])
