(ns hive-domain.examples.refine
  "Correctness by construction over Expr: a triple `{:pre :post :frame :stmt}`
   is refined by six rules (skip, assign, seq, case, loop, call) plus weaken
   and strengthen. Each rule yields side conditions, each a closed
   `[:implies ...]` Expr, and `obligations` states them in the shape of
   `hive-domain.proof/obligations`."
  (:require [clojure.string :as str]
            [hive-domain.expr :as expr]
            [hive-domain.lower.bounds :as bounds]
            [hive-domain.schema :as hs]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; ---------------------------------------------------------------- schemas

(def Var
  "A program variable: the name an Expr reads through `[:var x]`."
  :keyword)

(def Stmt
  "A statement of the refinement language. `[:hole id]` is work not done yet."
  [:schema
   {:registry
    {::stmt [:multi {:dispatch first}
             [:hole [:tuple [:= :hole] :keyword]]
             [:skip [:tuple [:= :skip]]]
             [:assign [:tuple [:= :assign] [:map-of Var hs/Expression]]]
             [:seq [:tuple [:= :seq] [:ref ::stmt] hs/Expression [:ref ::stmt]]]
             [:case [:cat [:= :case] [:+ [:tuple hs/Expression [:ref ::stmt]]]]]
             [:loop [:tuple [:= :loop]
                     [:map {:closed true}
                      [:guard hs/Expression]
                      [:inv hs/Expression]
                      [:variant hs/Expression]
                      [:body [:ref ::stmt]]]]]
             [:call [:cat [:= :call] :keyword [:map-of :keyword hs/Expression]
                     [:? [:cat [:= :into] Var]]]]
             [:weaken [:tuple [:= :weaken] hs/Expression [:ref ::stmt]]]
             [:strengthen [:tuple [:= :strengthen] hs/Expression [:ref ::stmt]]]]}}
   ::stmt])

(def ret-var
  "The reserved result variable. It belongs to the rules (namespace `refine`,
   contract rule 1): a triple's Q may name it when the triple carries
   `:result`, a contract's `:post` may name it for the op's own result;
   frames, assignment targets, call arguments and `:into` targets, guards,
   midpoints, P, `:result` itself and contract preconditions, effects and
   results may not."
  :refine/ret)

(def Triple
  "`{P} S {Q}` with the variables `S` may change. `:result`, when present, is
   the Expr the program returns, read in the final state: Q may name the
   result as `[:var :refine/ret]` and every rule sees Q[ret := result].
   A key and not a statement form: it needs no rule of its own."
  [:map {:closed true}
   [:pre hs/Expression]
   [:post hs/Expression]
   [:frame [:set Var]]
   [:stmt Stmt]
   [:result {:optional true} hs/Expression]])

(def Contract
  "What a `[:call op args]` may assume of `op`. `:post` names the value of a
   frame variable `x` before the call as `[:var :old/x]`; `:effect` is a
   simultaneous assignment over the parameters and the state, read only by
   the interpreter `run`. `:post` may name the op's own result as
   `:refine/ret`, but only for a `[:call op args :into x]`, which substitutes
   it to `x`; `:result` (an Expr over the parameters and the state before
   the call) is the value `run` binds to `x`."
  [:map
   [:params [:vector :keyword]]
   [:pre hs/Expression]
   [:post hs/Expression]
   [:frame [:set Var]]
   [:effect {:optional true} [:map-of Var hs/Expression]]
   [:result {:optional true} hs/Expression]])

(def SideCondition
  [:map {:closed true}
   [:id :qualified-keyword]
   [:rule :keyword]
   [:path [:vector [:or :int :keyword]]]
   [:expression hs/Expression]])

;; ---------------------------------------------------------- substitution

(defn- var-node? [e] (and (vector? e) (= :var (first e))))
(defn- literal-node? [e] (and (vector? e) (= :literal (first e))))

(defn subst
  "`expr` with every free `[:var x]` bound in `bindings` replaced by its Expr,
   all at once and capture-avoiding (`hive-domain.expr/substitute`): a
   quantifier's bound name shadows a binding of the same name in its body,
   and a binder that would capture a free variable of a replacement is
   renamed. Literals are values and are left alone."
  [expr bindings]
  (expr/substitute expr bindings))

(m/=> subst [:=> [:cat hs/Expression [:map-of Var hs/Expression]] hs/Expression])

;; ------------------------------------------------------- Expr builders

(defn- v [x] [:var x])

(defn- result-binding
  "`{:refine/ret e}` when `declaration`, a triple or a contract, declares the
   `:result` e, else `{}`. Decided by key: nil and false are results."
  [declaration]
  (if-let [[_ result] (find declaration :result)] {ret-var result} {}))

(defn conjunction
  "Conjunction of the expressions `es`, as the `:and` of them. Expr reads
   none as true and one as itself, so a rule may state a premise set of any
   size without a helper deciding what emptiness means."
  [& es]
  (into [:and] es))

(defn disjunction
  "Disjunction of the expressions `es`, as the `:or` of them; none is false,
   one is itself."
  [& es]
  (into [:or] es))

(defn implies [a b] [:implies a b])

;; ------------------------------------------------------- side conditions

(defn- path-part [p] (if (keyword? p) (name p) (str p)))

(defn condition-id
  "Stable id of the side condition `kind` stated at `path` of the tree."
  [path kind]
  (keyword "refine" (str/join "." (concat ["s"] (map path-part path) [(name kind)]))))

(defn- condition
  [rule path kind expression]
  {:id (condition-id path kind) :rule rule :path path :expression expression})

(defn- refusal
  [rule path kind reason details]
  {:id (condition-id path kind) :rule rule :path path
   :refusal (merge {:reason reason} details)})

(defn conditions
  "Side conditions of `{pre} stmt {post}` under `rules`, a map from Stmt tag
   to rule function. A rule function takes `rules`, the context
   `{:pre :post :frame :contracts}`, the statement and its path, and returns
   a vector of side conditions; it recurses through `conditions` for the
   sub-triples it states."
  [rules ctx stmt path]
  (if-let [rule (get rules (first stmt))]
    (rule rules ctx stmt path)
    [(refusal (first stmt) path :rule :no-rule {:tag (first stmt)})]))

(defn- sub
  "Conditions of the sub-triple `{pre} stmt {post}` at child `k` of `path`."
  [rules ctx pre stmt post path k]
  (conditions rules (assoc ctx :pre pre :post post) stmt (conj path k)))

;; ----------------------------------------------------------- Rule premises
;;
;; What each rule PREMISES, as data and in order, so a reader (and a lockstep
;; parity check against another formalisation) sees the premises without
;; reading the rule bodies. This table is the shape the rules below state; the
;; `rule-premises-match-the-rules` test holds the two together.
;;
;; A premise map:
;;   :premise     the condition's name (the condition-id suffix). A `:sub`
;;                premise is named after its sub-triple, counting the rule's
;;                sub-triples in the order it states them: `:sub-1`/`:sub-2` on
;;                `:seq`, `:branch-1`/`:branch-2` on `:case`, `:inv` then `:dec`
;;                on `:loop`, `:sub` on `:weaken` and `:strengthen`
;;   :position    on a `:sub` premise, and only on one: the child index -- or
;;                `:inv`/`:dec` -- the rule recurses into; every case branch
;;                has its own row
;;   :relation    `:implies`  one implication condition
;;                `:sub`      a sub-triple `{pre} child {post}` the rule recurses on
;;   :antecedent  the parts conjoined on the left (`:P`, `:G`, `:I`, `:V-equals-v0`, ...)
;;   :consequent  the parts the implication yields (`:Q`, `:I`, ...)
;;   :note        a string: a free-text note on a row, `:implies` or `:sub`
;;                alike, and on no other field of it
;;
;; A premise is stated over `:P`, `:Q` and `:frame` (every rule), plus only the
;; parts it names. `:v0` is the variant snapshot of the loop at the node path.
;; `:hole` states nothing, so its entry is empty.

(def rule-premises
  "Rule tag -> the ordered premises the rule states, as data."
  {:hole []

   :skip
   [{:premise :skip :relation :implies :antecedent #{:P} :consequent #{:Q}}]

   :assign
   [{:premise :assign :relation :implies :antecedent #{:P}
     :consequent #{:Q}}]

   :seq
   [{:premise :sub-1 :position 1 :relation :sub
     :antecedent #{:P} :consequent #{:M}}
    {:premise :sub-2 :position 3 :relation :sub
     :antecedent #{:M} :consequent #{:Q}}]

   :case
   [{:premise :coverage :relation :implies :antecedent #{:P}
     :consequent #{:guard-disjunction}}
    {:premise :branch-1 :position 1 :relation :sub
     :antecedent #{:P :G} :consequent #{:Q}}
    {:premise :branch-2 :position 2 :relation :sub
     :antecedent #{:P :G} :consequent #{:Q}}]

   :loop
   [{:premise :init :relation :implies :antecedent #{:P} :consequent #{:I}}
    {:premise :exit :relation :implies :antecedent #{:I :not-G} :consequent #{:Q}}
    {:premise :bound :relation :implies :antecedent #{:I :G}
     :consequent #{:variant-non-negative}}
    {:premise :inv :position :inv :relation :sub
     :antecedent #{:I :G} :consequent #{:I}}
    {:premise :dec :position :dec :relation :sub
     :antecedent #{:I :G :V-equals-v0} :consequent #{:variant-below-v0}}]

   :call
   [{:premise :pre :relation :implies :antecedent #{:P}
     :consequent #{:op-pre}}
    {:premise :post :relation :implies :antecedent #{:P :op-post}
     :note "P on the OLD state, before the call" :consequent #{:Q}}]

   :weaken
   [{:premise :weaken :relation :implies :antecedent #{:P} :consequent #{:P'}}
    {:premise :sub :position 2 :relation :sub
     :antecedent #{:P'} :consequent #{:Q}}]

   :strengthen
   [{:premise :strengthen :relation :implies :antecedent #{:Q'} :consequent #{:Q}}
    {:premise :sub :position 2 :relation :sub
     :antecedent #{:P} :consequent #{:Q'}}]})

;; ------------------------------------------------------------------ rules

(defn hole-rule
  "A hole states nothing yet; `holes` and `complete?` report it."
  [_ _ _ _]
  [])

(defn skip-rule
  "{P} skip {Q} when P implies Q."
  [_ {:keys [pre post]} _ path]
  [(condition :skip path :skip (implies pre post))])

(defn- frame-refusals
  [rule path frame assigned]
  (let [outside (remove (set frame) assigned)]
    (when (seq outside)
      [(refusal rule path :frame :outside-frame {:vars (set outside)})])))

(defn assign-rule
  "{P} x := E {Q} when P implies Q[x := E], all bindings at once. Assigning a
   variable outside the frame is refused."
  [_ {:keys [pre post frame]} [_ bindings] path]
  (into [(condition :assign path :assign (implies pre (subst post bindings)))]
        (frame-refusals :assign path frame (keys bindings))))

(defn seq-rule
  "{P} S1; S2 {Q} when {P} S1 {M} and {M} S2 {Q}."
  [rules {:keys [pre post] :as ctx} [_ s1 mid s2] path]
  (into (sub rules ctx pre s1 mid path 1)
        (sub rules ctx mid s2 post path 3)))

(defn case-rule
  "{P} case Gi -> Si {Q} when P implies some Gi (coverage) and
   {P and Gi} Si {Q} for each branch."
  [rules {:keys [pre post] :as ctx} [_ & branches] path]
  (into [(condition :case path :coverage
                    (implies pre (apply disjunction (map first branches))))]
        (mapcat (fn [i [guard stmt]]
                  (sub rules ctx (conjunction pre guard) stmt post path (inc i)))
                (range) branches)))

(defn cond->case
  "The `:case` of a `cond`, from its ordered clause list `[[g1 s1] ... [gn sn]]`
   whose last guard may be `:else`. `cond` takes the FIRST true clause and
   `:case` accepts ANY true guard, so guard i becomes `gi and not g1 ... and
   not g(i-1)`, and `:else` becomes `not (g1 or ... or g(n-1))`. The guards
   are then disjoint, and the `:case` runs the branch the `cond` runs.

   With an `:else` the coverage condition of the result is a tautology (the
   guards cover every state), so it says nothing about P; it is still stated
   and holds. Without `:else` the result has no fall-through branch: where
   Clojure returns nil, the `:case` faults with :no-guard, and coverage is a
   real obligation on P. Refused as data `{:refine/refusal reason}`: an empty
   clause list (:empty-cond), an `:else` that is not last (:else-not-last)."
  [clauses]
  (let [guards (map first clauses)
        else-at (first (keep-indexed (fn [i g] (when (= :else g) i)) guards))]
    (cond
      (empty? clauses) {:refine/refusal :empty-cond}
      (and else-at (not= else-at (dec (count clauses)))) {:refine/refusal :else-not-last}
      :else
      (into [:case]
            (map-indexed
             (fn [i [g s]]
               (let [earlier (map (fn [e] [:not e]) (take i guards))]
                 [(if (= :else g)
                    [:not (apply disjunction (take i guards))]
                    (apply conjunction (concat earlier [g])))
                  s]))
             clauses)))))

(defn variant-var
  "The fresh variable that holds the variant's value before one iteration of
   the loop at `path`."
  [path]
  (keyword "refine" (str/join "." (concat ["v0" "s"] (map path-part path)))))

(defn loop-rule
  "{P} loop {Q} when P implies I; I and not G implies Q; {I and G} S {I};
   I and G implies V >= 0; and {I and G and V = v0} S {V < v0}.

   Limit (not a defect): a body that is a :seq or holds a nested loop cannot
   pass :dec. Its midpoint (or the inner invariant) is shared by the :inv and
   :dec copies and may not name the snapshot :refine/v0.<path>, so V < v0
   cannot cross it. Smallest example: guard x > 0, inv x >= 0, variant x,
   body [:seq [:skip] [:> x 0] [:assign {:x [:- x 1]}]] fails s.dec.3.assign
   at {:x 1 :refine/v0.s -2}, though no run breaks. Lifting it (the rule
   extends the midpoint with V < v0 itself) is a follow-up."
  [rules {:keys [pre post] :as ctx} [_ {:keys [guard inv variant body]}] path]
  (let [v0 (v (variant-var path))
        inside (conjunction inv guard)]
    (-> [(condition :loop path :init (implies pre inv))
         (condition :loop path :exit (implies (conjunction inv [:not guard]) post))
         (condition :loop path :bound (implies inside [:>= variant 0]))]
        (into (sub rules ctx inside body inv path :inv))
        (into (sub rules ctx (conjunction inside [:= variant v0]) body
                   [:< variant v0] path :dec)))))

(defn old-var
  "The name a contract's postcondition uses for the value of `x` before the call."
  [x]
  (keyword "old" (name x)))

(def reserved-namespaces
  "Variable namespaces that belong to the rules: `old` for values before a
   call, `refine` for variant snapshots. A user variable in either is refused."
  #{"old" "refine"})

(defn reserved?
  "True when `x` is a name the rules reserve for themselves."
  [x]
  (contains? reserved-namespaces (namespace x)))

(defn- reserved-in
  "The reserved variables `exprs` read."
  [exprs]
  (set (filter reserved? (mapcat expr/variables-in exprs))))

(defn- contract-reserved
  "Reserved names a contract may not use: any, except `:old/x` in its
   postcondition for `x` in its own frame, and the op's own result
   `:refine/ret` in its postcondition."
  [{:keys [params pre post frame effect] :as contract}]
  (let [olds (conj (set (map old-var frame)) ret-var)]
    (into (reserved-in (concat [pre] (map v (concat frame (keys effect))) (vals effect)
                               (vals (result-binding contract))))
          (concat (filter reserved? params) (remove olds (reserved-in [post]))))))

(defn- contract-state
  "State variables a contract names: its frame and every `x` its pre or post
   reads as `:old/x`."
  [{:keys [pre post frame]}]
  (into (set frame)
        (keep #(when (= "old" (namespace %)) (keyword (name %))))
        (concat (expr/variables-in pre) (expr/variables-in post))))

(defn- shadowed-params
  "Parameters of `contract` that meet state: the contract's own, or the
   caller's frame and the variables of the caller's P and Q."
  [{:keys [pre post frame]} contract]
  (let [state (into (contract-state contract)
                    (concat frame (expr/variables-in pre) (expr/variables-in post)))]
    (set (filter state (:params contract)))))

(defn- call-conditions
  "The :pre and :post conditions of a call. With `:into x` the call writes x
   as well as the op's frame: x is renamed to its old value with them, and
   the op's result `:refine/ret` in post(op) becomes x."
  [{:keys [pre post frame]} [_ _ args _ target] path contract]
  (let [writes (cond-> (set (:frame contract)) target (conj target))
        olds (into {} (map (fn [x] [x (v (old-var x))])) writes)
        actuals (into {} (map (fn [p] [p (get args p)])) (:params contract))
        before (into {} (map (fn [[p e]] [p (subst e olds)])) actuals)
        ;; post(op) reads the target as unchanged state (the target is outside
        ;; the op's frame), i.e. its value before the call: old/target.
        before (cond-> before target (assoc ret-var (v target) target (v (old-var target))))]
    (into [(condition :call path :pre (implies pre (subst (:pre contract) actuals)))
           (condition :call path :post
                      (implies (conjunction (subst pre olds) (subst (:post contract) before))
                               post))]
          (frame-refusals :call path frame writes))))

(defn- into-refusal
  "Why the result of `op` cannot go where `[:call op args :into x]` sends it."
  [op contract into]
  (let [names-ret? (contains? (set (expr/variables-in (:post contract))) ret-var)]
    (cond
      (and names-ret? (nil? into)) [:result-not-bound {:op op}]
      (nil? into) nil
      (contains? (set (:frame contract)) into) [:into-op-frame {:op op :var into}]
      ;; run binds x to :result: a post naming ret is no result to run.
      (empty? (result-binding contract)) [:op-has-no-result {:op op}])))

(defn- old-name-collision
  "`old-var` drops the namespace, so `:x` and `:a/x` both become `:old/x`. The
   call renames every variable it writes (the op's frame and the `:into`
   target) to its old name; two written variables that share one would collapse
   into one, and P on the old state would say something else. Refused, naming
   the variables that share an old name."
  [op contract target]
  (let [writes (cond-> (set (:frame contract)) target (conj target))
        clashing (set (mapcat val (filter #(< 1 (count (val %))) (group-by old-var writes))))]
    (when (seq clashing)
      [:old-name-collision {:op op :vars clashing}])))

(defn- call-refusal
  "Why `[:call op args]` or `[:call op args :into x]` cannot be stated, as
   `[reason details]`, or nil."
  [{:keys [contracts] :as ctx} op args & [into]]
  (let [contract (get contracts op)]
    (if (nil? contract)
      [:unknown-operation {:op op}]
      (let [reserved (contract-reserved contract)
            shadowed (shadowed-params ctx contract)
            missing (remove (set (keys args)) (:params contract))]
        (cond
          (seq reserved) [:reserved-name {:op op :vars reserved}]
          (seq shadowed) [:param-shadows-state {:op op :params shadowed}]
          (seq missing) [:missing-arguments {:op op :params (vec missing)}]
          :else (or (into-refusal op contract into)
                    (old-name-collision op contract into)))))))

(defn call-rule
  "{P} op(args) {Q} when P implies pre(op)[args], and P on the old state with
   post(op)[args] implies Q. Only the op's frame changes, so a variable outside
   it is the same name on both sides. Refused: an unknown op, a contract that
   writes a reserved name or whose parameters meet state, missing arguments,
   an op whose frame leaves the triple's frame.

   `[:call op args :into x]`: x := op(args). x is written with the op's frame,
   so P and the arguments see its old value, and post(op) speaks of the op's
   result as `:refine/ret`, substituted to x. x must be in the triple's frame
   (`:outside-frame`) and not in the op's (`:into-op-frame`); the frame rule
   for every other variable is unchanged. Refused as well: an op with no
   `:result` called with `:into` (`:op-has-no-result`, also when its post
   names `:refine/ret`: the run binds x to `:result`, so a post alone would
   be a claim no run can meet), and an op whose post names its result called
   without `:into`."
  [_ {:keys [contracts] :as ctx} [_ op args _ target :as stmt] path]
  (if-let [[reason details] (call-refusal ctx op args target)]
    [(refusal :call path :call reason details)]
    (call-conditions ctx stmt path (get contracts op))))

(defn weaken-rule
  "{P} S {Q} when P implies P' and {P'} S {Q}."
  [rules {:keys [pre post] :as ctx} [_ pre' stmt] path]
  (into [(condition :weaken path :weaken (implies pre pre'))]
        (sub rules ctx pre' stmt post path 2)))

(defn strengthen-rule
  "{P} S {Q} when {P} S {Q'} and Q' implies Q."
  [rules {:keys [pre post] :as ctx} [_ post' stmt] path]
  (into [(condition :strengthen path :strengthen (implies post' post))]
        (sub rules ctx pre stmt post' path 2)))

;; ------------------------------------------------------------ rule table

(def rules
  "Stmt tag -> rule function. A rule set is data: a wrong rule set is a map
   with one entry replaced."
  {:hole #'hole-rule
   :skip #'skip-rule
   :assign #'assign-rule
   :seq #'seq-rule
   :case #'case-rule
   :loop #'loop-rule
   :call #'call-rule
   :weaken #'weaken-rule
   :strengthen #'strengthen-rule})

;; ------------------------------------------------------- bounded checks

(defn states
  "Every map from `vars` to a value in `domain`."
  [vars domain]
  (reduce (fn [acc x] (for [s acc d domain] (assoc s x d))) [{}] (sort vars)))

(defn- holds? [expression state]
  (true? (expr/evaluate expression state)))

(defn counterexample
  "The first state over `domain` (all variables of `expression`) where
   `expression` does not hold, or nil."
  [expression domain]
  (first (remove #(holds? expression %) (states (expr/variables-in expression) domain))))

;; ------------------------------------------------------------------ holes

(def ^:private children
  "Stmt tag -> the child statements, each `[key stmt]`; the key is the
   child's position in the tree (`:body` for a loop body)."
  {:seq (fn [[_ s1 _ s2]] [[1 s1] [3 s2]])
   :case (fn [[_ & branches]] (map-indexed (fn [i [_ s]] [(inc i) s]) branches))
   :loop (fn [[_ {:keys [body]}]] [[:body body]])
   :weaken (fn [[_ _ s]] [[2 s]])
   :strengthen (fn [[_ _ s]] [[2 s]])})

(defn- stmt-holes [stmt path]
  (if (= :hole (first stmt))
    [{:hole (second stmt) :path path}]
    (mapcat (fn [[k s]] (stmt-holes s (conj path k)))
            ((get children (first stmt) (constantly [])) stmt))))

(defn holes
  "Every `[:hole id]` of `triple`'s statement, with its path, depth first."
  [triple]
  (vec (stmt-holes (:stmt triple) [])))

(defn children*
  "The child statements of `stmt`, in order."
  [stmt]
  (map second ((get children (first stmt) (constantly [])) stmt)))

(defn statements-with-paths
  "Every statement of `triple`, with its path, depth first: the statement
   itself at path []."
  [triple]
  (letfn [(walk [stmt path]
            (cons {:stmt stmt :path path}
                  (mapcat (fn [[k s]] (walk s (conj path k)))
                          ((get children (first stmt) (constantly [])) stmt))))]
    (vec (walk (:stmt triple) []))))

(declare stmt-expressions)

(defn variables
  "Every variable `triple` names anywhere: P, Q, the frame, `:result` and the
   statement's expressions."
  [{:keys [pre post frame stmt] :as triple}]
  (into (set frame) (mapcat expr/variables-in)
        (concat [pre post] (vals (result-binding triple)) (stmt-expressions stmt))))

(defn hole-free?
  "True when `triple`'s statement has no hole left; it may still be refused."
  [triple]
  (empty? (holes triple)))

(def ^:private expressions
  "Stmt tag -> the expressions the statement itself writes (an assignment
   target counts as `[:var x]`); children are walked through `children`."
  {:assign (fn [[_ bindings]] (concat (map v (keys bindings)) (vals bindings)))
   :seq (fn [[_ _ mid _]] [mid])
   :case (fn [[_ & branches]] (map first branches))
   :loop (fn [[_ {:keys [guard inv variant]}]] [guard inv variant])
   :call (fn [[_ _ args _ target]] (cond-> (vec (vals args)) target (conj (v target))))
   :weaken (fn [[_ p _]] [p])
   :strengthen (fn [[_ q _]] [q])})

(defn- stmt-expressions [stmt]
  (concat ((get expressions (first stmt) (constantly [])) stmt)
          (mapcat (comp stmt-expressions second)
                  ((get children (first stmt) (constantly [])) stmt))))

(defn reserved-names
  "The reserved variables a user wrote anywhere in `triple`. Q may name the
   result `:refine/ret` when the triple has a `:result`; nothing else may."
  [{:keys [pre post frame stmt] :as triple}]
  (let [result (result-binding triple)]
    (into (reserved-in (concat [pre] (map v frame) (stmt-expressions stmt) (vals result)))
          (remove (set (keys result)))
          (reserved-in [post]))))

(defn post-of
  "Q of `triple` as the rules see it: Q[ret := result] when the triple has a
   `:result`, Q otherwise."
  [{:keys [post] :as triple}]
  (subst post (result-binding triple)))

(defn side-conditions
  "Every side condition of `triple`, depth first, as `{:id :rule :path
   :expression}`; a condition that cannot be stated carries `:refusal`
   instead of `:expression`. A triple that writes a reserved name is one
   refusal, `:reserved-name`. `opts` may carry `:rules` (default `rules`)
   and `:contracts` (op -> Contract) for `[:call ...]`."
  ([triple] (side-conditions triple {}))
  ([{:keys [pre frame stmt] :as triple} {:keys [contracts] :as opts}]
   (if-let [names (not-empty (reserved-names triple))]
     [(refusal :triple [] :names :reserved-name {:vars names})]
     (conditions (get opts :rules rules)
                 {:pre pre :post (post-of triple) :frame (set frame) :contracts contracts}
                 stmt []))))

(defn complete?
  "True when `triple` has no hole and no refusal under `opts`, the options of
   `side-conditions`: every side condition is stated."
  ([triple] (complete? triple {}))
  ([triple opts]
   (and (hole-free? triple)
        (not-any? :refusal (side-conditions triple opts)))))

;; ------------------------------------------------------------ obligations

(defn- base-var
  "The program variable an auxiliary name stands for: `:old/x` is `x`."
  [x]
  (if (= "old" (namespace x)) (keyword (name x)) x))

(defn- binder-type
  "Type of `x`: a program variable's declared type, `:old/x` that of `x`, a
   variant snapshot `:int` (unbounded)."
  [vars x]
  (if (= "refine" (namespace x)) :int (get vars (base-var x))))

(defn- refused-obligation
  [{:keys [id rule path]} refusal]
  {:law id :kind :refinement :rule rule :path path
   :status :unsupported :reason (:reason refusal) :refusal refusal
   :binders {} :bounds {} :operators #{}})

(defn- canonical
  "`x` with every map and set sorted by printed form, so equal data prints
   equal."
  [x]
  (let [by-print #(compare (pr-str %1) (pr-str %2))]
    (cond (map? x) (into (sorted-map-by by-print) (map (fn [[k v]] [k (canonical v)])) x)
          (set? x) (into (sorted-set-by by-print) (map canonical) x)
          (sequential? x) (mapv canonical x)
          :else x)))

(defn- decision-prefix
  "`refine_<12 hex>`: the head of the SHA-256 of the canonical printed form of
   `triple` together with the `domain` it is stated over (types, vars,
   contracts, rules). Two decisions that differ in any of them name their
   side conditions differently, so one kernel theorem name never stands for
   two statements. nil on ClojureScript, which proves nothing."
  [domain triple]
  #?(:clj (let [text (pr-str (canonical {:triple triple
                                          :domain (select-keys domain [:types :vars
                                                                       :contracts :rules])}))
                digest (.digest (java.security.MessageDigest/getInstance "SHA-256")
                                (.getBytes ^String text "UTF-8"))]
            (str "refine_" (subs (apply str (map #(format "%02x" (bit-and % 0xff)) digest))
                                 0 12)))
     :cljs nil))

(defn- theorem-name
  "The kernel theorem name of side condition `id` under `prefix`:
   `refine_<hash>_s_1_assign` for `:refine/s.1.assign`; nil without a
   prefix."
  [prefix id]
  (when prefix
    (symbol (str prefix "_" (str/replace (name id) #"[^A-Za-z0-9]" "_")))))

(defn- stated-obligation
  [{:keys [types vars]} {:keys [id rule path expression]}]
  (let [names (expr/variables-in expression)
        binders (into {} (map (fn [x] [x (binder-type vars x)])) names)
        untyped (sort (keep (fn [[x t]] (when (nil? t) x)) binders))
        paths (mapv vector (sort names))
        encodings (bounds/encodings types binders paths)]
    (if (seq untyped)
      (refused-obligation {:id id :rule rule :path path}
                          {:reason :untyped-variables :vars (vec untyped)})
      ;; Outside the Ansatz subset the obligation is still stated, in the
      ;; shape `hive-domain.proof/obligation` gives a law refused there: its
      ;; binders and expression, `:unsupported`, and the refusal
      ;; `expr/ansatz-refusal` found, so `proof/attempt` reports why.
      (let [refusal (or (expr/ansatz-refusal expression)
                        (bounds/type-refusal types binders encodings (expr/read-paths expression)))]
        (cond-> {:law id :kind :refinement :rule rule :path path
                 :status (if refusal :unsupported :ready-to-lower)
                 :binders binders
                 :bounds (bounds/of-paths types binders paths)
                 :operators (expr/operators-in expression)
                 :expression expression}
          (seq encodings) (assoc :encodings encodings)
          refusal (assoc :reason :outside-the-ansatz-subset :refusal refusal))))))

(defn called-ops
  "The operations `triple` calls, sorted."
  [triple]
  (into (sorted-set)
        (keep (fn [{:keys [stmt]}] (when (= :call (first stmt)) (second stmt))))
        (statements-with-paths triple)))

(defn- id-part
  "`s` with `_` written `__` and `.` written `_d`, so the result has no `.`
   and reads back to exactly one `s`."
  [s]
  (-> s (str/replace "_" "__") (str/replace "." "_d")))

(defn op-condition-id
  "The id of the effect condition of operation `op`: `:user/twice` is
   `:refine/op.user.twice.effect`. Injective: the namespace and the name are
   each escaped by `id-part` and joined by one `.`, so `:a.b/c`
   (`op.a_db.c.effect`) and `:a/b.c` (`op.a.b_dc.effect`) differ. An op with
   no `.` or `_` in its namespace or name keeps the id it had before."
  [op]
  (keyword "refine" (str "op." (str/join "." (map id-part (keep identity [(namespace op) (name op)])))
                         ".effect")))

(defn effect-condition
  "The side condition that the contract of `op` implements its own
   postcondition: `pre(op)` implies `post(op)` with every effect write, the
   result (`:refine/ret`) and every old value `:old/x` (as x, the state
   before the call) substituted at once. The code a call lowers to performs
   exactly those writes."
  [op {:keys [pre post frame effect] :as contract}]
  (let [olds (into {} (map (fn [x] [(old-var x) [:var x]])) frame)]
    {:id (op-condition-id op) :rule :contract :path [:op op]
     :expression [:implies pre (subst post (merge olds effect (result-binding contract)))]}))

(defn all-conditions
  "Every side condition of `triple` under `opts`: the rules' conditions, then
   one effect condition per operation it calls whose contract `opts` carries."
  [triple {:keys [contracts] :as opts}]
  (into (vec (side-conditions triple opts))
        (keep (fn [op] (when-let [c (get contracts op)] (effect-condition op c))))
        (called-ops triple)))

(defn- obligations-of
  "The side conditions `conditions` of `triple` as proof obligations, by id,
   in the shape of `hive-domain.proof/obligations`."
  [domain triple conditions]
  (let [prefix (decision-prefix domain triple)]
    (into {}
          (map (fn [c]
                 (let [named (theorem-name prefix (:id c))]
                   [(:id c) (cond-> (if (:refusal c)
                                      (refused-obligation c (:refusal c))
                                      (stated-obligation domain c))
                              named (assoc :theorem-name named))])))
          conditions)))

(defn obligations
  "The side conditions of `triple` as proof obligations, by id, in the shape
   of `hive-domain.proof/obligations`, so `proof/attempt` takes them as they
   are. `domain` is `{:types :vars}`: `:types` the normalized type table of a
   DomainSpec, `:vars` program variable -> type id; it may also carry
   `:contracts` and `:rules`. A side condition that cannot be stated, reads
   an untyped variable, or leaves the Ansatz subset is `:unsupported` with
   its reason, never approximated.

   These are the RULES' side conditions only. `all-obligations` adds the
   contract effect condition of every operation the tree calls, which is
   what `defrefined` also checks."
  [domain triple]
  (obligations-of domain triple
                  (side-conditions triple (select-keys domain [:contracts :rules]))))

(defn all-obligations
  "Every side condition `defrefined` requires of `triple`, by id, in the
   shape of `hive-domain.proof/obligations`: the rules' conditions and, for
   every operation the tree calls whose contract `domain` carries, the
   contract effect condition `:refine/op.<op>.effect` (rule `:contract`).
   `domain` is the argument of `obligations`."
  [domain triple]
  (obligations-of domain triple
                  (all-conditions triple (select-keys domain [:contracts :rules]))))

;; ------------------------------------------------------------ interpreter

(defn fault
  "The fault a run ended in, or nil when it ended in a state."
  [outcome]
  (:refine/fault outcome))

(declare run)

(defn- unbound-fault
  "The fault of reading, from `state`, a variable of `exprs` it does not
   declare, or nil."
  [state exprs]
  (when-let [xs (not-empty (set (remove #(contains? state %) (mapcat expr/variables-in exprs))))]
    {:refine/fault :unbound-variable :vars xs}))

(defn- assign-all [state bindings]
  (or (unbound-fault state (vals bindings))
      (into state (map (fn [[x e]] [x (expr/evaluate e state)])) bindings)))

(defn- run-case [opts [_ & branches] state]
  (if-let [[guard s] (first branches)]
    (or (unbound-fault state [guard])
        (if (holds? guard state)
          (run s state opts)
          (run-case opts (into [:case] (rest branches)) state)))
    {:refine/fault :no-guard}))

(defn- run-loop [opts [_ {:keys [guard body]}] state]
  (loop [state state fuel (:fuel opts 64)]
    (cond
      (fault state) state
      (unbound-fault state [guard]) (unbound-fault state [guard])
      (not (holds? guard state)) state
      (zero? fuel) {:refine/fault :out-of-fuel}
      :else (recur (run body state opts) (dec fuel)))))

(defn- run-call
  "The contract's effect, and with `:into x` its `:result` bound to x, all
   read in the state before the call."
  [{:keys [contracts]} [_ op args _ target] state]
  (or (unbound-fault state (vals args))
      (let [{:keys [pre effect] :as contract} (get contracts op)
            [result] (vals (result-binding contract))
            args (into {} (map (fn [[p e]] [p [:literal (expr/evaluate e state)]])) args)
            pre (subst pre args)
            writes (cond-> effect target (assoc target result))]
        (cond
          (unbound-fault state [pre]) (unbound-fault state [pre])
          (not (holds? pre state)) {:refine/fault :call-pre}
          (and target (empty? (result-binding contract))) {:refine/fault :no-result}
          :else (assign-all state (into {} (map (fn [[x e]] [x (subst e args)])) writes))))))

(def ^:private runners
  {:hole (fn [_ _ _] {:refine/fault :hole})
   :skip (fn [_ _ state] state)
   :assign (fn [_ [_ bindings] state] (assign-all state bindings))
   :seq (fn [opts [_ s1 _ s2] state]
          (let [mid (run s1 state opts)] (if (fault mid) mid (run s2 mid opts))))
   :case run-case
   :loop run-loop
   :call run-call
   :weaken (fn [opts [_ _ s] state] (run s state opts))
   :strengthen (fn [opts [_ _ s] state] (run s state opts))})

(defn run
  "Interpret `stmt` from `state`, for the soundness tests only: the final
   state, or `{:refine/fault reason}` (no guard of a case holds, a call whose
   precondition fails, a hole, a loop past `:fuel` iterations). `opts` carries
   `:contracts` (their `:effect`) and `:fuel` (default 64)."
  ([stmt state] (run stmt state {}))
  ([stmt state opts]
   ((get runners (first stmt)) opts stmt state)))
