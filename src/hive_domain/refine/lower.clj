(ns hive-domain.refine.lower
  "Lower a COMPLETE refinement tree to Clojure, and stamp its side conditions
   in the evidence bundle.

   `defrefined` is the lowering partner of `defmachine` and `defproven`: the
   generated function body IS the tree, as a machine's body is its Expr. The
   tree is data from `hive-domain.examples.refine`; each statement lowers to
   the Clojure form that runs it, and the function returns the triple's
   `:result` expression, read in the final state, in the reserved result
   variable `:refine/ret`.

   Expansion REFUSES, with a typed `:refine-lower/*` reason in the ex-data,
   instead of emitting code that quietly does not meet its contract:

     :hole                    the tree still has a `[:hole id]`, named with its
                              path; nothing can be lowered under a hole
     :invalid-name            the function name is not a usable simple symbol
     :refused-condition       a side condition cannot be stated at all
                              (`:reserved-name`, `:outside-frame`, ...)
     :refuted                 a side condition does not hold on the bounded
                              domain; the obligation id and the first
                              counterexample are named
     :obligation-below-stamp  an obligation's stamp in the bundle is below the
                              stamp the tree requires (`:require-stamp`,
                              default `:tested`), or the bundle is missing, or
                              it claims a status its data lacks
     :stamps-stale            the bundle was written for another spec hash, or
                              a certificate of it does not state what the tree,
                              its contracts and `:vars` give
                              (`hive-domain.refine.certified`): the `:problem`
                              and the `:obligation` are named, and every stamp
                              is `:stale`
     :vars-required           a bundle without `:vars`, the types it is checked
                              against
     :vars-refused            `:vars` cannot be the typing of the tree
                              (`hive-domain.refine.vars`), or `:values` has a
                              value outside it
     :loop-body-seq           limit: a loop body that is a `:seq` cannot pass
                              its `:dec` premise (rule 9 of the loop
                              contract)
     :nested-loop             limit: a nested loop cannot pass its `:dec`
                              premise, for the same reason
     :effect-outside-frame    a call whose operation contract has an `:effect`
                              on a variable outside its own `:frame`; the
                              operation, the variables and the call's path
                              are named
     :unknown-implementation  a call with `:into` whose operation has no
                              function: neither the contract's `:impl` nor the
                              op's simple name resolves to a var; or two ops
                              that differ only in the namespace resolve to one
     :domain-inadequate       the bounded `:values` domain cannot carry the
                              check: a variable of a side condition has no
                              values or fewer than `:min-values` (default 2),
                              or an integer literal a variable is compared
                              with is not among that variable's values. The
                              check is NECESSARY, NOT SUFFICIENT: a domain it
                              accepts can still miss a boundary (a literal
                              inside arithmetic, or one a substitution moves
                              onto another variable), so a lowered tree is
                              checked on its domain, never guaranteed
     :rules-unproven          `:require-stamp :proven` while the refinement
                              rules are not proven: no `:rules-proof` whose
                              certificate is `rules-certificate` (hive-ansatz
                              0.1.6) with its file on the classpath, or a
                              custom `:rules`
     :namespaced-argument     a variable the function would take as an argument
                              has a namespace, which a Clojure parameter
                              cannot have; the variables are named
     :read-before-write       a variable the tree writes can be read before it
                              is written (`hive-domain.refine.assigned`); the
                              variables and the paths of the reads are named

   A call lowers to the contract it was checked against: every write of the
   contract's `:effect` is applied, read in the state before the call, and
   with `:into x` the op's function supplies the result bound to x, its
   arguments passed in the contract's `:params` order. Each called operation
   adds the side condition `:refine/op.<op>.effect` (rule `:contract`): its
   precondition implies its postcondition with the effect and the result
   substituted, so the writes the code performs are the ones the call rule
   assumed.

   Limit, stated plainly: the stamps this layer writes are evidence, not proof.
   The stamp of a bounded check is the bundle's EXISTING status and never
   `:proven` unless the bundle carries a kernel certificate for that
   obligation. Every stamp also names what its rules are: `:rules :evidence`
   (the rules are checked by the bounded kill matrix, not proven);
   `:rules :claimed` when the `:rules-proof` names hive-ansatz's rules
   certificate (`rules-certificate`) for the current rule table but the
   certificate file is not on the classpath, so its bytes were not hashed;
   `:rules :proof` only when they were and match. A changed tree, or a
   changed contract of an operation it calls, makes every stamp of the
   previous tree `:stale`, which is a downgrade in currency and never an
   upgrade in status. The function behind an `:into` result is trusted to
   return its contract's `:result`: the op's effect stamp says
   `:evidence \"contract checked, implementation trusted\"` and names the
   function under `:trusted-impls`."
  (:refer-clojure :exclude [compile])
  (:require [clojure.java.io :as io]
            [hive-domain.bootstrap.decisions :as decisions]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.examples.refine :as refine]
            [hive-domain.expr :as expr]
            [malli.core :as m]
            [hive-domain.expr.collection :as collection]
            [hive-domain.lower.version :as version]
            [hive-domain.refine.assigned :as assigned]
            [hive-domain.expr.clojure :as clojure-form]
            [hive-domain.check-machine :as check-machine]
            [hive-domain.refine.certified :as certified]
            [hive-domain.refine.vars :as typing]
            [hive-domain.refine.theorem-names :as theorem-names]
            [hive-domain.refine.inside :as inside])
  (:import (java.security MessageDigest)))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; ------------------------------------------------------------------- schema

(def refusal-reasons
  "Every reason an expansion may refuse with."
  #{:hole :invalid-name :refused-condition :refuted :stamps-stale
    :obligation-below-stamp :loop-body-seq :nested-loop :effect-outside-frame
    :unknown-implementation :domain-inadequate :rules-unproven
    :namespaced-argument :read-before-write :vars-required :vars-refused})

(def ret-var
  "The reserved result variable the generated function returns."
  refine/ret-var)

(def stamp-levels
  "The stamp ladder, weakest first. A bounded check reaches `:tested`."
  [:unproven :tested :model-checked :proven])

(def rank
  "Rank of a stamp level; an unknown level ranks below `:unproven`."
  (into {} (map-indexed (fn [i level] [level i])) stamp-levels))

(def required-stamp
  "The default stamp every side condition must carry to be lowered: a bounded
   check is what this layer can actually produce."
  :tested)

(def Stamp
  [:map {:closed true}
   [:obligation :qualified-keyword]
   [:rule :keyword]
   [:path [:vector [:or :int :keyword]]]
   [:name :string]
   [:status [:enum :proven :model-checked :tested :unproven :stale]]
   [:was {:optional true} [:enum :proven :model-checked :tested :unproven]]
   [:spec-hash [:re #"sha256:[0-9a-f]{64}"]]
   [:tree-hash [:re #"sha256:[0-9a-f]{64}"]]
   [:rules [:enum :evidence :claimed :proof]]
   [:vars {:optional true} [:map-of :keyword :any]]
   [:evidence {:optional true} :string]
   [:trusted-impls {:optional true} [:vector :qualified-symbol]]
   [:certificate {:optional true} :map]])

(def min-values
  "The fewest values a variable of a side condition may range over on the
   bounded domain, unless `:min-values` says otherwise."
  2)

(def Stamps [:map-of :qualified-keyword Stamp])

;; ---------------------------------------------------------------- refusals

(defn- refuse!
  "Throw the typed refusal `reason`. The keyword is namespaced
   `refine-lower/`, so a caller matches on it and never reads prose."
  [reason message data]
  (throw (ex-info message
                  (assoc data :error ::refusal :reason (keyword "refine-lower" (name reason))))))

;; ---------------------------------------------------------------- lowering
;;
;; The generated function takes the variables the tree reads as arguments and
;; threads ONE state map through the statement; the result, and the guard of a
;; loop, are read out of that map. A write rebinds a key of it. This is what
;; makes recur legal inside a loop (Clojure requires the recur target's
;; bindings to be re-supplied) and what keeps a variable the tree only reads (a
;; parameter of the domain) from needing to be a frame variable.

(declare walk-expr* walk-expr)

(def ^:private emit-symbols
  "What the defrefined fragment calls for an operator it applies directly."
  (dissoc clojure-form/operators :quot :mod))

(defn- operator-form
  "An application of a plain Clojure operator, or a named refusal."
  [emit [op & args]]
  (if-let [f (get emit-symbols op)]
    (cons f (mapv emit (range) args))
    (refuse! :refused-condition
             (str "Operator " op " is outside the defrefined fragment")
             {:operator op})))

(declare walk-expr*)

(defn- quantifier-form [scope binders path expression]
  (when (collection/binder-refusal (second expression) expr/operators)
    (refuse! :refused-condition "Malformed binder" {:binder (second expression)}))
  (collection/quantifier-form expression binders path (partial walk-expr* scope)))

(defn- walk-expr*
  "Emit `expression` in `scope`: `:state`, the symbol of the state map, and
   `:booleans`, the variables of it that hold true or false. A quantifier
   local is read before the state."
  [{:keys [state booleans] :as scope} binders path expression]
  (if-not (vector? expression)
    (collection/literal-form expression)
    (let [[op value] expression
          sub #(walk-expr* scope binders (conj path %1) %2)]
      (case op
        :literal (collection/literal-form value)
        :var (or (get binders value) (list (keyword value) state))
        (:every :some) (quantifier-form scope binders path expression)
        (:and :or) (clojure-form/fold-form expression (reduce disj booleans (keys binders)) sub)
        (:count :nth :in :implies) (collection/operator-form expression sub)
        (operator-form sub expression)))))

(defn- walk-expr
  "`expression` as a Clojure form, reading variables out of `state`.
   `booleans` names those that hold true or false and never nil."
  ([state expression] (walk-expr state #{} expression))
  ([state booleans expression]
   (walk-expr* {:state state :booleans booleans} {} [] expression)))

(defn- read-form
  "`expression` as a Clojure form over the state map, under the `:booleans` of
   `env`."
  [{:keys [booleans]} state expression]
  (walk-expr state booleans expression))

(declare stmt-form)

(defn- assign-form
  "An assignment to a new state map, every right side read from the map BEFORE
   the assignment, because the bindings are simultaneous."
  [env state [_ bindings]]
  (list* `assoc state
         (mapcat (fn [x] [x (read-form env state (get bindings x))]) (sort (keys bindings)))))

(defn- seq-form
  "Two statements in order; the midpoint is proof data, not code. The first
   statement yields a STATE (a call with no `:into` included), which the
   second consumes."
  [env state [_ s1 _ s2]]
  (let [mid (gensym "mid")]
    (list `let [mid (stmt-form env state s1)] (stmt-form env mid s2))))

(defn- case-form
  "A `cond` with NO `:else`: a state in which no guard holds is a fault of the
   triple, not a silent nil."
  [env state [_ & branches]]
  (list* `cond
         (mapcat (fn [[guard stmt]] [(read-form env state guard) (stmt-form env state stmt)])
                 branches)))

(defn- loop-form
  "A `loop` over the state map: run the body while the guard holds, yield the
   final state. The invariant and variant are proof data, not code."
  [env state [_ {:keys [guard body]}]]
  (list `loop [state state]
        (list 'if (read-form env state guard)
              (list 'recur (stmt-form env state body)) state)))

(defn- effect-bindings
  "The `:effect` of `contract` for a call with actual arguments `args`, as a
   sorted map `x -> Expr`: every parameter is replaced by its actual argument,
   so each Expr reads the state before the call."
  [contract args]
  (let [actuals (into {} (map (fn [p] [p (get args p)])) (:params contract))]
    (into (sorted-map)
          (map (fn [[x e]] [x (refine/subst e actuals)]))
          (:effect contract))))

(defn- call-form
  "A call of the op as its contract states it. A call yields a STATE whatever
   it does, so every consumer of a statement (`seq`, `loop`, the whole body)
   keeps consuming one. Every write of the contract's `:effect` is assoc'd,
   each read in the state before the call; with `:into x` the op's function
   (`impls`, a qualified symbol) is applied to the arguments in the
   contract's `:params` order, read in that same state, and its result is
   assoc'd to x."
  [{:keys [contracts impls] :as env} state [_ op args _ target]]
  (let [contract (get contracts op)
        writes (effect-bindings contract args)
        after (if (seq writes)
                (list* `assoc state
                       (mapcat (fn [[x e]] [x (read-form env state e)]) writes))
                state)]
    (if target
      (let [result (gensym "result")]
        (list `let
              [result (list* (get impls op)
                             (map (fn [p] (read-form env state (get args p)))
                                  (:params contract)))]
              (list `assoc after target result)))
      after)))

(defn- stmt-form
  "The Clojure form of `stmt` over `state`; `env` carries the `:contracts`
   and the `:impls` (op -> qualified symbol) a call lowers through, and the
   `:booleans`, the variables that hold true or false throughout."
  [env state stmt]
  (case (first stmt)
    :skip state
    :assign (assign-form env state stmt)
    :seq (seq-form env state stmt)
    :case (case-form env state stmt)
    :loop (loop-form env state stmt)
    :call (call-form env state stmt)
    :weaken (stmt-form env state (nth stmt 2))
    :strengthen (stmt-form env state (nth stmt 2))
    (refuse! :hole "a hole cannot be lowered" {:hole (second stmt)})))


;; ----------------------------------------------------------------- stamps

(defn- condition-name
  "The readable tail of an obligation id, without its namespace:
   `:refine/s.3.dec.assign` is `s.3.dec.assign`."
  [id]
  (name id))

(defn- status-of
  "The status the bundle's OWN data supports for `condition`, or `:unproven`.
   A bounded check is `:tested`; `:model-checked` needs the claim; `:proven`
   needs the claim AND a certificate. Anything else falls to what
   evidence/audit supports, never to the bare claim."
  [bundle {:keys [id]}]
  (let [claim (get-in bundle [:laws id :status])
        supported (some #(when (= [:laws id] (:path %)) (:supported %))
                        (evidence/audit bundle))]
    (cond
      (nil? claim) :unproven
      (and (= :proven claim) (contains? (:certificates bundle) id)) :proven
      (= :model-checked claim) :model-checked
      (= :tested claim) :tested
      :else (or supported :unproven))))

(defn- spec-hash
  "The hash of the normalized domain, which is a bundle's `:spec-hash`."
  [domain-spec]
  (evidence/spec-hash (domain/normalize domain-spec)))

(defn- stamp-of
  "The stamp of one condition at `hash`. No bundle leaves it `:unproven`; a
   bundle that is not current makes every stamp `:stale`. Every stamp keeps
   the status its bundle supports as `:was`, stale or not, and names what
   its rules are (`rules`, `:evidence` or `:proof`)."
  [bundle condition hash current? rules]
  (let [recorded (if bundle (status-of bundle condition) :unproven)
        status (cond (nil? bundle) :unproven
                     current? recorded
                     :else :stale)]
    (cond-> {:obligation (:id condition) :rule (:rule condition)
             :path (:path condition) :name (condition-name (:id condition))
             :status status :spec-hash hash :was recorded :rules rules}
      (and (= :proven status) (contains? (:certificates bundle) (:id condition)))
      (assoc :certificate (get-in bundle [:certificates (:id condition)])))))

(def called-ops
  "The operations `triple` calls, sorted; `hive-domain.examples.refine/called-ops`."
  refine/called-ops)

(defn- tree-hash
  "SHA-256 of `triple`'s canonical printed form, together with the contracts
   of the operations it calls when it calls any. A changed tree, or a changed
   contract of a called operation, changes it and makes every stamp recorded
   under the old one `:stale`."
  [triple contracts]
  (let [ops (called-ops triple)]
    (evidence/sha256 (evidence/canonical-form
                      (if (seq ops)
                        {:triple triple :contracts (select-keys contracts ops)}
                        triple)))))

(def op-condition-id
  "Effect condition id of `op`; `hive-domain.examples.refine/op-condition-id`."
  refine/op-condition-id)

(def effect-condition
  "Effect condition of `op` under its contract;
   `hive-domain.examples.refine/effect-condition`."
  refine/effect-condition)

(def all-conditions
  "Every side condition of `triple` under `opts`: the rules' conditions and
   the effect condition of each called op whose contract `opts` carries;
   `hive-domain.examples.refine/all-conditions`."
  refine/all-conditions)

(defn- contract-evidence
  "What the effect stamp of a called op says beyond its status: the effect
   condition checks the contract, and with `:into` the op's function (`impl`,
   a qualified symbol) supplies the result unchecked."
  [impl]
  (if impl
    {:evidence "contract checked, implementation trusted" :trusted-impls [impl]}
    {:evidence "contract checked"}))

(defn- stamps-for
  "Obligation id -> stamp, sorted, each bound to `triple`'s own tree hash and
   stated under the expansion's `opts`, so a call tree is stamped by the
   conditions the checking states. A stamp names the `:vars` it was made under.
   The effect stamp of an op whose function `impls` names (op -> qualified
   symbol) names that function as trusted."
  [triple {:keys [contracts vars] :as opts} bundle hash current? rules impls]
  (let [th (tree-hash triple contracts)]
    (into (sorted-map)
          (map (fn [c]
                 [(:id c) (cond-> (assoc (stamp-of bundle c hash current? rules) :tree-hash th)
                            vars (assoc :vars vars)
                            (= :contract (:rule c))
                            (merge (contract-evidence (get impls (second (:path c))))))]))
          (all-conditions triple opts))))
;; ------------------------------------------------------------ the checking

(defn- stated!
  "`stated`, or a refusal naming the first of them that cannot be stated."
  [stated]
  (when-let [{:keys [path refusal]} (first (filter :refusal stated))]
    (refuse! :refused-condition
             (str "Side condition at " (pr-str path) " cannot be stated: "
                  (:reason refusal))
             {:path path :refusal refusal}))
  stated)

(defn- conditions
  "The stated side conditions of `triple`, or a refusal: a hole and a refused
   condition both refuse, named."
  [triple opts]
  (when-let [holes (not-empty (refine/holes triple))]
    (let [{:keys [hole path]} (first holes)]
      (refuse! :hole (str "Refinement tree has a hole: " hole " at " (pr-str path))
               {:hole hole :path path})))
  (stated! (refine/side-conditions triple opts)))

(defn- unwrapped
  "`stmt` with every `:weaken` and `:strengthen` wrapper removed. The wrapper's
   own expression is proof data and changes neither the body's tag nor its
   shape, so a limit must not be escaped by adding one."
  [stmt]
  (if (#{:weaken :strengthen} (first stmt)) (recur (nth stmt 2)) stmt))

(defn- seq-under?
  "True when `stmt` is a `:seq`, possibly under `:weaken`/`:strengthen`
   wrappers. The wrapper does not change the body, so it may not hide it."
  [stmt]
  (let [bare (unwrapped stmt)]
    (or (= :seq (first bare))
        (boolean (some seq-under? (refine/children* bare))))))

(defn- limits!
  "Refuse the two limits of the layer (contract amendment rule 9): a loop with
   a `:seq` body anywhere under it, and a nested loop. Either cannot pass its
   `:dec` premise, because the shared midpoint may not name the variant
   snapshot. Both are named by path.

   The seq limit is stated as a `:seq` body anywhere under a loop: the
   wrappers `:weaken` and `:strengthen` are transparent to it, and so is a
   `:seq` nested in a `:seq` branch."
  [triple]
  (doseq [{:keys [stmt path]} (refine/statements-with-paths triple)]
    (when (= :loop (first stmt))
      (let [body (get-in stmt [1 :body])]
        (when (seq-under? body)
          (refuse! :loop-body-seq
                   (str "A loop body that is a :seq cannot pass its :dec premise at "
                        (pr-str path) "; use a single statement or a call")
                   {:path path}))
        (when (some #(= :loop (first (:stmt %)))
                    (refine/statements-with-paths {:stmt body}))
          (refuse! :nested-loop
                   (str "A nested loop cannot pass its :dec premise at "
                        (pr-str (conj path :body)))
                   {:path (conj path :body)}))))))

(defn- values-for
  "Var -> the values it ranges over; `values` is a map (var -> coll) or a fn of
   one var. A variable with no values refuses `:domain-inadequate`."
  [values]
  (fn [x]
    (or (seq (values x))
        (refuse! :domain-inadequate (str "No values for " x " on the bounded domain")
                 {:variable x :problem :no-values}))))

(defn- states-over [vars dom]
  (reduce (fn [acc x] (for [s acc d (dom x)] (assoc s x d))) [{}] (sort vars)))

(defn- counterexample
  "The first state over `dom` where `expression` fails, or nil."
  [expression dom]
  (first (remove #(true? (expr/evaluate expression %))
                 (states-over (expr/variables-in expression) dom))))

(defn- refuted!
  "Refuse the first side condition that does not hold, with its obligation and
   the counterexample state. `opts` are the expansion's condition options, so a
   call's conditions are stated exactly as the checking states them and keep
   their expressions."
  [triple values opts]
  (let [dom (values-for values)
        failed (some (fn [{:keys [id expression]}]
                       (when-let [state (counterexample expression dom)]
                         {:obligation id :counterexample state}))
                     (all-conditions triple opts))]
    (when failed
      (refuse! :refuted
               (str "Obligation " (:obligation failed)
                    " does not hold on the bounded domain; counterexample "
                    (pr-str (:counterexample failed)))
               failed))))

(def ^:private comparisons #{:= :not= :< :<= :> :>=})

(defn- int-literal
  "The integer `e` stands for, raw or as `[:literal k]`, or nil."
  [e]
  (cond (int? e) e
        (and (vector? e) (= :literal (first e)) (int? (second e))) (second e)))

(defn- free-comparisons
  "Walk the tree and contracts without treating literal data as syntax or
   demanding an independent domain for a locally bound variable."
  [bound x]
  (when (coll? x)
    (let [op (when (vector? x) (first x))]
      (cond
        (= :literal op) nil
        (collection/quantifier? op)
        (concat (mapcat #(free-comparisons bound %) (rest (second x)))
                (free-comparisons (conj bound (collection/bound-name x)) (nth x 2)))
        (comparisons op) (cons [bound x] (mapcat #(free-comparisons bound %) (rest x)))
        :else (mapcat #(free-comparisons bound %) (if (map? x) (vals x) x))))))

(defn- compared-literals
  "Free variable/integer boundary pairs, including pre-substitution sites."
  [data]
  (distinct
   (for [[bound e] (free-comparisons #{} data)
         :when (= 3 (count e))
         :let [[_ l r] e]
         [a b] [[l r] [r l]]
         :when (and (vector? a) (= :var (first a)) (some? (int-literal b))
                    (not (contains? bound (second a))))]
     [(second a) (int-literal b)])))

(defn- domain-problems
  "Why the bounded domain `values` cannot carry the check of `triple`, as
   data, first problem first: a variable of the tree or of a side condition
   with no values or fewer than `least`, or an integer literal a variable is
   compared with, in the tree, a called contract or a side condition, that is
   not among its values. The side conditions alone do not suffice: a
   substitution erases the variable a literal was compared with."
  [triple conditions contracts values least]
  (concat
   (for [x (sort (disj (into (refine/variables triple)
                             (mapcat (comp expr/variables-in :expression))
                             conditions)
                       ret-var))
         :let [n (count (values x))]
         :when (< n least)]
     {:variable x :problem (if (zero? n) :no-values :too-few-values)
      :count n :least least})
   (for [[x k] (compared-literals [triple (map :expression conditions)
                                   (vals (select-keys contracts (called-ops triple)))])
         :when (and (not= ret-var x) (not (contains? (set (values x)) k)))]
     {:variable x :problem :literal-out-of-domain :literal k})))

(defn- adequate!
  "Refuse `:domain-inadequate` when the bounded domain is too small to carry
   the check of `triple`: every variable needs at least `least` values, and
   every integer literal a variable is compared with must be one of its
   values, so the boundary the tree names is checked."
  [triple values opts least]
  (when-let [problem (first (domain-problems triple (all-conditions triple opts)
                                             (:contracts opts)
                                             (fn [x] (seq (values x))) least))]
    (refuse! :domain-inadequate
             (str "The bounded domain cannot carry the check: " (pr-str problem)
                  ". This adequacy rule is necessary, not sufficient: a domain it"
                  " accepts may still miss a boundary the check needs")
             problem)))

(defn- below-stamp!
  "Refuse the first obligation whose stamp is below `level`, naming it. With no
   bundle at all every stamp is `:unproven`, so a requirement the stamps cannot
   meet still refuses instead of compiling with stamps below it."
  [triple bundle level opts]
  (when (or bundle (decisions/stamp-below? (get rank :unproven) (get rank level)))
    (when-let [{:keys [id rule]} (first (filter (fn [c]
                                                  (decisions/stamp-below? (get rank (status-of bundle c) -1)
                                                                          (get rank level -1)))
                                                (all-conditions triple opts)))]
      (refuse! :obligation-below-stamp
               (str "Obligation " id " is " (name (status-of bundle {:id id}))
                    ", below the required " (name level)
                    (when (= :inside rule)
                      "; hive-domain.examples.refine/all-obligations states it, obligations does not"))
               {:obligation id :stamp (status-of bundle {:id id}) :required level}))))

;; ------------------------------------------------------------- the rules

(defn rule-table-hash
  "SHA-256 of the canonical printed form of the rule table
   `hive-domain.examples.refine/rule-premises`: the table a proof of the
   rules must name to count as a proof of THESE rules."
  []
  (evidence/sha256 (evidence/canonical-form refine/rule-premises)))

(def rules-certificate
  "The certificate hive-ansatz 0.1.6 produces for the refinement rules, as
   the data that names it: the CBOR file `hive-ansatz.cbc.certificate/certify!`
   exports (the kernel-checked dependency closure of the eight soundness
   theorems, refused when a form is rejected or a theorem rests on an
   axiom), the sha256 of its bytes, the eight theorems, and the sha256 of
   the rule-premises snapshot it was produced for (hive-ansatz's lockstep
   copy, `hive_ansatz/cbc/hive_domain_rule_premises.edn`, which is
   `test/hive_domain/golden/rule-premises.edn` here). A `:rules-proof`
   counts only with exactly this map as its `:certificate`."
  {:certificate/prover :hive-ansatz
   :certificate/version "0.1.6"
   :certificate/resource "hive_ansatz/cbc/rules_soundness.cbor"
   :certificate/sha256 "sha256:1c1da6300a0cace403533ecb13e1b9e8dfe7a959d0c595c5d6468b55a9cfd035"
   :certificate/theorems '[hs-cbc-skip-sound hs-cbc-assign-sound hs-cbc-seq-sound
                           hs-cbc-case-sound hs-cbc-loop-sound hs-cbc-call-sound
                           hs-cbc-weaken-sound hs-cbc-strengthen-sound]
   :certificate/rule-premises-sha256
   "2fa561b8cdd297f924f895d18084fec3bce10450652e7800998fdbd882b7f8a0"})

(defn- lockstep-canonical
  "`x` in the canonical order of hive-ansatz's lockstep hash: a set as a
   vector sorted by printed form, a map sorted by the printed form of its
   keys."
  [x]
  (cond
    (map? x) (into (sorted-map-by #(compare (pr-str %1) (pr-str %2)))
                   (map (fn [[k v]] [(lockstep-canonical k) (lockstep-canonical v)]))
                   x)
    (set? x) (vec (sort-by pr-str (map lockstep-canonical x)))
    (vector? x) (mapv lockstep-canonical x)
    (seq? x) (apply list (map lockstep-canonical x))
    :else x))

(defn- lockstep-sha256
  "The hex sha256 hive-ansatz's lockstep takes of a rule-premises table
   (`hive-ansatz.cbc.lockstep/table-sha256`)."
  [table]
  (let [text (binding [*print-namespace-maps* false *print-length* nil
                       *print-level* nil *print-meta* false]
               (pr-str (lockstep-canonical table)))]
    (subs (evidence/sha256 text) (count "sha256:"))))

(defn- resource-sha256
  "`sha256:<hex>` of the bytes of classpath resource `path`, or nil when the
   classpath does not hold it."
  [path]
  (when-let [r (io/resource path)]
    (with-open [in (io/input-stream r)]
      (let [digest (MessageDigest/getInstance "SHA-256")
            buffer (byte-array 65536)]
        (loop []
          (let [n (.read in buffer)]
            (when (pos? n) (.update digest buffer 0 n) (recur))))
        (str "sha256:" (apply str (map #(format "%02x" (bit-and % 0xff)) (.digest digest))))))))

(def ^:private artifact-sha
  (delay (resource-sha256 (:certificate/resource rules-certificate))))

(defn rules-artifact-present?
  "True when the classpath holds hive-ansatz's rules certificate (alias
   `:test-kernel`, hive-ansatz 0.1.6), whatever its bytes."
  []
  (some? @artifact-sha))

(defn- rules-basis
  "What the stamps' rules rest on, given `rules-proof` and `custom-rules`.

   `:proof` only when no custom rule set is in use, the proof names the
   current `rule-table-hash`, its `:certificate` is exactly
   `rules-certificate`, the live rule table hashes to the rule-premises
   snapshot that certificate was produced for, and the certificate file on
   the classpath hashes to the certificate's sha256.

   `:claimed` when all of that holds except that the certificate file is not
   on the classpath: the descriptor and the table are checked, the
   certificate's bytes are not. Anything else is `:evidence`."
  ([rules-proof custom-rules] (rules-basis rules-proof custom-rules @artifact-sha))
  ([rules-proof custom-rules bytes]
   (let [named? (and (nil? custom-rules)
                     (= (rule-table-hash) (:rule-table-hash rules-proof))
                     (= rules-certificate (:certificate rules-proof))
                     (= (:certificate/rule-premises-sha256 rules-certificate)
                        (lockstep-sha256 refine/rule-premises)))]
     (cond
       (not named?) :evidence
       (nil? bytes) :claimed
       (= bytes (:certificate/sha256 rules-certificate)) :proof
       :else :evidence))))

(defn- rules-proven!
  "Refuse `:rules-unproven` when the tree must be `:proven` and the rules its
   stamps rest on are evidence only: the obligations would be proven, the
   rules that produced them would not."
  [level basis rules-proof custom-rules]
  (when (and (= :proven level) (not= :proof basis))
    (refuse! :rules-unproven
             (str "A :proven tree needs proven refinement rules: a :rules-proof whose"
                  " :certificate is hive-ansatz's rules certificate, with its file on"
                  " the classpath; the rules here are " (name basis))
             {:required level :rules basis :rule-table-hash (rule-table-hash)
              :given (:rule-table-hash rules-proof)
              :certificate (:certificate/sha256 rules-certificate)
              :custom-rules? (some? custom-rules)})))

;; ----------------------------------------------------------- the calls

(defn- into-target
  "The `:into` target of a `:call` statement `stmt`, or nil. A call without
   `:into` is three long, so the target may not be indexed blindly."
  [stmt]
  (when (= :into (nth stmt 3 nil)) (nth stmt 4 nil)))

(defn- calls
  "Every `:call` statement of `triple`, with its path."
  [triple]
  (filter #(= :call (first (:stmt %))) (refine/statements-with-paths triple)))

(defn- effect-frames!
  "Refuse, with `:effect-outside-frame`, the first call whose operation
   contract has an `:effect` on a variable outside the contract's own
   `:frame`, naming the operation, those variables and the call's path. The
   call rule keeps every variable outside the frame unchanged, and the
   lowered call performs every effect write, so such a write would break Q
   unseen."
  [triple contracts]
  (doseq [{:keys [stmt path]} (calls triple)
          :let [{:keys [frame effect]} (get contracts (second stmt))]]
    (when-let [vars (not-empty (into (sorted-set) (remove (set frame)) (keys effect)))]
      (refuse! :effect-outside-frame
               (str "Call of " (second stmt) " at " (pr-str path)
                    ": its contract's :effect writes " (pr-str vars)
                    " outside its :frame")
               {:op (second stmt) :vars vars :path path}))))

(defn- implementation
  "The qualified symbol of the function behind `op`: the contract's `:impl`
   (a qualified symbol of an already loaded namespace), else the op's simple
   name resolved in `ns`. nil when neither names a var. Nothing is loaded."
  [ns op contract]
  (let [impl (:impl contract)
        v (cond
            (and (qualified-symbol? impl) (find-ns (symbol (namespace impl))))
            (ns-resolve (find-ns (symbol (namespace impl))) (symbol (name impl)))
            (some? impl) nil
            :else (ns-resolve ns (symbol (name op))))]
    (when (var? v) (symbol v))))

(defn- implementations
  "Op -> the qualified symbol of its function, for every op `triple` calls
   with `:into`. Refuses `:unknown-implementation` for an op that has none,
   naming the op and the call's path, and for two ops without an `:impl` that
   have one simple name (`:a/f` and `:b/f`): it cannot say which of them the
   function is. A call without `:into` runs no function: its contract's
   `:effect` is all it does."
  [triple contracts ns]
  (let [bound (filter (comp into-target :stmt) (calls triple))
        by-name (group-by name (remove #(:impl (get contracts %))
                                       (distinct (map (comp second :stmt) bound))))]
    (reduce (fn [acc {[_ op] :stmt path :path}]
              (if-let [impl (when-not (next (get by-name (name op)))
                              (implementation ns op (get contracts op)))]
                (assoc acc op impl)
                (refuse! :unknown-implementation
                         (str "No function for " op " at " (pr-str path)
                              ": give its contract an :impl")
                         {:op op :path path :impl (:impl (get contracts op))})))
            {} bound)))

;; ----------------------------------------------------------- the arguments

(defn- written
  "The variables that are no input of the program: what a statement of the tree
   writes, and a namespaced variable an effect writes before any read of it. A
   plain variable only an effect writes stays an argument.

   The function has no value for a variable a statement writes until it is
   written, so a read that can come first refuses with `:read-before-write`."
  [triple contracts]
  (let [writes (assigned/writes triple)]
    (when-let [reads (not-empty (assigned/early-reads triple contracts writes))]
      (let [vars (into (sorted-set) (mapcat :vars) reads)]
        (refuse! :read-before-write
                 (str (pr-str vars) " can be read before the tree writes it, first at "
                      (pr-str (:path (first reads)))
                      ": write it on every way to the read, or take the input"
                      " under another name")
                 {:vars vars :reads reads})))
    (let [by-effect (filter namespace (assigned/effect-writes triple contracts))
          early (into #{} (mapcat :vars) (assigned/early-reads triple contracts by-effect))]
      (into writes (remove early) by-effect))))

(defn- effect-reads
  "The state variables the effects of `triple`'s calls read: each effect's
   variables other than its contract's parameters."
  [triple contracts]
  (into #{} (mapcat (fn [{:keys [stmt]}]
                      (let [{:keys [params effect]} (get contracts (second stmt))]
                        (remove (set params) (mapcat expr/variables-in (vals effect))))))
        (calls triple)))

(defn- arguments
  "The function's argument vector, as symbols, sorted: the variables the tree
   READS and does not write (`written`), including the state an effect of a
   called contract reads. A pure op's parameter is an argument here even when it
   is not in the frame, because the tree reads it.

   The reserved result variable is not an argument even when Q names it: Q is
   proof data, read in the final state through the triple's `:result`, and
   nothing supplies `ret` to the function.

   A Clojure parameter has no namespace, so a variable that has one refuses
   with `:namespaced-argument`: `:m/a` and `:a` would be one parameter."
  [triple contracts]
  (let [writes (conj (written triple contracts) ret-var)
        given (sort (remove writes (into (refine/variables triple)
                                         (effect-reads triple contracts))))]
    (when-let [vars (not-empty (into (sorted-set) (filter namespace) given))]
      (refuse! :namespaced-argument
               (str "No argument can be named after " (pr-str vars)
                    ": rename each to a variable without a namespace")
               {:vars vars}))
    (mapv (comp symbol name) given)))

(defn- boolean-arguments
  "The variables that hold true or false wherever the code reads them: the
   arguments `args` (symbols) that `vars` gives a type of `domain` that is a
   Boolean without nil, and that no effect of a called contract writes."
  [triple args {:keys [domain vars contracts]}]
  (let [changed (into #{} (mapcat #(keys (:effect (get contracts (second (:stmt %))))))
                      (calls triple))
        fixed (remove changed (map keyword args))]
    (if (and domain (seq vars))
      (->> (check-machine/environment (:types (domain/normalize domain)) (select-keys vars fixed))
           :env
           (into #{} (keep (fn [[x type]] (when (= :boolean (:kind type)) x)))))
      #{})))


;; ------------------------------------------------------------- the macro

(defn- checked-name! [sym]
  (when-not (and (simple-symbol? sym) (not (special-symbol? sym)) (seq (name sym)))
    (refuse! :invalid-name (str "Invalid function name: " sym) {:name sym}))
  (with-meta sym nil))

(defn- types-of [domain] (:types (domain/normalize (or domain {}))))

(defn- typed!
  "`opts` with the `:vars` and the `:types` of the options, when there are
   `:vars`. Refuses `:vars` that cannot be the typing of `triple`
   (`hive-domain.refine.vars`), a write that cannot be compared with the type of
   its variable and, with a `:bundle`, a result that can be nil."
  [triple opts {:keys [domain vars values bundle]}]
  (if (nil? vars)
    opts
    (let [types (types-of domain)
          typed (assoc opts :vars vars :types types)]
      (when-let [found (typing/problem {:triple triple :conditions (all-conditions triple opts)
                                        :contracts (:contracts opts) :types types
                                        :values values}
                                       vars)]
        (refuse! :vars-refused (str ":vars is no typing of the tree: " (pr-str found)) found))
      (stated! (cond-> (all-conditions triple typed)
                 bundle (into (inside/result-refusal typed (:result triple)))))
      typed)))

(defn- uncertified
  "What `hive-domain.refine.certified` finds wrong with the certificates of
   `bundle` for `triple`, under both names a theorem of 0.5.3 can have."
  [bundle triple opts]
  (let [check #(certified/problem (refine/all-obligations opts triple) (:certificates bundle))]
    (when-let [found (check)]
      (when (binding [theorem-names/*namespace-maps* false] (check))
        found))))

(defn- unusable
  "Why the `:bundle` of a prepared expansion is no evidence for its tree over
   `domain`, as `{:reason kind :says text}` and what else names it, or nil."
  [{:keys [bundle triple opts hash]} domain]
  (let [stale (fn [text] {:reason :stamps-stale :says text})]
    (cond (nil? domain) (stale "a bundle needs a :domain to be checked against")
          (not= hash (:spec-hash bundle)) (stale "spec hash differs; prove it again")
          (not (version/current? bundle)) (stale "made under another lowering version; prove it again")
          (seq (evidence/audit bundle)) (stale "a status its data does not support")
          (nil? (:vars opts)) {:reason :vars-required
                               :says "a bundle needs :vars, variable -> type, to be checked against"}
          :else (some-> (uncertified bundle triple opts) (assoc :reason :stamps-stale)))))

(defn- usable!
  "Refuse a `:bundle` that is no evidence for the tree, with the stamps it
   would have given, all `:stale`."
  [sym {:keys [bundle triple opts hash rules env] :as prepared} domain]
  (when-let [{:keys [reason says] :as found} (when bundle (unusable prepared domain))]
    (refuse! reason
             (str "The evidence bundle does not count for " sym " (" says ")")
             (merge (dissoc found :reason :says)
                    {:spec-hash hash :bundle-hash (:spec-hash bundle)
                     :unsupported (not-empty (evidence/audit bundle))
                     :stamps (stamps-for triple opts bundle hash false rules (:impls env))}))))

(defn- prepare
  "Check `triple` against `options` and return what the expansion emits. Every
   check runs before a form is built, so a refusal emits nothing."
  [sym triple options]
  (let [{:keys [domain values bundle evidence-file contracts require-stamp rules
                rules-proof]} options
        level (or require-stamp required-stamp)]
    (when-not (contains? rank level)
      (refuse! :obligation-below-stamp (str "Unknown stamp level: " level)
               {:required level}))
    (checked-name! sym)
    (let [opts (cond-> {} contracts (assoc :contracts contracts)
                        rules (assoc :rules rules))
          bundle (or bundle (some-> evidence-file evidence/read))
          stated (conditions triple opts)]
      (limits! triple)
      (effect-frames! triple contracts)
      (let [impls (implementations triple contracts *ns*)
            opts (typed! triple opts (assoc options :bundle bundle))
            prepared {:triple triple :stated stated :opts opts
                      :rules (rules-basis rules-proof rules)
                      :env {:contracts contracts :impls impls}
                      :hash (if domain (spec-hash domain) "sha256:none")
                      :bundle bundle :current? (some? bundle)}]
        (when values
          (refuted! triple values opts)
          (adequate! triple values opts (get options :min-values min-values)))
        (usable! sym prepared domain)
        (below-stamp! triple bundle level opts)
        (rules-proven! level (:rules prepared) rules-proof rules)
        (let [args (arguments triple contracts)]
          (-> (assoc prepared :args args)
              (assoc-in [:env :booleans] (boolean-arguments triple args options))))))))

(defn- body-form
  "The function body: build the state map of the arguments, run the tree over
   it, then return the result expression read in the final state. Every read
   of a variable, an argument of a call included, is a lookup in the state
   map, and all that is called is a qualified symbol or a special form, so no
   argument can shadow it."
  [{:keys [triple args env]}]
  (let [state (gensym "state-arg")]
    (list `let
          [state (into {} (map (fn [x] [(keyword (name x)) x])) args)]
          (clojure-form/within-budget
           (:booleans env)
           (fn [booleans]
             (let [env (assoc env :booleans booleans)]
               (list `let
                     [state (stmt-form env state (:stmt triple))]
                     (read-form env state (:result triple)))))))))

(defn- stamp-name [sym] (symbol (str sym "__stamps__")))

(defn- definition-forms
  "The `[defn form, stamps form, stamps]` of one prepared expansion. The stamps
   form files the stamps under the var, which is what `stamps` reads. The
   stamps are computed ONCE here and handed back, so a caller (`expansion`, and
   through it nobody else) does not state them a second time."
  [{:keys [triple] :as prepared} sym]
  (let [held (stamp-name sym)
        stamps (stamps-for triple (:opts prepared) (:bundle prepared) (:hash prepared)
                           (:current? prepared) (:rules prepared) (get-in prepared [:env :impls]))]
    [`(defn ~sym ~(:args prepared) ~(body-form prepared))
     `(do (def ~held '~stamps)
          (note! (var ~sym) '~stamps))
     stamps]))

(defn expansion
  "The whole code `defrefined` contributes, without evaluating it:
   `{:form form :stamps Stamps}`, `:form` the three top-level forms of the
   definition (the `defn`, its stamps record and the returned var) in a `do`.
   Refuses as the macro does."
  ([sym triple] (expansion sym triple {}))
  ([sym triple options]
   (let [prepared (prepare sym triple options)
         [definition record stamps] (definition-forms prepared sym)]
     {:form `(do ~definition ~record (var ~sym))
      :stamps stamps
      :triple triple})))

(defmacro defrefined
  "Define `sym` as the Clojure function a complete refinement `triple` lowers
   to, and record its side-condition stamps.

   The body IS the tree: an assignment becomes `assoc` on a state map, a seq
   runs the two statements in order, a case becomes `cond` with no `:else`, a
   loop becomes `loop`/`recur`, a call performs its contract's `:effect` and,
   with `:into x`, binds the op function's result to x. Skip, weaken and
   strengthen run their inner statement; the midpoint is proof data. The
   function takes the tree's variables and returns the result expression read
   in the final state.

   Options:
     `:domain`        the DomainSpec; its hash binds every stamp
     `:vars`          every var of the tree -> its type, an id in `:domain` or
                      a Malli form; required with a bundle, whose certificates
                      must state the obligations of the tree under these types
                      (`hive-domain.examples.refine/all-obligations`). A write
                      the types do not keep inside the type of its variable
                      has a condition of its own. An argument declared a
                      Boolean that cannot be nil is read by plain `and` and
                      `or`. The function does not check its arguments: the
                      caller must keep to the types
     `:values`        var -> the values it takes, as a map or a fn of one var;
                      every side condition is checked on the whole product,
                      and the domain must be adequate (see `:min-values`)
     `:min-values`    the fewest values a variable may take (default 2)
     `:bundle`        the evidence bundle, or `:evidence-file` to read it
     `:require-stamp` least stamp a side condition may carry (default
                      `:tested`); `:proven` demands a kernel certificate for
                      every obligation AND a `:rules-proof`.
                      With no `:bundle` every stamp is `:unproven`, so a
                      requirement above `:unproven` refuses; pass
                      `:require-stamp :unproven` to lower without evidence
     `:contracts`     op -> contract, for `[:call ...]`; a contract may name
                      its function with `:impl`, a qualified symbol
     `:rules`         a rule set, for a wrong-rules experiment
     `:rules-proof`   `{:rule-table-hash h :certificate c}`: `h` must be
                      `(rule-table-hash)` and `c` exactly
                      `rules-certificate`; stamps say `:proof` only when
                      the certificate file on the classpath hashes to it,
                      `:claimed` when it is absent

   Refuses, at expansion, with `:reason` one of `refusal-reasons`."
  ([sym triple] `(defrefined ~sym ~triple nil))
  ([sym triple options] (:form (expansion sym triple options))))

;; ------------------------------------------------------------- the reader

(defonce ^:private recorded (atom {}))

(defn- identity-of [v] (if (var? v) (str (symbol v)) (str v)))

(defn note!
  "Record the stamps an expansion produced for var `v`. Called by the code an
   expansion emits; public because the expansion runs outside this namespace."
  [v stamps]
  (swap! recorded assoc (identity-of v) stamps))

(defn stamps
  "The stamps recorded for generated function `v` (a var or its name), by
   obligation id.

   With `triple` (and `opts`, the `:contracts` and `:rules` it was expanded
   with), each stamp is checked against it: a stamp keeps its status when
   `triple` still states the obligation with the same `:path` and `:rule`,
   and is `:stale`, keeping the status as `:was`, when it does not. That a
   write is inside its type (rule `:inside`) is no condition of the rules: the
   same tree and contracts state it."
  ([v] (get @recorded (identity-of v) {}))
  ([v triple] (stamps v triple {}))
  ([v triple opts]
   (let [opts (select-keys opts [:contracts :rules])
         th (tree-hash triple (:contracts opts))
         at (into {} (map (juxt :id #(select-keys % [:path :rule]))) (all-conditions triple opts))]
     (into (sorted-map)
           (map (fn [[id stamp]]
                  (let [same? (and (= th (:tree-hash stamp))
                                   (or (= :inside (:rule stamp))
                                       (= (get at id) (select-keys stamp [:path :rule]))))]
                    [id (if (and same? (not= :stale (:status stamp)))
                         stamp
                         (assoc stamp :status :stale :tree-hash th
                                :was (or (:was stamp)
                                         (when (not= :stale (:status stamp))
                                           (:status stamp)))))])))
           (stamps v)))))

(defn currency
  "`:current` when every stamp of `v` still matches `triple` (under `opts`, as
   for `stamps`), else `:stale`. A function with no stamp is `:stale`."
  ([v triple] (currency v triple {}))
  ([v triple opts]
   (let [given (vals (stamps v triple opts))]
     (if (and (seq given) (every? #(not= :stale (:status %)) given)) :current :stale))))

(m/=> stamps [:function [:=> [:cat :any] Stamps] [:=> [:cat :any :map] Stamps]
              [:=> [:cat :any :map :map] Stamps]])
(m/=> currency [:function [:=> [:cat :any :map] [:enum :current :stale]]
                [:=> [:cat :any :map :map] [:enum :current :stale]]])
(m/=> rule-table-hash [:=> [:cat] [:re #"sha256:[0-9a-f]{64}"]])
