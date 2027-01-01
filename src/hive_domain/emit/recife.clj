(ns hive-domain.emit.recife
  "Render a machine's safety and liveness laws as recife component source.

   Emits FORMS, the way `hive-domain.emit.typed` emits `defalias` forms: the
   consumer evaluates them in a namespace where recife is present. hive-domain
   itself never requires recife.

   With no fairness declarations, a single weakly fair explorer considers all
   moves. Explicit fairness uses one process per transition/input move, and one
   fairness component per fair move (`hive-domain.emit.recife.fairness`), never
   Recife's :fair metadata. Either way the machine state lives under the
   namespaced slot :hive-domain/state, the one shape every component reads."
  (:require [clojure.java.io :as io]
            [clojure.pprint :as pprint]
            [clojure.string :as str]
            [clojure.walk :as walk]
            [hive-domain.core :as domain]
            [hive-domain.deadlock :as deadlock]
            [hive-domain.emit.component-names :as names]
            [hive-domain.fs :as fs]
            [hive-domain.model :as model]
            [hive-domain.module :as module]
            [hive-domain.transition :as transition]
            [malli.core :as m]
            [hive-domain.expr.collection :as collection]
            [hive-domain.expr.clojure :as clojure-form]
            [hive-domain.emit.recife.fairness :as fairness])
  (:import [java.math BigInteger]
           [java.nio.charset StandardCharsets]
           [java.security MessageDigest]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- bound-variable
  "The symbol `bindings` gives variable `name`. A name nothing binds is
   refused: emitted as its own keyword it would read nil in every state, and
   a false law over it would pass the model check."
  [bindings name]
  (if (contains? bindings name)
    (get bindings name)
    (throw (ex-info (str "Recife lowering refused: nothing binds the variable " name)
                    {:reason :unbound-variable :variable name
                     :bound (vec (sort (keys bindings)))}))))

(defn- walk-expression
  "`expression-form` of the expression at `path` within its root, which gives a
   quantifier local its name. `booleans` is `hive-domain.expr.clojure/fold-form`'s."
  [booleans bindings path expression]
  (if-not (vector? expression)
    (collection/literal-form expression)
    (let [[op & args] expression
          sub #(walk-expression booleans bindings (conj path %1) %2)]
      (case op
        :literal (collection/literal-form (first args))
        :var (bound-variable bindings (first args))
        (:every :some) (collection/quantifier-form expression bindings path
                                                   (partial walk-expression booleans))
        (:and :or) (clojure-form/fold-form expression booleans sub)
        (:count :nth :in :implies) (collection/operator-form expression sub)
        ;; eager, so a refusal is thrown here and not where the form is printed
        (cons (clojure-form/operators op) (mapv sub (range) args))))))

(defn expression-form
  "Clojure source form for a domain expression. `bindings` maps variable
   names to symbols; a variable it does not hold is refused as
   `:unbound-variable`. Collection reads are checked and folds retain nil."
  [expression bindings]
  (clojure-form/within-budget #{} #(walk-expression % bindings [] expression)))

(defn- component-symbol
  [law-id]
  (symbol (names/component-name law-id)))

(defn component-table
  "The component table of a machine `plan`: `{:component->law :law->component}`
   over every law it lowers. Throws ex-info `:reason :identifier-collision`
   naming both law ids and the identifier when two laws would collide."
  [plan]
  (names/table (names/plan-law-ids plan)))

(defn- invariant-for
  [{:keys [id kind expression]} state]
  (when-not (or (nil? kind) (= :invariant kind))
    (throw (ex-info "Recife invariant requires a safety law" {:law id :kind kind})))
  (list 'rh/definvariant (component-symbol id) ['db]
        (expression-form expression {:state state})))

(defn invariant-form
  "`rh/definvariant` form for one safety law."
  [law]
  (invariant-for law 'db))

(defn- property-for
  [{:keys [id kind expression antecedent]} state]
  (let [bindings {:state state}
        assertion (expression-form expression bindings)]
    (list 'rh/defproperty (component-symbol id) ['db]
          (case kind
            (nil :liveness) (list 'rh/eventually assertion)
            :leads-to (list 'rh/leads-to (expression-form antecedent bindings) assertion)
            :always-eventually (list 'rh/always (list 'rh/eventually assertion))
            (throw (ex-info "Recife property requires a liveness law" {:law id :kind kind}))))))

(defn property-form
  "`rh/defproperty` form for one liveness law."
  [law]
  (property-for law 'db))

(defn- compare-by-source
  [a b]
  (compare (pr-str a) (pr-str b)))

(defn- order-form
  [form]
  (walk/postwalk (fn [value]
                   (cond
                     (map? value) (into (sorted-map-by compare-by-source) value)
                     (set? value) (into (sorted-set-by compare-by-source) value)
                     :else value))
                 form))

(defn- identity-token
  [identity]
  (binding [*print-length* nil *print-level* nil *print-meta* false
            *print-readably* true *print-dup* false *print-namespace-maps* false]
    (let [bytes (.getBytes ^String (pr-str (order-form identity)) StandardCharsets/UTF_8)
          digest (.digest (MessageDigest/getInstance "SHA-256") bytes)]
      (format "%064x" (BigInteger. 1 digest)))))

(defn- move-name
  [machine-id {:keys [transition input]}]
  (str "move-" (identity-token [machine-id transition input])))

(defmacro transition-step
  "Declare a Recife process whose one standalone step applies a single literal
   move `{:transition qualified-id :input value}` through the caller's `advance`
   var. The process id is the move's identity token in the current namespace;
   the move is quoted, never evaluated or validated."
  [process machine-id move advance]
  (let [process-id (keyword (str (ns-name *ns*)) (move-name machine-id move))]
    (list 'recife.core/defproc process {:procs #{process-id} :local {:pc process-id}}
          {process-id (list 'clojure.core/fn ['db]
                            (list (list 'var advance) 'db (list 'quote move)))})))

(defmacro transition-choice
  "Declare a Recife process whose one step chooses nondeterministically among
   a vector of literal moves and applies the chosen one through `advance`.
   The process id is the machine's identity token in the current namespace;
   the move table is quoted, never evaluated or validated."
  [process machine-id moves advance]
  (let [process-id (keyword (str (ns-name *ns*)) (str "machine-" (identity-token machine-id)))
        actions (into {} (map (fn [move]
                                [(keyword "hive-domain.recife" (move-name machine-id move)) move]))
                      moves)]
    (list 'recife.core/defproc process {:procs #{process-id} :local {:pc process-id}}
          {[process-id {:move (set (keys actions))}]
           (list 'clojure.core/fn ['db]
                 (list (list 'var advance) 'db
                       (list 'clojure.core/get (list 'quote actions) '(:move db))))})))

(defmacro deftransition-process
  "Declare a Recife process from a machine id and literal moves.

   A move is {:transition qualified-id :input value}. A single move is a
   standalone step (`transition-step`); a vector of moves is one step with a
   nondeterministic choice (`transition-choice`). `advance` names a caller var
   taking db and the selected move. `process` metadata is passed through to
   Recife. The caller requires recife.core; expansion only constructs forms and
   quotes the move data."
  [process machine-id moves advance]
  (list (if (map? moves) `transition-step `transition-choice)
        process machine-id moves advance))

(defn finish-at-terminal
  "`db` after a step into `state`, every Recife process finished through
   `done` (the caller passes `recife.core/done`) when `state` is a declared
   `:terminal` state of `machine` with no move left. Recife's terminating
   disjunct accepts exactly a state whose processes are all done; any other
   state with no enabled move stays a deadlock."
  [machine done db state]
  (if (and (deadlock/terminal? machine state) (deadlock/dead-end? machine state))
    (cond-> (done db)
      (contains? db :recife.core/procs)
      (update :recife.core/procs update-vals done))
    db))

(def ^:private explorer-symbol 'explorer)
(def ^:private domain-invariant-symbol 'hive-domain-stays-in-domain)

(def ^:private state-slot
  "The recife db key the machine state lives under. Recife requires every
   init-state key to be namespaced; a domain state's keys need not be."
  :hive-domain/state)

(defn- explicit-fairness? [plan]
  (some #(contains? % :fairness) (vals (:transitions plan))))

(defn- step-form
  "The process of one move. It declares no fairness: `fairness/forms` does."
  [machine-id move]
  (list `deftransition-process (symbol (str "hive-domain-" (move-name machine-id move)))
        machine-id move 'advance))

(defn- process-declarations [machine-id {:keys [transitions] :as plan}]
  (let [moves (transition/moves plan)]
    (if (explicit-fairness? plan)
      (into (mapv (partial step-form machine-id) moves)
            (fairness/forms (partial move-name machine-id) transitions moves))
      [(list `deftransition-process (with-meta explorer-symbol {:fair true})
             machine-id moves 'advance)])))

(defn- advance-form
  "The `advance` step var. It reads and writes the machine state under the
   namespaced slot `state-slot`, whatever the fairness. With a declared
   `:terminal`, a step into a terminal state with no move left finishes every
   process (`finish-at-terminal`). A disabled move in such a state finishes
   them too: that is how the initial state, which no step enters, ends when it
   is terminal and stuck. Recife's `defproc` cannot start a process done, so
   this one finishing step is the way to say 'done at init'."
  [terminal?]
  (let [moved (list `assoc 'db state-slot 'next-state)
        finish (fn [db state]
                 (list 'hive-domain.emit.recife/finish-at-terminal
                       '{:transitions transitions :terminal terminal} 'r/done
                       db state))
        stepped (if terminal? (finish moved 'next-state) moved)]
    (list `defn- 'advance '[db {:keys [transition input]}]
          (list `let ['declaration (list `get 'transitions 'transition)
                      'state (list state-slot 'db)
                      'next-state '(transition/step declaration state input)]
                (list `cond
                      'next-state stepped
                      '(transition/enabled? declaration state input)
                      (list `assoc 'db :hive-domain/left-domain true)
                      :else (if terminal? (finish 'db 'state) 'db))))))

(def chunk-nodes
  "Most nodes (collections and leaves, counted by `tree-seq`) one emitted
   domain chunk holds. The JVM caps a method at 64 KB of bytecode and a quoted
   literal is built by one method; measured, the costliest leaf (a qualified
   keyword) takes 14 bytes, so 4096 nodes stay under the cap and this bound
   keeps a 2x margin. A domain value larger than this is refused."
  2048)

(defn- node-count
  [value]
  (count (tree-seq coll? seq value)))

(defn- refuse-oversized!
  "Throws ex-info `:reason :value-too-large` when `value` alone exceeds
   `chunk-nodes`: no chunk could hold it."
  [value]
  (let [nodes (node-count value)]
    (when (< chunk-nodes nodes)
      (throw (ex-info (str "Recife lowering refused: a domain value of " nodes
                           " nodes exceeds the chunk bound of " chunk-nodes)
                      {:reason :value-too-large :nodes nodes :limit chunk-nodes})))))

(defn- add-to-chunks
  [chunks value]
  (let [nodes (node-count value)
        open (peek chunks)]
    (if (and open (<= (+ (:nodes open) nodes) chunk-nodes))
      (conj (pop chunks) {:nodes (+ (:nodes open) nodes) :values (conj (:values open) value)})
      (conj chunks {:nodes (inc nodes) :values [value]}))))

(defn- chunk-values
  "`values` cut, in order, into vectors of at most `chunk-nodes` nodes each,
   the vector itself counted."
  [values]
  (run! refuse-oversized! values)
  (mapv :values (reduce add-to-chunks [] values)))

(defn- extractable?
  [domain]
  (boolean (and (or (vector? domain) (set? domain)) (seq domain))))

(defn- plan-domains
  "The distinct non-empty state and input domains of `transitions`, in order
   of first appearance (transitions by id, state domain first)."
  [transitions]
  (->> (sort-by key compare-by-source transitions)
       (mapcat (fn [[_ declaration]] (map declaration [:state-domain :input-domain])))
       (filter extractable?)
       distinct
       vec))

(defn- part-symbol
  [domain-index part]
  (symbol (str "domain_" domain-index "_part_" part)))

(defn- domain-part-forms
  "Private defs that build domain number `domain-index` chunk by chunk, each
   chunk a literal inside its own fn, so its own class and method. The last
   def holds the whole domain. The names hold `_`, which no component name
   holds."
  [domain-index domain]
  (let [values (if (set? domain) (sort-by pr-str domain) domain)]
    (map-indexed (fn [part chunk]
                   (list 'def (with-meta (part-symbol domain-index part) {:private true})
                         (list 'clojure.core/into
                               (if (zero? part) (empty domain) (part-symbol domain-index (dec part)))
                               (list (list 'clojure.core/fn [] (list 'quote chunk))))))
                 (chunk-values values))))

(defn- transition-form
  "Source of one transition declaration whose domains are read from the defs
   `symbols` names."
  [symbols declaration]
  (let [refs (keep (fn [role] (when-let [s (symbols (get declaration role))] [role s]))
                   [:state-domain :input-domain])]
    (if (empty? refs)
      (list 'quote declaration)
      (list* 'clojure.core/assoc (list 'quote (apply dissoc declaration (map first refs)))
             (apply concat refs)))))

(defn- transitions-form
  [symbols transitions]
  (if (empty? symbols)
    (list 'quote (or transitions {}))
    (into {} (map (fn [[id declaration]] [(list 'quote id) (transition-form symbols declaration)]))
          transitions)))

(def chunk-def-limit
  "Most domain chunk defs one emitted namespace holds. Measured on 8-key map
   values with version 0.3.0: 1237 chunk defs
   (114688 values) compile, 1320 (122880 values) fail with \"Method code too
   large!\" in the namespace init, which grows by each def. This bound keeps a
   margin under the measured edge; a domain above it is refused by name."
  1200)

(defn- refuse-too-many-chunks!
  "Throws ex-info `:reason :domain-too-large` naming the machine, its domain
   value count and chunk-def count, when `parts` exceed `chunk-def-limit`: the
   emitted namespace would not compile."
  [plan domains parts]
  (let [chunks (reduce + 0 (map count parts))
        values (reduce + 0 (map count domains))]
    (when (< chunk-def-limit chunks)
      (throw (ex-info (str "Recife lowering refused: machine " (:machine/id plan)
                           " has " values " domain values in " chunks
                           " chunk definitions, over the limit of " chunk-def-limit
                           " one namespace compiles")
                      {:reason :domain-too-large :machine (:machine/id plan)
                       :values values :chunks chunks :limit chunk-def-limit})))))

(defn- data-forms
  "Domain chunk defs, then `initial-state` and `transitions`. Each distinct
   domain is emitted once, however many transitions share it. A plan whose
   chunk defs exceed `chunk-def-limit` is refused."
  [plan]
  (let [domains (plan-domains (:transitions plan))
        parts (vec (map-indexed domain-part-forms domains))
        _ (refuse-too-many-chunks! plan domains parts)
        symbols (zipmap domains (map #(with-meta (second (last %)) nil) parts))]
    (conj (into [] cat parts)
          (list 'def (with-meta 'initial-state {:private true})
                (list 'quote (:initial plan)))
          (list 'def (with-meta 'transitions {:private true})
                (transitions-form symbols (:transitions plan))))))

(defn process-support-forms
  "Top-level step vars, process declarations, and the domain-exit invariant.

   The plan's :machine/id supplies process identity, defaulting to target-ns
   for plans without it. Explicit fairness uses one step per concrete move;
   otherwise one weakly fair step chooses among all moves."
  [target-ns plan]
  (let [terminal? (contains? plan :terminal)]
    (-> (data-forms plan)
        (cond-> terminal? (conj (list 'def (with-meta 'terminal {:private true})
                                      (list 'quote (:terminal plan)))))
        (conj (advance-form terminal?)
              (list 'rh/definvariant domain-invariant-symbol ['db]
                    (list `not (list `true? '(:hive-domain/left-domain db)))))
        (into (process-declarations (:machine/id plan target-ns) plan)))))

(defn forms
  "Every component form a machine's laws yield, safety first. Each reads the
   machine state from the namespaced slot `advance` keeps it under."
  [plan]
  (let [state (list state-slot 'db)]
    (component-table plan)
    (into (mapv #(invariant-for % state) (:invariants plan))
          (map #(property-for % state))
          (:liveness plan))))

(defn spec-form
  "A `hive-recife.schema/ModelSpec` form naming all derived components.

   :opts {:no-deadlock false} is always explicit: the deadlock check is never
   off. A declared `:terminal` state with no move left is accepted because
   `advance` finishes every process there (`finish-at-terminal`); every other
   reachable state with no enabled move is reported as a deadlock."
  [machine plan]
  (let [safety (conj (mapv (comp component-symbol :id) (:invariants plan))
                     domain-invariant-symbol)
        liveness (mapv (comp component-symbol :id) (:liveness plan))
        processes (map second (process-declarations (:machine/id plan (:name machine)) plan))]
    (list `defn 'model-spec
          (str "ModelSpec for " (:name machine) ".")
          []
          {:name (:name machine)
           :init-state {state-slot 'initial-state}
           :components (into (into safety liveness) processes)
           :safety (mapv str safety)
           :liveness (mapv str liveness)
           :opts {:no-deadlock false}})))

(defn- form-source
  [form]
  (let [ordered (order-form form)]
    (binding [*print-meta* true]
      (with-out-str
        (pprint/write ordered :dispatch pprint/code-dispatch)))))

(defn render
  "Source text for a machine's Recife component namespace."
  [target-ns source-ns machine plan]
  (let [plan (assoc plan :machine/id (:name machine))
        component-forms (concat (forms plan)
                                [(list 'def 'component-laws
                                       (list 'quote (:component->law (component-table plan))))]
                                (process-support-forms target-ns plan)
                                [(spec-form machine plan)])]
    (str ";; Generated by hive-domain.emit.recife from " source-ns ".\n"
         ";; Do not edit. Re-run `clojure -M:domain recife`.\n\n"
         "(ns " target-ns "\n"
         "  \"Recife components for " (:name machine) ".\"\n"
         "  (:require [recife.core :as r]\n"
         "            [recife.helpers :as rh]\n"
         "            [hive-domain.emit.recife]\n"
         "            [hive-domain.transition :as transition]))\n\n"
         (str/join "\n\n" (map form-source component-forms))
         "\n")))

(defn target-namespace
  "Namespace a machine's components are emitted to.

   `<:namespace>.model.<machine>` by default; `:recife {:namespace ...}` in
   domain-gen.edn overrides the prefix."
  [module machine-id]
  (let [base (or (get-in module [:config :recife :namespace])
                 (symbol (str (get-in module [:config :namespace]) ".model")))]
    (symbol (str base "." (name machine-id)))))

(defn emit-compiled!
  "Write a recife component namespace for every machine of `artifact`, the
   spec of `module` compiled through the `:recife` facet: the writing half of
   `emit!`. A tool that studies a machine `check` refuses passes the artifact
   of `hive-domain.core/compile-unchecked`; no workspace task calls it."
  [module artifact]
  (let [source-ns (get-in module [:config :namespace])]
    (mapv (fn [[machine-id machine]]
            (let [target-ns (target-namespace module machine-id)
                  plan (model/plan machine)
                  process-count (if (explicit-fairness? plan) (count (transition/moves plan)) 1)
                  file (io/file (module/output-dir module)
                                (str (fs/namespace-path target-ns) ".cljc"))]
              {:module (:name module)
               :machine machine-id
               :namespace target-ns
               :components (+ 1 process-count (count (forms plan)))
               :output-file (fs/write-text!
                             file (render target-ns source-ns
                                          (model/model-spec machine) plan))}))
          (sort-by key (:machines artifact)))))

(defn emit!
  "Write a recife component namespace for every machine in `module`.

   Compiles through the `:recife` facet alone; the machine plans are all this
   emitter reads."
  [module]
  (emit-compiled! module (domain/compile-domain (module/read-spec module)
                                                {:facets [:recife]})))

(m/=> expression-form [:=> [:cat :any :map] :any])
(m/=> invariant-form [:=> [:cat :map] list?])
(m/=> property-form [:=> [:cat :map] list?])
(m/=> process-support-forms [:=> [:cat :symbol :map] [:vector :any]])
(m/=> forms [:=> [:cat :map] [:vector :any]])
(m/=> component-table [:=> [:cat :map] :map])
(m/=> spec-form [:=> [:cat :map :map] list?])
(m/=> render [:=> [:cat :symbol :symbol :map :map] :string])
(m/=> target-namespace [:=> [:cat :map :qualified-keyword] :symbol])
(m/=> emit-compiled! [:=> [:cat :map :map] [:vector :map]])
(m/=> emit! [:=> [:cat :map] [:vector :map]])
