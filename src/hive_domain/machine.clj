(ns hive-domain.machine
  "Emit proof-stamped Clojure from literal DomainSpec declarations. Stamps
   report trusted build evidence, not a new proof. The Expr evaluator and
   the Ansatz, TLA+ and Recife lowerings are the agreement trust base."
  (:require [clojure.edn]
            [clojure.set :as set]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.expr :as expr]
            [hive-domain.schema :as schema]
            [hive-domain.state-domain :as state-domain]
            [hive-domain.transition]
            [malli.core :as m]
            [hive-domain.lower.version :as version]
            [hive-domain.declared :as declared])
  (:import [clojure.lang ExceptionInfo]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private MutantMark
  "A machine stamp's mutant mark: what the guard mutants of the machine left
   standing beside its proven laws."
  [:map {:closed true}
   [:killed nat-int?]
   [:survived [:vector [:map {:closed true}
                        [:transition :qualified-keyword]
                        [:dropped :any]
                        [:class [:enum :unjustified :stutter-only :constant-true-guard]]]]]
   [:negated {:optional true}
    [:map {:closed true}
     [:killed nat-int?]
     [:survived [:vector [:map {:closed true}
                          [:transition :qualified-keyword]
                          [:negated :any]
                          [:class [:enum :unjustified :stutter-only]]]]]]]])

(def ^:private Stamp
  [:map {:closed true}
   [:hive.proof/currency [:enum :current :stale :missing]]
   [:declaration-hash :string]
   [:lowering/version [:= version/lowering]]
   [:invariants {:optional true} [:map-of :qualified-keyword evidence/Entry]]
   [:liveness {:optional true} [:map-of :qualified-keyword evidence/Entry]]
   [:mutants {:optional true} MutantMark]
   [:laws {:optional true} [:map-of :qualified-keyword evidence/Entry]]])

(defn- invalid! [declaration reason data]
  (throw (ex-info (str "Invalid proof-stamped declaration: " (name reason))
                  (merge {:error ::invalid-declaration :reason reason}
                         (select-keys declaration [:machine :operation]) data))))

(def ^:private edn-atom?
  (some-fn nil? boolean? number? string? keyword? symbol? char?))

(def ^:private edn-sequence? (some-fn vector? list? set?))

(defn- edn-data? [value]
  (cond
    (map? value) (every? edn-data? (mapcat seq value))
    (edn-sequence? value) (every? edn-data? value)
    :else (edn-atom? value)))

(defn- arg-keys [signature]
  (mapv #(keyword (str "arg" %)) (range (count signature))))

(defn- substitute-output
  "`expression` with every free `[:var :output]` replaced by `body`,
   capture-avoiding (`hive-domain.expr/substitute`)."
  [expression body]
  (expr/substitute expression {:output body}))

(defn- function-context
  "The facts a function declaration is checked against: its operation's
   method, the relation law that method names with what it asserts and
   premises, and the variables in scope."
  [{:keys [operation expr]} spec]
  (let [[method & others] (get-in spec [:operations operation :methods])
        {:keys [signature law handler]} method
        relation (get-in spec [:laws law])]
    {:operation operation :expr expr :spec spec :law law
     :signature signature :others others :handler handler
     :relation relation
     :asserted (declared/assertion relation nil)
     :premised (declared/premise relation true)
     :variables (into #{:input :args} (arg-keys signature))}))

(defn- within-variables? [expression variables]
  (set/subset? (expr/variables-in expression) variables))

(def ^:private function-checks
  "Named predicates over a `function-context`, run in order; the first to
   fail refuses the declaration."
  [(comp qualified-keyword? :operation)
   (comp seq :signature)
   #(<= (count (:signature %)) 20)
   (comp empty? :others)
   (comp nil? :handler)
   #(= :relation (:kind (:relation %)))
   #(empty? (:params (:relation %)))
   #(not (list? (:expr %)))
   #(expr/expression? (:expr %))
   #(within-variables? (:expr %) (:variables %))
   #(within-variables? (:premised %) (:variables %))
   #(contains? (expr/variables-in (:asserted %)) :output)
   #(within-variables? (:asserted %) (conj (:variables %) :output))
   #(= 1 (count (filter (fn [m] (= (:law %) (:law m)))
                        (mapcat :methods (vals (:operations (:spec %)))))))])

(defn- substituted-spec [{:keys [operation expr law asserted]} spec]
  (-> spec
      (assoc-in [:laws law :assert] (substitute-output asserted expr))
      (assoc-in [:metadata ::function] {:operation operation :expr expr})))

(defn- function-spec [declaration spec]
  (let [context (function-context declaration spec)]
    (when-not (every? #(% context) function-checks)
      (invalid! declaration :single-expr-method-with-relation-required {}))
    (substituted-spec context spec)))

(defn- law-kind-in? [spec kinds id]
  (contains? kinds (get-in spec [:laws id :kind])))

(defn- machine-declaration-ok?
  "Whether `machine` names a machine with transitions and an initial state
   whose invariants and liveness laws are laws of the right kind."
  [spec machine]
  (let [{:keys [initial transitions invariants liveness]} (get-in spec [:machines machine])]
    (and (qualified-keyword? machine)
         (seq transitions)
         (map? initial)
         (every? #(law-kind-in? spec #{:invariant} %) invariants)
         (every? #(law-kind-in? spec evidence/liveness-kinds %) liveness))))

(defn- machine-spec [{:keys [machine] :as declaration} spec]
  (when-not (machine-declaration-ok? spec machine)
    (invalid! declaration :machine-with-transitions-required {}))
  spec)

(defn- unknown-shape [declaration _spec]
  (invalid! declaration :unknown-declaration-shape {}))

(def ^:private declaration-shapes
  "Declaration key sets, each with the function that checks it against the
   validated spec and returns the spec to compile."
  {#{:domain :machine} machine-spec
   #{:domain :operation :expr} function-spec})

(defn declaration-spec
  "Return the normalized DomainSpec to compile and prove for `declaration`.
   For a machine, use its literal DomainSpec unchanged apart from normalization.
   For a function, bind its Expr in spec metadata and substitute it for
   `[:var :output]` in its method's relation assertion. The proof then concerns
   that body, not a free output. `:when`, if supplied, refers only to inputs."
  [{spec :domain :as declaration}]
  (when-not (and (map? spec) (edn-data? declaration))
    (invalid! declaration :literal-declaration-required {}))
  ((get declaration-shapes (set (keys declaration)) unknown-shape)
   declaration (domain/validate! spec)))

(defn- spec-digest [spec]
  (evidence/sha256 (evidence/canonical-form spec)))

(defn declaration-hash
  "SHA-256 of the canonical `declaration-spec`. This equals the bundle's
   `:spec-hash` exactly. Clojure names, selectors into the same spec, and file
   options are not hashed; the selected proof entries still use full ids."
  [declaration]
  (spec-digest (declaration-spec declaration)))

(defn- stamped-entries [ids entries unknown]
  (into (sorted-map)
        (map (fn [id]
               [id (cond-> (if-let [entry (get entries id)]
                             (select-keys entry [:status :kind :certificate :obligations
                                                 :model-checked :tested :reason :assumes-unproven
                                                 :assumes-fairness])
                             {:status :unproven})
                     (or (keyword? unknown) (contains? unknown id))
                     (assoc :unknown-premise (get unknown id {:reason :not-judged})))]))
        ids))

(defn- mutant-mark
  "The `:mutants` mark a machine stamp carries, from the bundle's mutant report
   `report` (`evidence/MutantReport`) when it has one: `{:killed n :survived
   [...]}`. `:killed` counts the mutants no survivor class holds (every law,
   goal, dead end or domain exit refuted them); `:survived` lists the
   unclassified survivors that are failures (`:class :unjustified`) and the
   classified ones (`:class :stutter-only` or `:constant-true-guard`), and the
   negate survivors under `:negated`. A law entry that stays `:proven` is
   never read without them: the mark is what says a guard mutant stood beside
   it."
  [{:keys [mutants unjustified equivalent negated]}]
  (when (some? mutants)
    (let [survived (into (mapv #(assoc (select-keys % [:transition :dropped])
                                       :class :unjustified)
                               unjustified)
                         (mapv #(select-keys % [:transition :dropped :class]) equivalent))]
      (cond-> {:killed (- mutants (count unjustified) (count equivalent))
               :survived survived}
        (some? negated)
        (assoc :negated {:killed (- (:mutants negated)
                                    (count (:unjustified negated))
                                    (count (:equivalent negated)))
                         :survived (into (mapv #(assoc (select-keys % [:transition :negated])
                                                       :class :unjustified)
                                               (:unjustified negated))
                                         (mapv #(select-keys % [:transition :negated :class])
                                               (:equivalent negated)))})))))

(defn- stamp-for [spec {:keys [machine operation]} bundle]
  (let [hash (spec-digest spec)
        currency (cond
                   (nil? bundle) :missing
                   (and (= :current (evidence/status spec bundle))
                        (empty? (evidence/audit bundle))
                        (empty? (evidence/declaration-mismatches spec bundle))) :current
                   :else :stale)
        current (when (= :current currency) bundle)
        stamped #(stamped-entries %1 %2 (when current (get current :unknown-premises :not-judged)))
        base {:hive.proof/currency currency :declaration-hash hash
              :lowering/version version/lowering}]
    (if machine
      (let [{:keys [invariants liveness]} (get-in spec [:machines machine])
            entries (get-in current [:machines machine])
            mutants (mutant-mark (get-in current [:mutants machine]))]
        (cond-> (assoc base :invariants (stamped invariants (:invariants entries))
                            :liveness (stamped liveness (:liveness entries)))
          mutants (assoc :mutants mutants)))
      (let [law (get-in spec [:operations operation :methods 0 :law])]
        (assoc base :laws (stamped [law] (:laws current)))))))

(defn- read-bundle [path reader]
  (when path
    (try (reader path)
         (catch ExceptionInfo e
           (if (#{:hive-domain.evidence/unreadable :hive-domain.evidence/invalid} (:error (ex-data e)))
             ::invalid-bundle
             (throw e))))))

(defn proof-stamp
  "Return current evidence entries for the selected machine or function.
   Missing, invalid or mismatched evidence contributes only `:unproven`.
   When given a path and reader, invoke the reader once (zero times for nil).
   Recognized evidence read errors count as stale. No kernel is consulted."
  ([declaration bundle]
   (stamp-for (declaration-spec declaration) declaration bundle))
  ([declaration path reader]
   (proof-stamp declaration (read-bundle path reader))))

(defn- type-registry [spec]
  (update-vals (:types spec) :schema))

(defn- type-validator [registry id]
  (m/validator [:schema {:registry registry} id]
               {:registry (m/default-schemas) ::m/disable-sci true}))

(defn- inherited-domain
  "The state domain transitions inherit: the machine's explicit one, else the
   one derived from its schema when some transition lacks its own. Returns
   `{:values .. :reason ..}`, both possibly nil."
  [spec {:keys [state transitions state-domain]}]
  (if (or state-domain (every? #(contains? % :state-domain) (vals transitions)))
    {:values state-domain}
    (state-domain/finite-domain spec state)))

(defn- state-domain-ok? [{:keys [state?]} step]
  (every? #(and (map? %) (state? %)) (:state-domain step)))

(defn- input-domain-ok? [{:keys [registry]} step]
  (every? (type-validator registry (:input step)) (:input-domain step)))

(defn- reads-only-state-and-input? [step]
  (every? #(set/subset? (expr/variables-in %) #{:state :input})
          (cons (declared/guard step false) (vals (:updates step)))))

(defn- valid-transition?
  "Whether `step`, keyed `id`, is consistent with the machine's types. The
   checks run in order, so a later one may assume the earlier ones held."
  [{:keys [state registry] :as context} id step]
  (and (= id (:id step))
       (= state (:state step))
       (contains? registry (:input step))
       (seq (:state-domain step))
       (state-domain-ok? context step)
       (input-domain-ok? context step)
       (reads-only-state-and-input? step)))

(defn- resolved-transitions [declaration spec {:keys [state initial transitions] :as model}]
  (let [registry (type-registry spec)
        context {:state state :registry registry :state? (type-validator registry state)}
        derived (inherited-domain spec model)
        inherited (:values derived)]
    (when-not ((:state? context) initial)
      (invalid! declaration :initial-outside-state-type {:initial initial :state state}))
    (mapv (fn [[id step]]
            (let [step (merge {:state-domain inherited} step)]
              (when-not (valid-transition? context id step)
                (invalid! declaration :invalid-transition
                          (cond-> {:transition id}
                            (:reason derived) (assoc :state-domain-error (:reason derived)))))
              [(symbol (name id)) step]))
          (sort-by key transitions))))

(defn- source-name? [sym]
  (and (simple-symbol? sym)
       (not (special-symbol? sym))
       (seq (name sym))
       (every? #(or (Character/isLetterOrDigit ^char %) (contains? #{\- \_ \? \! \+ \* \< \> \=} %))
               (name sym))))

(defn- stamped [sym stamp]
  (with-meta sym {:hive/proof stamp}))

(defn- stamp-text
  "The canonical EDN text of `stamp`; its SHA-256 is the digest a layer's
   reference names."
  [stamp]
  (evidence/canonical-form stamp))

(defn- held-reference
  "The small `:hive/proof` value a machine layer carries instead of the
   stamp: currency, declaration hash, machine id, the name of the one var in
   the layer's namespace that holds the stamp, and the digest of that stamp."
  [{:keys [machine-id held]} stamp]
  {:hive.proof/currency (:hive.proof/currency stamp)
   :declaration-hash (:declaration-hash stamp)
   :machine machine-id
   :hive.proof/held (name held)
   :hive.proof/digest (evidence/sha256 (stamp-text stamp))})

(def ^:private held-chunk-chars
  "Characters per string constant of a held stamp. A JVM constant holds at
   most 65535 bytes of modified UTF-8, three bytes per character at worst."
  16000)

(defn- held-form
  "The one form that holds a machine's stamp: a private var read at load time
   from string constants, so no compiled method embeds the stamp as code.
   The stamp's text must read back with `clojure.edn/read-string` equal to
   the stamp, else the expansion is refused, naming the held var."
  [{:keys [held]} stamp]
  (let [text (stamp-text stamp)
        read-back (try (clojure.edn/read-string text) (catch Exception e e))]
    (when-not (= stamp read-back)
      (throw (ex-info (str "Stamp of " held " does not read back equal from its EDN text")
                      {:held held :stamp stamp :text text
                       :read-back (if (instance? Exception read-back) (ex-message read-back) read-back)})))
    (let [chunks (mapv #(apply str %) (partition-all held-chunk-chars text))]
      `(def ~held (clojure.edn/read-string (apply str ~chunks))))))

(defonce ^:private established
  ;; Held var name -> {:digest :layers}, written only by `establish!`, which
  ;; the code a stamping layer macro emits calls when its namespace loads.
  ;; At most one entry names a given layer var.
  (atom {}))

(defn- layer-names
  "Names of the vars of `plan` that carry a reference, unqualified: the
   namespace that loads the emitted code qualifies them."
  [{:keys [protocol positional mapped initial methods]}]
  (into (sorted-set) (map str) (into [protocol positional mapped initial] (map first) methods)))

(defn- establish!
  "Record that the held var `held` of the namespace being loaded holds the
   stamp of digest `digest`, for exactly the layer vars named `layers` in
   that namespace. Every older entry loses those layers (and is dropped when
   none is left): one live entry per layer var, so a reference left from a
   redefinition no longer reads. An entry that keeps some of its layers is
   marked `:evicted?`: its machine lost a method and no longer works, so the
   layers it keeps read `:missing`. The code a stamping layer macro
   emits calls this through its var when the namespace loads, whether from
   source or from AOT class files, so a deployed application reads what its
   build established. Trust level: code that reaches this private var can
   forge an entry, as code that reaches any private var can; the evidence
   bundle verified at build time is the trust base, and the registry guards
   against accident (a copied, hand-made or outdated reference), not against
   a caller set on forging."
  [held digest layers]
  (let [qualify #(str (ns-name *ns*) "/" %)
        layers (into #{} (map qualify) layers)
        evict (fn [[k entry]]
                (let [left (reduce disj (:layers entry) layers)]
                  (cond
                    (empty? left) nil
                    (= left (:layers entry)) [k entry]
                    :else [k (assoc entry :layers left :evicted? true)])))]
    (swap! established
           (fn [entries]
             (assoc (into {} (keep evict) entries)
                    (qualify held) {:digest digest :layers layers})))
    nil))

(defn- interned-beside
  "The var interned as `sym` in the namespace of `v`; nil when there is none, or
   when `v` is not a var of a namespace."
  [v sym]
  (when-let [home (when (var? v) (.ns ^clojure.lang.Var v))]
    (.findInternedVar ^clojure.lang.Namespace home sym)))

(defn- live-entry
  "The established entry of the held var named `held` beside `v`, with what that
   var holds as `:stamp`. Nil when another machine evicted the entry, or when
   `v` is no longer the var its own name stands for."
  [v held]
  (let [held-var (when (string? held) (interned-beside v (symbol held)))
        entry (when held-var (get @established (str (symbol held-var))))]
    (when (and entry
               (not (:evicted? entry))
               (identical? v (interned-beside v (.sym ^clojure.lang.Var v))))
      (assoc entry :stamp @held-var))))

(defn- held-stamp
  "The stamp the reference on `v` names, or nil. The reference must name the
   held var an expansion established for `v` itself, in `v`'s namespace, whose
   entry is still live (`live-entry`), and that var must still hold the stamp
   of the digest established. A value that is not a var has none."
  [v {:keys [hive.proof/held hive.proof/digest]}]
  (let [{:keys [layers stamp] :as entry} (live-entry v held)]
    (when (and entry
               (contains? layers (str (symbol v)))
               (= digest (:digest entry))
               (m/validate Stamp stamp)
               (= digest (evidence/sha256 (stamp-text stamp))))
      stamp)))

(defn- machine-layer?
  "True when an established machine names var `v` among its layers."
  [v]
  (let [layer (when (and (var? v) (.ns ^clojure.lang.Var v)) (str (symbol v)))]
    (boolean (and layer (some #(contains? (:layers %) layer) (vals @established))))))

(defn layer-stamp
  "The proof stamp generated var `v` carries. A `defproven` function carries
   it whole. A `defmachine` layer carries a reference to the one var that
   holds its machine's stamp; the stamp is returned only when the loaded
   expansion established that var for `v` itself and the var still holds the
   stamp of the digest established. Otherwise the answer is currency
   `:missing` with no entries, so a replaced, copied, outdated or hand-made
   stamp never reads current, and a var established as a machine layer is
   never answered from a whole stamp in its own metadata. A stamp compiled
   under another lowering version reads `:missing` as well."
  [v]
  (let [proof (:hive/proof (meta v))
        missing {:hive.proof/currency :missing
                 :declaration-hash (str (:declaration-hash proof))}]
    (cond
      (contains? proof :hive.proof/held) (or (held-stamp v proof) missing)
      (machine-layer? v) missing
      (and proof (not (version/current? proof))) missing
      :else proof)))

(defn- checked-kind! [target sym declaration]
  (when-not (and (map? declaration) (contains? declaration target))
    (invalid! declaration :wrong-declaration-kind {:name sym :expected target})))

(defn- checked-options! [declaration sym options]
  (when-not (or (nil? options) (map? options))
    (invalid! declaration :invalid-evidence-options {:name sym}))
  (let [{:keys [evidence-file on-stale]} options]
    (when-not (and (every? #{:evidence-file :on-stale} (keys options))
                   (or (nil? evidence-file) (string? evidence-file))
                   (contains? #{nil :warn :error} on-stale))
      (invalid! declaration :invalid-evidence-options {:name sym}))))

(defn- checked-name! [declaration sym]
  (when-not (source-name? sym)
    (invalid! declaration :invalid-name {:name sym}))
  (with-meta sym nil))

(defn- machine-plan
  "Names, resolved transitions and schema parts of a machine declaration,
   whose normalized `spec` the caller already computed. `record` is the
   declaration's checked name."
  [record declaration spec]
  (let [model (get-in spec [:machines (:machine declaration)])
        methods (resolved-transitions declaration spec model)
        protocol (symbol (str record "Transitions"))
        positional (symbol (str "->" record))
        mapped (symbol (str "map->" record))
        initial (symbol (str "initial-" record))
        ;; Stable for the same declaration and selector. Neither a changed
        ;; spec nor a different machine may rebind an earlier record's table.
        digest (evidence/sha256 (str (spec-digest spec) " " (:machine declaration)))
        data (with-meta (symbol (str record "__transitions__" (subs digest (count "sha256:"))))
               {:private true})
        held (with-meta (symbol (str record "__proof__" (subs digest (count "sha256:"))))
               {:private true})
        names (into [record protocol positional mapped initial data held] (map first) methods)]
    (when-not (and (every? source-name? names) (apply distinct? (map munge names)))
      (invalid! declaration :conflicting-or-invalid-names {:names names}))
    {:record record :machine-id (:machine declaration) :held held
     :protocol protocol :positional positional :mapped mapped
     :initial initial :data data :methods methods :initial-state (:initial model)
     :registry (type-registry spec) :state (:state model)
     :receiver `[:fn (fn [~'receiver] (instance? ~record ~'receiver))]}))

(defn- function-plan
  "Name, arguments, environment and schema parts of a function declaration,
   whose normalized `spec` the caller already computed. `fn-name` is the
   declaration's checked name."
  [fn-name declaration spec]
  (let [{:keys [operation expr]} declaration
        {:keys [signature output]} (get-in spec [:operations operation :methods 0])
        arg-ids (arg-keys signature)
        args (mapv (comp symbol name) arg-ids)
        registry (type-registry spec)]
    (run! #(type-validator registry %) (conj signature output))
    {:fn-name fn-name :args args :expr expr :registry registry
     :signature signature :output output
     :environment (into {:input (first args) :args args} (zipmap arg-ids args))}))

(def ^:dynamic *ports*
  "The capabilities macro expansion uses, injected by `binding`.
   `:read-evidence` is `(fn [path] bundle)`, the only I/O an expansion
   performs. `:planned` is `(fn [name])`, called once for every plan computed."
  {:read-evidence evidence/read
   :planned (fn [_name])})

(def ^:private plan-builders
  {:machine machine-plan
   :operation function-plan})

(defn- build-plan
  "The plan of `target` for the checked name `named` over `spec`. Announces
   the computation through the `:planned` port."
  [target named declaration spec]
  (let [plan ((plan-builders target) named declaration spec)]
    ((:planned *ports*) named)
    plan))

(defn- stamp-from-evidence
  "Stamp for `declaration` over `spec`, reading its `:evidence-file` once
   through the `:read-evidence` port."
  [declaration spec options]
  (stamp-for spec declaration (read-bundle (:evidence-file options) (:read-evidence *ports*))))

(defn- checked-plan
  "Check the kind and name of `declaration`, normalize its spec once and build
   the plan of `target` over it. Returns `{:spec .. :plan ..}`."
  [target sym declaration]
  (checked-kind! target sym declaration)
  (let [named (checked-name! declaration sym)
        spec (declaration-spec declaration)]
    {:spec spec :plan (build-plan target named declaration spec)}))

(defn- prepare
  "Validate the declaration of `call` (`{:target :sym :declaration :options}`)
   once and compute what a layer emits from: its `:plan` and, when `stamp?`,
   its evidence `:stamp`. The order of the checks decides which error a bad
   declaration reports."
  [{:keys [target sym declaration options]} stamp?]
  (checked-kind! target sym declaration)
  (checked-options! declaration sym options)
  (let [{:keys [spec plan]} (checked-plan target sym declaration)]
    (cond-> {:plan plan}
      stamp? (assoc :stamp (stamp-from-evidence declaration spec options)))))

(def ^:private issued
  "Prepared bundles `defmachine` and `defproven` issued to their layer calls,
   keyed by an opaque ticket that compares by identity. Weak keys: an entry
   lives as long as the expansion form that carries its ticket."
  (java.util.Collections/synchronizedMap (java.util.WeakHashMap.)))

(defn- issue
  "Register `prepared` for the layer calls of one expansion, described by
   `call` (`{:target :sym :declaration :options}`), and return the ticket they
   carry instead of the bundle itself, so no caller can hand a layer a plan or
   stamp that was not computed from its own declaration."
  [call prepared]
  (let [ticket (Object.)]
    (.put ^java.util.Map issued ticket (assoc prepared ::for call))
    ticket))

(defn- redeem
  "The bundle issued under `ticket` for this very layer `call`, or a refusal.
   A stamping layer must also agree on the evidence options."
  [{:keys [sym declaration] :as call} stamp? ticket]
  (let [prepared (.get ^java.util.Map issued ticket)
        issued-for (::for prepared)
        same (if stamp? [:target :sym :declaration :options] [:target :sym :declaration])]
    (when-not (and prepared (= (select-keys issued-for same) (select-keys call same)))
      (invalid! declaration :foreign-prepared {:name sym}))
    prepared))

(defn- emit-layer
  "Form of one layer macro: `emit` applied to the plan and stamp of `call`
   (`{:target :sym :declaration :options}`). A layer expanded by `defmachine`
   or `defproven` receives the ticket of the bundle they computed once and
   redeems it; one expanded alone has none and prepares its own, reading the
   evidence only when `stamp?`."
  [call {:keys [ticket stamp? emit]}]
  (let [{:keys [plan stamp]} (if (some? ticket)
                               (redeem call stamp? ticket)
                               (prepare call stamp?))]
    (emit plan stamp)))

(defn- warn-or-throw!
  "Warn about evidence that is not current or, with `:on-stale :error`,
   refuse it. Returns the stamp."
  [sym declaration {:keys [evidence-file on-stale]} stamp]
  (let [currency (:hive.proof/currency stamp)
        message (str "Proof evidence is " (name currency) " for " sym
                     (when evidence-file (str " (" evidence-file ")")))]
    (when-not (= :current currency)
      (if (= :error on-stale)
        (throw (ex-info message (merge {:error ::evidence-not-current :name sym :evidence-file evidence-file}
                                       (select-keys declaration [:machine :operation]) stamp)))
        (binding [*out* *err*] (println (str "WARNING: " message)))))
    stamp))

(defn- current-prepared!
  "Validate the whole declaration of `call` and read its evidence once, then
   warn about (or refuse) evidence that is not current. Returns the prepared
   bundle."
  [{:keys [sym declaration options] :as call}]
  (let [prepared (prepare call true)]
    (warn-or-throw! sym declaration options (:stamp prepared))
    prepared))

;; Form builders. Each takes a plan and, where the form carries one, the stamp.
;; A layer macro and `expansion` both call them, so the code they emit is the same.

(defn- state-domain-form [states]
  ;; A JVM class's constant initializer has a 64 KiB code limit. Build a
  ;; large vector once, with its quoted rows in separate compiler classes.
  (let [chunks (mapv (fn [rows] `(fn [] '~(vec rows))) (partition-all 32 states))]
    `(into [] (mapcat (fn [chunk#] (chunk#))) ~chunks)))

(defn- transition-data-form [methods]
  (let [domains (vec (distinct (map (comp :state-domain second) methods)))
        index (zipmap domains (range))
        rules (mapv (fn [[_ step]] (update step :state-domain index)) methods)]
    `(let [domains# ~(mapv state-domain-form domains)]
       (mapv (fn [rule#] (update rule# :state-domain domains#)) '~rules))))

(defn- protocol-form [{:keys [protocol methods] :as plan} stamp]
  (let [reference (held-reference plan stamp)]
    `(defprotocol ~(stamped protocol reference)
       ~@(map (fn [[method]] `(~(stamped method reference) [~'machine ~'input])) methods))))

(defn- transitions-form [{:keys [data methods]}]
  `(def ~data ~(transition-data-form methods)))

(defn- record-form [{:keys [record protocol data methods]}]
  `(defrecord ~record [~'state] ~protocol
     ~@(map-indexed (fn [index [method _]]
                      `(~method [~'machine ~'input]
                        (hive-domain.transition/step (nth ~data ~index) ~'state ~'input)))
                    methods)))

(defn- initial-form [{:keys [initial positional initial-state] :as plan} stamp]
  `(defn ~(stamped initial (held-reference plan stamp)) [] (~positional '~initial-state)))

(defn- schema-forms [{:keys [methods positional mapped initial registry state receiver]}]
  (concat
   (for [[method {:keys [input]}] methods]
     `(m/=> ~method [:=> {:registry '~registry} [:cat ~receiver ~input] [:maybe ~state]]))
   [`(m/=> ~positional [:=> {:registry '~registry} [:cat ~state] ~receiver])
    `(m/=> ~mapped [:=> {:registry '~registry} [:cat [:map [:state ~state]]] ~receiver])
    `(m/=> ~initial [:=> [:cat] ~receiver])]))

(defn- stamp-forms [{:keys [positional mapped held] :as plan} stamp]
  (let [reference (held-reference plan stamp)]
    [(held-form plan stamp)
     `(#'establish! ~(name held) ~(:hive.proof/digest reference) ~(vec (layer-names plan)))
     `(alter-meta! (var ~positional) assoc :hive/proof '~reference)
     `(alter-meta! (var ~mapped) assoc :hive/proof '~reference)]))

(defn- function-form [{:keys [fn-name args expr environment]} stamp]
  `(defn ~(stamped fn-name stamp) ~args (hive-domain.expr/evaluate '~expr ~environment)))

(defn- function-schema-form [{:keys [fn-name registry signature output]}]
  `(m/=> ~fn-name [:=> {:registry '~registry} ~(into [:cat] signature) ~output]))

(defn- machine-form
  "The `do` form that declares a machine, from its `plan` and evidence `stamp`."
  [plan stamp]
  `(do ~(protocol-form plan stamp)
       ~(transitions-form plan)
       ~(record-form plan)
       ~(initial-form plan stamp)
       ~@(schema-forms plan)
       ~@(stamp-forms plan stamp)
       (var ~(:initial plan))))

(defn- operation-form
  "The `do` form that declares a function, from its `plan` and evidence `stamp`."
  [plan stamp]
  `(do ~(function-form plan stamp)
       ~(function-schema-form plan)
       (var ~(:fn-name plan))))

(def ^:private declaration-forms
  {:machine machine-form
   :operation operation-form})

(defn- declaration-target
  "`:machine` for a machine declaration, else `:operation`."
  [declaration]
  (if (:machine declaration) :machine :operation))

(defn- machine-layers
  "Validate the declaration and read its evidence once, then return the `do`
   of layer macro calls `defmachine` expands to. Each call carries the ticket
   of that one prepared plan and stamp, so no layer computes either again and
   no other declaration can use them."
  [sym declaration options]
  (let [call {:target :machine :sym sym :declaration declaration :options options}
        prepared (current-prepared! call)
        ticket (issue call prepared)]
    `(do
       (machine-protocol ~sym ~declaration ~options ~ticket)
       (machine-transitions ~sym ~declaration ~ticket)
       (machine-record ~sym ~declaration ~ticket)
       (machine-initial ~sym ~declaration ~options ~ticket)
       (machine-schemas ~sym ~declaration ~ticket)
       (machine-stamps ~sym ~declaration ~options ~ticket)
       (var ~(:initial (:plan prepared))))))

(defn- function-layers
  "As `machine-layers`, for the layers of `defproven`."
  [sym declaration options]
  (let [call {:target :operation :sym sym :declaration declaration :options options}
        prepared (current-prepared! call)
        ticket (issue call prepared)]
    `(do
       (proven-fn ~sym ~declaration ~options ~ticket)
       (proven-schema ~sym ~declaration ~ticket)
       (var ~(:fn-name (:plan prepared))))))

(defmacro machine-protocol
  "Emit the `<Name>Transitions` protocol of a `{:domain :machine}` declaration:
   one `[machine input]` method per local transition id. The protocol and its
   methods carry a `:hive/proof` reference to the machine's held stamp; read
   it with `layer-stamp`. It reads current only when `machine-stamps` for the
   same machine loads in the same namespace (as `defmachine` emits); alone,
   the reference reads `:missing`. No warning is given. `prepared` is the
   plan and stamp `defmachine` already computed; alone, the macro computes
   its own."
  ([sym declaration] `(machine-protocol ~sym ~declaration nil))
  ([sym declaration options] `(machine-protocol ~sym ~declaration ~options nil))
  ([sym declaration options prepared]
   (emit-layer {:target :machine :sym sym :declaration declaration :options options}
               {:ticket prepared :stamp? true :emit protocol-form})))

(defmacro machine-transitions
  "Emit the private table of the machine's resolved transitions, which
   `machine-record` indexes. Large state domains are built from quoted chunks
   so that no class exceeds the JVM method size limit. The table's name hashes
   the declaration and machine id, so a changed spec never rebinds an earlier
   record's table. `prepared` is the plan `defmachine` already computed."
  ([sym declaration] `(machine-transitions ~sym ~declaration nil))
  ([sym declaration prepared]
   (emit-layer {:target :machine :sym sym :declaration declaration :options nil}
               {:ticket prepared :stamp? false :emit (fn [plan _] (transitions-form plan))})))

(defmacro machine-record
  "Emit the `<Name>` record with a `state` field. Each protocol method calls
   `hive-domain.transition/step` on its entry of the `machine-transitions` table.
   `prepared` is the plan `defmachine` already computed."
  ([sym declaration] `(machine-record ~sym ~declaration nil))
  ([sym declaration prepared]
   (emit-layer {:target :machine :sym sym :declaration declaration :options nil}
               {:ticket prepared :stamp? false :emit (fn [plan _] (record-form plan))})))

(defmacro machine-initial
  "Emit `initial-<Name>`, a no-argument constructor of the record at the
   machine's initial state, carrying a `:hive/proof` reference to the
   machine's held stamp; read it with `layer-stamp`. It reads current only
   when `machine-stamps` for the same machine loads in the same namespace;
   alone, the reference reads `:missing`. `prepared` is the plan and stamp
   `defmachine` already computed."
  ([sym declaration] `(machine-initial ~sym ~declaration nil))
  ([sym declaration options] `(machine-initial ~sym ~declaration ~options nil))
  ([sym declaration options prepared]
   (emit-layer {:target :machine :sym sym :declaration declaration :options options}
               {:ticket prepared :stamp? true :emit initial-form})))

(defmacro machine-schemas
  "Emit the Malli function schemas of every protocol method, both record
   constructors and `initial-<Name>`, over the declaration's type registry.
   `prepared` is the plan `defmachine` already computed."
  ([sym declaration] `(machine-schemas ~sym ~declaration nil))
  ([sym declaration prepared]
   (emit-layer {:target :machine :sym sym :declaration declaration :options nil}
               {:ticket prepared :stamp? false :emit (fn [plan _] `(do ~@(schema-forms plan)))})))

(defmacro machine-stamps
  "Emit the one private var `<Name>__proof__<sha>` that holds the machine's
   stamp, read from `:evidence-file`, the code that establishes it for the
   machine's layer vars when the namespace loads (from source or from AOT
   class files), and the `:hive/proof` reference of the two record
   constructors `->Name` and `map->Name`. Read a layer's stamp with
   `layer-stamp`. `prepared` is the plan and stamp `defmachine` already
   computed."
  ([sym declaration] `(machine-stamps ~sym ~declaration nil))
  ([sym declaration options] `(machine-stamps ~sym ~declaration ~options nil))
  ([sym declaration options prepared]
   (emit-layer {:target :machine :sym sym :declaration declaration :options options}
               {:ticket prepared :stamp? true :emit (fn [plan stamp] `(do ~@(stamp-forms plan stamp)))})))

(defmacro defmachine
  "Emit `<Name>Transitions`, a record with a `state` field, `initial-<Name>`,
   and Malli contracts from `{:domain <literal DomainSpec> :machine <id>}`.
   The transition's own state domain overrides the machine's explicit or
   schema-derived domain. Methods use local transition ids and return a next
   state map or nil. Options: `:evidence-file` and `:on-stale :warn|:error`.
   Expansion validates the declaration, warns about evidence that is not
   current or throws for `:on-stale :error`, and expands to `machine-protocol`,
   `machine-transitions`, `machine-record`, `machine-initial`, `machine-schemas`
   and `machine-stamps`.
   `:proven` may be stamped only on bodies generated from the closed Expr,
   never on handwritten implementations of the protocol."
  ([sym declaration] (machine-layers sym declaration nil))
  ([sym declaration options] (machine-layers sym declaration options)))

(defmacro proven-fn
  "Emit the function of a `{:domain :operation :expr}` declaration: positional
   args `arg0`, `arg1`, … and a body that evaluates the quoted Expr. The var
   carries `:hive/proof` read from `:evidence-file`; no warning is given.
   `prepared` is the plan and stamp `defproven` already computed."
  ([sym declaration] `(proven-fn ~sym ~declaration nil))
  ([sym declaration options] `(proven-fn ~sym ~declaration ~options nil))
  ([sym declaration options prepared]
   (emit-layer {:target :operation :sym sym :declaration declaration :options options}
               {:ticket prepared :stamp? true :emit function-form})))

(defmacro proven-schema
  "Emit the Malli function schema of a `{:domain :operation :expr}` declaration
   from its method signature and output type. `prepared` is the plan
   `defproven` already computed."
  ([sym declaration] `(proven-schema ~sym ~declaration nil))
  ([sym declaration prepared]
   (emit-layer {:target :operation :sym sym :declaration declaration :options nil}
               {:ticket prepared :stamp? false :emit (fn [plan _] (function-schema-form plan))})))

(defmacro defproven
  "Emit a pure function and Malli contract from `{:domain <literal DomainSpec>
   :operation <id> :expr <Expr>}`. Select a single handler-free method with a
   dedicated relation `:law` whose assertion reads `:output`. The body sees `:input` (first arg), `:args` (all
   args), and `:arg0`, `:arg1`, … . Use `declaration-spec` as the build input.
   Options and evidence checks are as in `defmachine`; expands to `proven-fn`
   and `proven-schema`. `:proven` may be stamped only on bodies generated from
   the closed Expr, never on handwritten bodies."
  ([sym declaration] (function-layers sym declaration nil))
  ([sym declaration options] (function-layers sym declaration options)))

(def ^:private Expansion [:map [:form seq?] [:stamp Stamp]])

(defn expansion
  "Return `{:form Clojure-form :stamp proof-map}`, the whole code `defmachine`
   or `defproven` contributes, without evaluating the form or consulting any
   backend. A machine also supplies `:transitions`, its checked rules keyed by
   full id with state domains resolved, for interpreters of the same plan.
   Supply bundle data (or nil), or inject the sole I/O capability, the evidence reader."
  ([sym declaration bundle]
   (let [target (declaration-target declaration)
         {:keys [spec plan]} (checked-plan target sym declaration)
         stamp (stamp-for spec declaration bundle)]
     (cond-> {:stamp stamp
              :form ((declaration-forms target) plan stamp)}
       (= :machine target)
       (assoc :transitions (into (sorted-map) (map (fn [[_ rule]] [(:id rule) rule]))
                                 (:methods plan))))))
  ([sym declaration path reader]
   (expansion sym declaration (read-bundle path reader))))

(m/=> expansion [:function [:=> [:cat :symbol :map :any] Expansion]
                 [:=> [:cat :symbol :map [:maybe :string] ifn?] Expansion]])


(m/=> declaration-spec [:=> [:cat :map] schema/DomainSpec])
(m/=> declaration-hash [:=> [:cat :map] :string])
(m/=> proof-stamp [:function [:=> [:cat :map :any] Stamp]
                  [:=> [:cat :map [:maybe :string] ifn?] Stamp]])
