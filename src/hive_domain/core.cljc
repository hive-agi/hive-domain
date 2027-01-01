(ns hive-domain.core
  "Compile a portable DomainSpec into coherent Hive projection plans.

   The canonical value remains data. Runtime validators and predicates are
   derived artifacts. Proof/model statuses are explicit: generating an
   obligation never masquerades as discharging it.

   Malli itself is still required here for the check options and the law
   predicates' `m/=>` annotations, but the process-wide registry a generated
   namespace needs is no longer written here: `install!` hands its types to
   `hive-domain.adapter.malli.registry`."
  (:require [hive-domain.adapter.malli.registry :as malli-registry]
            [hive-domain.check-machine :as check-machine]
            [hive-domain.deadlock :as deadlock]
            [hive-domain.exact-memo :as exact-memo]
            [hive-domain.expr :as expr]
            [hive-domain.facet :as facet]
            [hive-domain.flow :as flow]
            [hive-domain.lower.tla :as tla]
            [hive-domain.schema :as schema]
            [hive-domain.state-domain :as state-domain]
            [malli.core :as m]
            [malli.error :as me]
            [hive-domain.declared :as declared]
            [hive-domain.law-parameter :as law-parameter]
            [hive-domain.own-registry :as own-registry]
            [hive-domain.premise :as premise]
            [hive-domain.lower.obligation-id :as oid]
            [hive-domain.check-machine.method-law :as method-law]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- type-definition
  [definition]
  (if (and (map? definition) (contains? definition :schema))
    definition
    {:schema definition}))

(defn- signature-of
  [{:keys [signature input]}]
  (let [declared (if (some? signature) signature input)]
    (cond
      (vector? declared) (vec declared)
      (some? declared)   [declared]
      :else              declared)))

(defn- method-definition
  "One method of the closed IR. `:assurance` is lifted to the operation, which
   owns it, so it never lands in the method's closed map."
  [method]
  (-> method
      (dissoc :input :methods :assurance)
      (assoc :signature (signature-of method))))

(defn- operation-definition
  "Lower ergonomic operation input into the closed `:methods` IR.

   `{:input t :output o ...}` becomes one single-argument method; `:input` may
   also be a vector of argument types. An explicit `:methods` vector passes
   through, each entry accepting `:input` as an alias for `:signature`.

   `:assurance` (the evidence level the operation requires) is the
   operation's, not a method's, so it survives the lowering on either spelling.

   `:declassify` and `:derives` are kept on the operation, after `:methods`,
   `:assurance` and `:doc`, and on a lowered single method; `DomainSpec`
   refuses a `:derives` on either."
  [operation]
  (let [methods (if-let [declared (:methods operation)]
                  (mapv method-definition declared)
                  [(method-definition operation)])]
    (cond-> {:methods methods}
      (:assurance operation) (assoc :assurance (:assurance operation))
      (:doc operation) (assoc :doc (:doc operation))
      (contains? operation :derives) (assoc :derives (:derives operation))
      (contains? operation :declassify) (assoc :declassify (:declassify operation)))))

(defn- default-targets
  [kind]
  (case kind
    :relation  #{:sample :ansatz}
    :invariant #{:sample :ansatz :stateful :recife}
    (:liveness :leads-to :always-eventually) #{:recife}
    #{}))

(defn- placed-transitions
  "`machine` with each transition that omits its `:id` or `:state` given the key
   it stands under and the machine's own `:state`. What is written is kept."
  [{:keys [state transitions] :as machine}]
  (letfn [(placed [id transition]
            (cond-> transition
              (not (contains? transition :id)) (assoc :id id)
              (and state (not (contains? transition :state))) (assoc :state state)))]
    (cond-> machine
      (and (map? transitions) (every? map? (vals transitions)))
      (assoc :transitions (reduce-kv #(assoc %1 %2 (placed %2 %3)) transitions transitions)))))

(defn normalize
  "Normalize ergonomic domain input into the closed DomainSpec IR.

   Type values may be bare Malli forms or `{:schema form ...}` descriptors.
   Operations become a `:methods` vector, whether written flat or as a method
   set. Empty sections and law targets receive deterministic defaults. A
   transition may omit its `:id`, which is its key, and its `:state`, which is
   the machine's. A
   machine's laws read the state as `:state` and the input as `:input`,
   whatever their declared parameters are called (`law-parameter/bind`)."
  [domain]
  (let [domain (merge {:domain/version "0.1.0"
                       :types {}
                       :operations {}
                       :laws {}
                       :machines {}}
                      domain)]
    (-> domain
        (update :types
                (fn [types]
                  (into {} (map (fn [[id definition]]
                                  [id (type-definition definition)])) types)))
        (update :operations
                (fn [operations]
                  (into {} (map (fn [[id operation]]
                                  [id (operation-definition operation)]))
                        operations)))
        (update :laws
                (fn [laws]
                  (into {}
                        (map (fn [[id law]]
                               (let [kind (get law :kind :relation)]
                                 [id (-> law
                                         (assoc :kind kind)
                                         (update :params #(or % {}))
                                         (update :targets #(or % (default-targets kind))))])))
                        laws)))
        (update :machines
                (fn [machines]
                  (into {}
                        (map (fn [[id machine]]
                               [id (-> machine
                                       placed-transitions
                                       (update :commands #(or % {}))
                                       (update :invariants #(or % []))
                                       (update :liveness #(or % [])))])
                             machines))))
        law-parameter/bind)))

(defn- reference-error
  [path reference expected]
  {:kind :missing-reference
   :path path
   :reference reference
   :expected expected})

(defn- method-reference-errors
  "Missing references of one method, reported under `site`, the method's path
   in the domain (`[:operations op-id :methods index]`)."
  [{:keys [types laws]} site {:keys [signature output law]}]
  (concat
   (keep-indexed
    (fn [position type-id]
      (when-not (contains? types type-id)
        (reference-error (conj site :signature position) type-id :type)))
    signature)
   (when-not (contains? types output)
     [(reference-error (conj site :output) output :type)])
   (when (and law (not (contains? laws law)))
     [(reference-error (conj site :law) law :law)])))

(defn- dispatch-errors
  "Two methods sharing a signature can never both be reached under first-match
   dispatch, so the later one is dead rather than merely redundant."
  [operation-id methods]
  (->> methods
       (map :signature)
       frequencies
       (keep (fn [[signature n]]
               (when (> n 1)
                 {:kind :ambiguous-dispatch
                  :path [:operations operation-id :methods]
                  :signature signature})))))

(defn- expect-reference-errors
  "An expected violation names a law the machine itself checks: one of its
   `:invariants` or `:liveness`. Any other law is a missing reference, so an
   expectation can never silence a law the machine does not run."
  [machine-id invariants liveness expect]
  (let [own (set (concat invariants liveness))]
    (keep (fn [law-id]
            (when-not (contains? own law-id)
              (reference-error [:machines machine-id :expect] law-id :machine-law)))
          (sort (keys expect)))))

(defn- reference-errors
  [{:keys [types operations laws machines] :as domain}]
  (vec
   (concat
    (mapcat
     (fn [[operation-id {:keys [methods]}]]
       (concat
        (mapcat #(method-reference-errors
                  domain [:operations operation-id :methods %1] %2)
                (range) methods)
        (dispatch-errors operation-id methods)))
     operations)
    (mapcat
     (fn [[law-id {:keys [params]}]]
       (keep (fn [[parameter type-id]]
               (when-not (contains? types type-id)
                 (reference-error [:laws law-id :params parameter] type-id :type)))
             params))
     laws)
    (mapcat
     (fn [[machine-id {:keys [state commands invariants liveness expect]}]]
       (concat
        (when-not (contains? types state)
          [(reference-error [:machines machine-id :state] state :type)])
        (mapcat
         (fn [[command-id {:keys [input operation]}]]
           (concat
            (when-not (contains? types input)
              [(reference-error [:machines machine-id :commands command-id :input]
                                input :type)])
            (when-not (contains? operations operation)
              [(reference-error [:machines machine-id :commands command-id :operation]
                                operation :operation)])))
         commands)
        (keep (fn [law-id]
                (when-not (contains? laws law-id)
                  (reference-error [:machines machine-id :invariants]
                                   law-id :law)))
              invariants)
        (keep (fn [law-id]
                (when-not (contains? laws law-id)
                  (reference-error [:machines machine-id :liveness]
                                   law-id :law)))
              liveness)
        (expect-reference-errors machine-id invariants liveness expect)))
     machines))))

(defn- duplicate-values
  [m]
  (->> m vals frequencies (keep (fn [[value n]] (when (> n 1) value))) set))

(defn- within-reserved-range?
  "True when `number` falls inside one of the INCLUSIVE `{:start :end}` ranges.

   A wide range such as `reserved 1000 to max;` is held as ONE range rather than
   a materialized set of numbers, so membership is a bounds test, not a lookup."
  [ranges number]
  (boolean (some (fn [{:keys [start end]}] (<= start number end)) ranges)))

(defn- wire-errors
  [{:keys [types]}]
  (vec
   (mapcat
    (fn [[type-id definition]]
      (let [fields          (get-in definition [:wire :proto :fields] {})
            reserved        (set (get-in definition [:wire :proto :reserved] #{}))
            reserved-ranges (get-in definition [:wire :proto :reserved-ranges] [])
            repeated        (duplicate-values fields)]
        (concat
         (keep (fn [[field number]]
                 (when-not (pos-int? number)
                   {:kind :invalid-proto-field-number
                    :path [:types type-id :wire :proto :fields field]
                    :value number}))
               fields)
         (keep (fn [[field number]]
                 (when (contains? repeated number)
                   {:kind :duplicate-proto-field-number
                    :path [:types type-id :wire :proto :fields field]
                    :value number}))
               fields)
         (keep (fn [[field number]]
                 (when (or (contains? reserved number)
                           (within-reserved-range? reserved-ranges number))
                   {:kind :reserved-proto-field-number
                    :path [:types type-id :wire :proto :fields field]
                    :value number}))
               fields))))
    types)))

(defn- checked-on-errors
  "A law checked on a transition no machine declares."
  [{:keys [laws machines]}]
  (let [declared (into #{} (mapcat (comp keys :transitions val)) machines)]
    (for [[law-id {:keys [checked-on]}] (sort-by key laws)
          :when (and checked-on (not (contains? declared (:transition checked-on))))]
      (reference-error [:laws law-id :checked-on :transition]
                       (:transition checked-on) :transition))))

(defn machine-errors
  "The check-machine violations of a structurally valid domain under the
   check `table`, as errors. The one door from check-machine to errors:
   `check-machine/violations` validated each against its `Violation`. The laws
   are asked at `limit` reachable states at most."
  ([domain table] (machine-errors domain table deadlock/exploration-limit))
  ([domain table limit]
   (mapv #(assoc % :kind :machine) (check-machine/violations domain table limit))))

(declare finite-state-domain)

(def ^:private removed-machine-keys
  "Machine keys removed in 0.3: key -> the error kind and the message that
   names its replacement. The removed-key rule owns each key: the generic
   `:domain-spec` explanation never repeats a path named here."
  {:terminates? {:kind :terminates-removed
                 :message (str ":terminates? was removed; declare :terminal, an expression"
                               " over the state that holds exactly in the intended end states")}})

(defn- removed-key-errors
  "Machine keys removed in 0.3, named with their replacement so a 0.2 spec is
   told what to write instead of a closed-map explanation. One error per
   machine per removed key, with the `:path` of that key."
  [{:keys [machines]}]
  (into []
        (for [[machine-id machine] machines
              :when (map? machine)
              [k error] (sort-by key removed-machine-keys)
              :when (contains? machine k)]
          (assoc error :path [:machines machine-id k]))))

(defn- schema-error
  "The `:domain-spec` error of `domain`, without the explanation errors at
   a path in `owned` (named already by a removed-key error), or nil when
   no other schema error is left."
  [domain owned]
  (when-let [explanation (schema/explain domain)]
    (let [errors (remove #(contains? owned (:in %)) (:errors explanation))]
      (when (seq errors)
        {:kind :domain-spec
         :explanation (assoc explanation :errors errors)}))))

(defn- flow-errors
  "The information-flow violations of a normalized `domain`.

   Checked once the structure and references are sound, since flow reads the
   levels of fields the reference check has already proven to exist."
  [domain]
  (vec (flow/flow-violations domain)))

(defn- structural-errors
  "The removed-key, schema, reference, wire, law and flow errors of a
   normalized domain. A machine's `:terminal` is typed by `check-machine`, not
   here."
  [domain]
  (let [removed (removed-key-errors domain)
        spec-error (when-not (schema/valid? domain)
                     (schema-error domain (into #{} (map :path) removed)))
        structural (cond-> (-> removed
                               (into (reference-errors domain))
                               (into (checked-on-errors domain)))
                     spec-error (conj spec-error)
                     true (into (wire-errors domain)))]
    ;; Flow reads types and references, so only a sound domain is checked for
    ;; it; a broken one already names more fundamental work.
    (if (seq structural)
      structural
      (-> structural
          (into (oid/law-errors domain))
          (into (own-registry/errors domain))
          (into (premise/refusals domain))
          (into (law-parameter/method-refusals domain))
          (into (method-law/refusals domain))
          (into (flow-errors domain))))))

(def CheckOptions
  "The options of `check`, a closed map: `:exploration-limit` a positive
   integer (a limit that explores nothing is not a limit), `:machine-checks`
   a sequence of rows (each row is then checked by
   `check-machine/checked-table`), `:strict?` a boolean: true adds the row
   `check-machine/next-in-state-type` to the table (`check-machine/strict`),
   so an enabled step from a reachable or invariant state whose next state
   leaves the state type is refused as `:next-state-outside-type` instead
   of being counted under `:implicitly-disabled`."
  [:map {:closed true}
   [:exploration-limit {:optional true} [:and :int [:> 0]]]
   [:strict? {:optional true} :boolean]
   [:machine-checks {:optional true} [:sequential :any]]])

(defn- checked-options
  "`options` when they are nil or a `CheckOptions`; otherwise a programming
   error that throws `:hive-domain/invalid-check-options` naming the bad
   `:key` (nil when `options` is not a map at all)."
  [options]
  (when-let [explanation (and (some? options) (m/explain CheckOptions options))]
    (let [k (when (map? options) (first (:in (first (:errors explanation)))))]
      (throw (ex-info (str "check option " (pr-str k) " is invalid")
                      {:error :hive-domain/invalid-check-options
                       :key k
                       :value (when (map? options) (get options k))
                       :explanation (me/humanize explanation)}))))
  options)

(defn- machine-dead-ends
  "`deadlock/undeclared-dead-ends` of one machine with declared transitions,
   over its finite state domain, exploring at most `limit` states. A machine
   that cannot be explored gets `{:status :not-explored :reason ...}`: no
   transitions (`:no-transitions`), or a state domain the compiler refuses
   (`:unsupported-state-domain`, with its `:detail`). Never omitted."
  [domain machine-id {:keys [transitions] :as machine} limit]
  (if (empty? transitions)
    {:status :not-explored :reason :no-transitions}
    (try
      (let [finite (finite-state-domain domain machine-id machine)]
        (deadlock/undeclared-dead-ends
         (assoc machine :transitions (update-vals transitions #(merge finite %)))
         limit))
      (catch #?(:clj clojure.lang.ExceptionInfo :cljs ExceptionInfo) e
        (let [data (ex-data e)]
          (if (= :hive-domain/unsupported-state-domain (:error data))
            {:status :not-explored :reason :unsupported-state-domain
             :detail (dissoc data :error)}
            (throw e)))))))

(defn- exploration-verdict
  "Whether the dead-end explorations of `check` covered every machine:
   `{:status :complete}`, or `{:status :partial}` naming under `:incomplete`
   the machines the `:exploration-limit` cut short and under `:not-explored`
   the machines with transitions that could not be explored. A machine
   without transitions has nothing to explore. A partial check is never a
   full pass: its `:undeclared-dead-ends` are not the whole answer."
  [dead-ends]
  (let [named (fn [keep?] (vec (sort (keep (fn [[id entry]] (when (keep? entry) id)) dead-ends))))
        incomplete (named #(= :incomplete (:status %)))
        not-explored (named #(and (= :not-explored (:status %))
                                  (not= :no-transitions (:reason %))))]
    (cond-> {:status (if (or (seq incomplete) (seq not-explored)) :partial :complete)}
      (seq incomplete) (assoc :incomplete incomplete)
      (seq not-explored) (assoc :not-explored not-explored))))

(defn- valid-report
  "`:machines`, `:undeclared-dead-ends`, `:exploration` and the dead-end
   `:errors` and `:warnings` (`deadlock/findings`) of a `domain` with no
   structural or machine error; `::premises` is the one
   `hive-domain.premise/report` they were read from."
  [domain machine-checks exploration-limit]
  (let [dead-ends (into {}
                        (map (fn [[id machine]]
                               [id (machine-dead-ends domain id machine exploration-limit)]))
                        (:machines domain))
        premises (premise/report domain)]
    (merge {::premises premises
            :machines (check-machine/report domain machine-checks premises)
            :undeclared-dead-ends dead-ends
            :exploration (exploration-verdict dead-ends)}
           (premise/findings premises)
           (update (deadlock/findings dead-ends) :warnings into
                   (for [[law why] (:unknown premises)]
                     {:kind :law :subject [:law law :when]
                      :reason :unknown-premise :why why})))))

(defn- broken-invariant?
  "True for the one error a compilation lets pass: a reachable state breaks an
   invariant. `prove` compiles the machine to write its counterexample."
  [{:keys [reason]}]
  (= :reachable-violates-invariant reason))

(defn- law-verdict?
  "True for an error about a law over the states the walk visited: broken, or
   not decided within the bound. The machine itself is sound, so the reports of
   it can still be made."
  [{:keys [reason] :as error}]
  (or (broken-invariant? error) (= :law-not-decided reason)))

(defn- examined
  "What `check` answers, and under `::premises` the premise report it was
   read from (absent when the domain was refused before it was made), so a
   compilation evaluates no premise again."
  [domain options]
  (let [{:keys [machine-checks exploration-limit strict?]
         :or {machine-checks check-machine/checks
              exploration-limit deadlock/exploration-limit}} (checked-options options)
        machine-checks (cond-> (check-machine/checked-table machine-checks)
                         strict? check-machine/strict)
        domain (normalize domain)
        structural (structural-errors domain)
        check-errors (if (seq structural)
                       structural
                       (machine-errors domain machine-checks exploration-limit))
        report (when (every? law-verdict? check-errors)
                 (valid-report domain machine-checks exploration-limit))
        errors (into check-errors (:errors report))]
    (merge report {:valid? (empty? errors) :domain domain :errors errors})))

(defn check
  "Normalize and validate a domain without installing it into any registry.
   Machines are checked against their types only once the structure and
   references are sound; `:machines` reports what that check measured.

   A domain with no structural or machine error also carries
   `:undeclared-dead-ends`: an entry for EVERY machine, `:status` `:explored`,
   `:incomplete` (the `:exploration-limit` cut it short) or `:not-explored`
   with a `:reason`; `:exploration` says whether every machine was explored
   to the end (`:complete`) or not (`:partial`, `exploration-verdict`). An
   undeclared dead end of an EXHAUSTIVE exploration is an `:errors` entry
   (so `:valid?` is false); one the limit cut short is a `:warnings` entry
   with `:exhaustive? false` (`deadlock/findings`) that does not fail it.

   Every invariant is asked at every reachable state, and every law
   `:checked-on` a transition at every step that transition takes from one. The
   first state or step that breaks a law is an error
   (`:reachable-violates-invariant`, `:step-violates-law`), except a law the
   machine expects to break (`:expect`). When the `:exploration-limit` cut the
   walk short and no state broke the law, it is `:law-not-decided`, an error
   too. A domain whose only errors are broken invariants and laws not decided
   still carries the reports above.

   A law whose `:when` can never hold is refused, or named in the answer
   under `:vacuous-premises` or `:unknown-premises` (`hive-domain.premise`).
   `options`: `:machine-checks`, the check table to run (default
   `check-machine/checks`); `:exploration-limit`, a positive integer
   (default `deadlock/exploration-limit`); `:strict?` (`CheckOptions`). The option map is closed
   (`CheckOptions`): an unknown key, or an option outside its shape (nil,
   a string, 0 or a negative limit), is a programming error and throws
   `:hive-domain/invalid-check-options` naming the `:key`.

   A defect of the DOMAIN is answered as data under `:errors`. A defect of a
   check TABLE is a programming error and throws: a table that is not a
   sequence of `check-machine/CheckRow` (an unknown or missing `:stage`, a
   missing or unknown key) is refused before any row runs
   (`:hive-domain/invalid-check-table`, naming the row's `:check` id and
   the bad `:key`), so no row is ever dropped without a word; a row that
   answers a violation outside `check-machine/Violation`
   (`:hive-domain/invalid-violation`), or a row that throws
   (`:hive-domain/check-threw`, with `:check`, `:machine` and the original
   exception as cause). A `:steps` unit raising an `Error` is a named
   `:check-raised-error` under `:errors` (fails closed); a
   `VirtualMachineError` is a resource failure and propagates as raised."
  ([domain] (check domain nil))
  ([domain options] (dissoc (examined domain options) ::premises)))

(defn- error-summary
  "One line naming what `error` is about: its subject and reason, or its
   path and reference, never the whole explanation."
  [{:keys [kind subject reason path reference]}]
  (pr-str (cond
            subject [subject reason]
            reference [kind path reference]
            :else kind)))

(defn refuse!
  "Throw `errors` as an invalid DomainSpec; the message names the first
   error's subject and reason."
  [errors]
  (throw (ex-info (str "Invalid DomainSpec: " (error-summary (first errors))
                       (when (next errors) (str " (and " (count (next errors)) " more)")))
                  {:error :hive-domain/invalid
                   :errors errors})))

(defn- checked!
  "What was `examined` of `domain` under the check `options`; throws with every
   error when one of them is not a broken invariant (`broken-invariant?`)."
  [domain options]
  (let [{:keys [errors] :as checked} (examined domain options)]
    (if (every? broken-invariant? errors)
      checked
      (refuse! errors))))

(defn- broken-invariants
  "`{:broken-invariants errors}` of what `checked!` let pass, or nil."
  [{:keys [errors]}]
  (when (seq errors) {:broken-invariants errors}))

(defn- validated
  "What `validate!` answers for `domain`, examined now."
  [domain]
  (let [{:keys [domain] :as checked} (checked! domain nil)
        {broken :broken-invariants} (broken-invariants checked)]
    (cond-> domain
      broken (vary-meta assoc :hive-domain/broken-invariants broken))))

(def ^:private validated-once
  "`validated`, with the answers for the last four spec values kept."
  (exact-memo/remembering validated 4))

(defn validate!
  "The normalized DomainSpec, or a throw with every error. An invariant that a
   reachable state breaks does not throw, so that `prove` can write its
   counterexample: the answer then carries those errors as metadata, under
   `:hive-domain/broken-invariants`. `check` answers them as errors.

   A spec value is examined once: the answers for the last four are kept, by the
   value and the kind of each part of it (`hive-domain.exact-memo/exact`). A
   refused spec is examined every time."
  [domain]
  (validated-once domain))

(defn- installed!
  "The normalized `domain`, once its named Malli shapes are in hive-spi's
   registry. The write itself is the Malli adapter's
   (`hive-domain.adapter.malli.registry`), so this namespace no longer names
   hive-spi."
  [domain]
  (malli-registry/install! (:types domain))
  domain)

(defn install!
  "Validate domain and install all named Malli shapes into hive-spi's registry.
   Idempotent by type key. Returns normalized DomainSpec."
  [domain]
  (installed! (validate! domain)))

(defn- effective-expression
  [law]
  (:expression (declared/claim law)))

(defn law-predicate
  "Compile a law's state predicate as `(fn [environment] boolean)`.

   A leads-to law relates states across time and has no single-state predicate."
  [domain law-id]
  (let [domain (validate! domain)
        law (get-in domain [:laws law-id])]
    (when-not law
      (throw (ex-info "Unknown domain law"
                      {:error :hive-domain/unknown-law :law law-id})))
    (when (= :leads-to (:kind law))
      (throw (ex-info "Leads-to has no single-state predicate"
                      {:error :hive-domain/no-state-predicate :law law-id})))
    (expr/compile-predicate (effective-expression law))))

(m/=> law-predicate [:=> [:cat :map :qualified-keyword] ifn?])

(defn relation-predicate
  "Compile a relation law into the `(fn [input output] boolean)` shape used by
   hive-schemas; a law reading `:arg1`+ takes the argument vector as `input`
   (`facet/law-relation`). Rejects invariant/liveness laws."
  [domain law-id]
  (let [domain (validate! domain)
        law (get-in domain [:laws law-id])]
    (when-not (= :relation (:kind law))
      (throw (ex-info "Law is not an input/output relation"
                      {:error :hive-domain/not-a-relation :law law-id})))
    (let [expression (effective-expression law)]
      (facet/law-relation expression (expr/compile-predicate expression)))))

(def CompileContext
  "The value one compilation threads through its stages: the normalized
   `:domain`, the ordered `:facets` selected for it, the `:compiled` sections
   finished so far (a later section reads the earlier ones), and `:premises`, a
   delay of the domain's `hive-domain.premise/report`. Closed: `:compiled` holds
   the four sections and no other, each keyed by entry id."
  [:map {:closed true}
   [:domain :map]
   [:facets [:sequential :map]]
   [:compiled [:map {:closed true}
               [:types {:optional true} [:map-of :qualified-keyword :map]]
               [:laws {:optional true} [:map-of :qualified-keyword :map]]
               [:operations {:optional true} [:map-of :qualified-keyword :map]]
               [:machines {:optional true} [:map-of :qualified-keyword :map]]]]
   [:premises [:fn delay?]]
   ;; What `check` reported of the machines; nil when nothing checked the domain.
   [:machine-checks {:optional true} [:maybe :map]]])

(defn- compile-context
  "A fresh CompileContext for a normalized `domain` and its selected `facets`."
  [domain facets]
  {:domain domain :facets (vec facets) :compiled {}
   :premises (delay (premise/report domain))})

(m/=> compile-context [:=> [:cat :map [:sequential :map]] CompileContext])

(defn- compile-type
  [{:keys [facets domain]} type-id definition]
  (let [[projection ids] (facet/project facets :facet/type
                                        {:domain domain
                                         :type/id type-id
                                         :definition definition})]
    (merge {:id type-id :doc (:doc definition) :facets ids} projection)))

(m/=> compile-type [:=> [:cat CompileContext :qualified-keyword :map] :map])

(defn- law-runtime
  "The compiled law fields its kind decides: a leads-to keeps its antecedent,
   every other kind gets a runtime predicate."
  [law expression]
  (if (= :leads-to (:kind law))
    {:antecedent (declared/premise law nil)}
    {:runtime {:predicate (expr/compile-predicate expression)}}))

(defn- compile-law
  "The compiled law. One whose premise holds nowhere carries a refused proof
   obligation (`hive-domain.premise/withhold-law`)."
  [{:keys [facets domain premises]} law-id law]
  (let [expression (effective-expression law)
        [projection ids] (facet/project (facet/for-law facets law) :facet/law
                                        {:domain domain
                                         :law/id law-id
                                         :law law
                                         :expression expression})]
    (premise/withhold-law
     @premises
     (merge {:id law-id
             :kind (:kind law)
             :params (:params law)
             :expression expression
             :targets (:targets law)
             :facets ids}
            (law-runtime law expression)
            projection))))

(m/=> compile-law [:=> [:cat CompileContext :qualified-keyword :map] :map])

(def ^:private MethodSite
  "Where one method sits: its operation, its position in the method set, and
   whether that set dispatches over more than one method."
  [:map
   [:operation/id :qualified-keyword]
   [:index nat-int?]
   [:multi? :boolean]])

(defn- compile-method
  [{:keys [facets domain compiled]} {:keys [index] :as site} method]
  (let [[projection ids] (facet/project facets :facet/method
                                        (merge {:domain domain}
                                               site
                                               {:method method
                                                :law (get (:laws compiled) (:law method))}))]
    (merge {:index index
            :doc (:doc method)
            :signature (:signature method)
            :output (:output method)
            :handler (:handler method)
            :law (:law method)
            :facets ids}
           projection)))

(m/=> compile-method [:=> [:cat CompileContext MethodSite :map] :map])

(defn- flat-projection
  "The pre-dispatch `:input`/`:output`/`:handler` view of a single compiled
   method, so a one-method operation keeps its flat shape."
  [{:keys [signature] :as method}]
  (merge (if (= 1 (count signature))
           {:input (first signature)}
           {:signature signature})
         (select-keys method [:output :handler :law :runtime
                              :hive-schemas :ansatz])))

(defn- compile-operation
  "Compile one operation's method set.

   A single-method operation also keeps the flat `:input`/`:output`/`:handler`
   projection it had before dispatch existed, so the common case is not made to
   pay for a method set it does not use."
  [{:keys [facets domain] :as ctx} operation-id operation]
  (let [methods (:methods operation)
        multi? (> (count methods) 1)
        compiled (into []
                       (map-indexed (fn [index method]
                                      (compile-method ctx
                                                      {:operation/id operation-id
                                                       :index index
                                                       :multi? multi?}
                                                      method)))
                       methods)
        [projection ids] (facet/project facets :facet/operation
                                        {:domain domain
                                         :operation/id operation-id
                                         :operation operation
                                         :methods methods
                                         :compiled compiled
                                         :multi? multi?})]
    (reduce facet/merge-projection
            {:id operation-id
             :doc (:doc operation)
             :methods compiled
             :dispatch (mapv :signature methods)
             :facets ids}
            [projection (if multi? {} (flat-projection (first compiled)))])))

(m/=> compile-operation [:=> [:cat CompileContext :qualified-keyword :map] :map])

(defn- finite-state-domain
  [domain machine-id {:keys [state transitions] :as machine}]
  (if (contains? machine :state-domain)
    (select-keys machine [:state-domain])
    (let [{:keys [status values reason field] :as result}
          (state-domain/finite-domain domain state)]
      (cond
        (= :derived status) {:state-domain values}
        (empty? transitions) {}
        ;; An explicit finite slice stays executable even when its full type
        ;; is unbounded. Do not use sibling slices to guess an omitted domain.
        (every? #(contains? % :state-domain) (vals transitions))
        {:state-domain (into [] (comp (mapcat (comp :state-domain val)) (distinct))
                             (sort-by key transitions))}
        :else
        (throw (ex-info (str "Unable to derive finite state domain for machine "
                             machine-id ": " (name reason)
                             (when field (str " at field " field)))
                        (merge {:error :hive-domain/unsupported-state-domain
                                :machine machine-id :state state}
                               (dissoc result :status))))))))

(defn- machine-relations
  "Law id -> `{:transition :expression :state-params}` (and `:input` when the
   law names one) of every law of `domain` `:checked-on` a transition of
   `machine`: the shape `hive-domain.certificate/machine-view` answers under
   `:relations`, so the mutant checker reads one shape from both."
  [domain machine]
  (law-parameter/relations (:laws domain) machine))

(defn- compile-machine
  [{:keys [facets domain compiled premises]} machine-id machine]
  (let [finite-domain (finite-state-domain domain machine-id machine)
        machine (cond-> (merge machine finite-domain)
                  (seq (:transitions machine))
                  (update :transitions update-vals #(merge finite-domain %)))
        [projection ids] (facet/project facets :facet/machine
                                        {:domain domain
                                         :machine/id machine-id
                                         :machine machine
                                         :laws (premise/marked @premises machine-id
                                                               (:laws compiled))
                                         :operations (:operations compiled)})
        relations (machine-relations domain machine)]
    (merge {:id machine-id
            :state (:state machine)
            :commands (:commands machine)
            ;; Transitions remain inert data; only their default domain is filled in.
            :transitions (:transitions machine)
            :facets ids}
           (select-keys machine [:terminal])
           ;; Present only when a step law is checked on this machine.
           (when (seq relations) {:relations relations})
           finite-domain
           (premise/withhold-inductive @premises machine-id projection))))

(m/=> compile-machine [:=> [:cat CompileContext :qualified-keyword :map] :map])

(def ^:private section-compilers
  "Domain sections in compilation order, each with the stage compiling one
   entry. A later section may read the sections compiled before it."
  [[:types compile-type]
   [:laws compile-law]
   [:operations compile-operation]
   [:machines compile-machine]])

(def ^:private section-reads
  "The compiled sections each section's stage reads. A section is compiled
   only once every section it reads is in the context."
  {:operations [:laws]
   :machines [:laws :operations]})

(defn- compile-section
  "`ctx` with the domain's `section` compiled entry by entry. Throws when a
   section it reads (`section-reads`) has not been compiled yet."
  [ctx [section compile-entry]]
  (when-let [missing (seq (remove #(contains? (:compiled ctx) %)
                                  (get section-reads section)))]
    (throw (ex-info "Section compiled before the sections it reads"
                    {:error :hive-domain/section-order
                     :section section
                     :missing (vec missing)})))
  (assoc-in ctx [:compiled section]
            (into {}
                  (map (fn [[id definition]] [id (compile-entry ctx id definition)]))
                  (get-in ctx [:domain section]))))

(m/=> compile-section [:=> [:cat CompileContext [:tuple :keyword ifn?]] CompileContext])

(defn- compile-sections
  "`ctx` with every domain section compiled, in `section-compilers` order."
  [ctx]
  (reduce compile-section ctx section-compilers))

(defn- facet-coverage
  "How many of `compiled` each facet contributed a projection to."
  [compiled]
  (frequencies (mapcat :facets compiled)))

(defn- ids-where
  "Ids of the `compiled` entries satisfying `pred`, in order."
  [pred compiled]
  (into [] (keep #(when (pred %) (:id %))) (vals compiled)))

(defn- ansatz-status?
  "Predicate: a compiled law whose ansatz plan has `status`."
  [status]
  #(= status (get-in % [:ansatz :status])))

(defn- compile-report
  [{:keys [domain facets compiled machine-checks premises]}]
  (let [{:keys [types operations laws machines]} compiled
        sample-ready (ids-where :sample laws)
        proof-obligations (ids-where (ansatz-status? :ready-to-lower) laws)
        unsupported-proofs (ids-where (ansatz-status? :unsupported) laws)
        model-plans (ids-where :recife machines)
        methods (mapcat :methods (vals operations))]
    (cond-> {:status :compiled
             :domain (:domain/id domain)
             :version (:domain/version domain)
             :source-hash (hash domain)
             :facets (mapv :facet/id facets)
             :coverage
             {:types {:declared (count (:types domain))
                      :by-facet (facet-coverage (vals types))}
              :operations {:declared (count (:operations domain))
                           :methods (count methods)
                           :by-facet (facet-coverage (vals operations))
                           :methods-by-facet (facet-coverage methods)}
              :laws {:declared (count (:laws domain))
                     :by-facet (facet-coverage (vals laws))
                     :sample-ready (count sample-ready)
                     :ansatz-obligations (count proof-obligations)
                     :ansatz-unsupported (count unsupported-proofs)}
              :machines {:declared (count (:machines domain))
                         :by-facet (facet-coverage (vals machines))}}
             :assurance
             {:sample-ready sample-ready
              :proven []
              :proof-obligations proof-obligations
              :unsupported-proofs unsupported-proofs
              :model-checked []
              :model-plans model-plans}
             :machine-checks (or machine-checks
                                 (check-machine/report domain check-machine/checks @premises))}
      true (merge (premise/findings @premises))
      (flow/labelled? domain)
      (assoc :flow {:lattice (:flow/lattice domain)
                    :declassifications (flow/declassifications-of domain)}))))

(m/=> compile-report [:=> [:cat CompileContext] :map])

(defn- wire-plan
  "The planned wire descriptors of every type that declares one."
  [domain]
  {:status :planned
   :types (into {}
                (keep (fn [[id definition]]
                        (when-let [descriptor (:wire definition)]
                          [id descriptor])))
                (:types domain))})

(defn- compiled-artifact
  "The compiled artifact of a fully compiled `ctx`."
  [{:keys [domain facets compiled] :as ctx}]
  (cond-> {:domain domain
           :types (:types compiled)
           :operations (:operations compiled)
           :laws (:laws compiled)
           :machines (:machines compiled)
           :report (compile-report ctx)}
    (some #(= :wire (:facet/id %)) facets)
    (assoc :wire (wire-plan domain))))

(m/=> compiled-artifact [:=> [:cat CompileContext] :map])

(defn- compile-normalized
  "`checked` is what `checked!` answered for `domain`: its machine report and
   premise report are reused. nil when nothing checked it."
  [domain {:keys [facets registry]} checked]
  (-> (installed! domain)
      (compile-context (facet/select facets (or registry facet/defaults)))
      (assoc :machine-checks (:machines checked))
      (cond-> checked (assoc :premises (delay (::premises checked))))
      compile-sections
      compiled-artifact))

(defn compile-unchecked
  "Install and compile a normalized DomainSpec that no check has passed: the
   lowering half of `compile-domain`, with the same `options` and the same
   result. For tools that study machines `check` refuses, such as twins,
   mutants and counterexample fixtures; no workspace task calls it. `domain`
   is normalized (`normalize`) and structurally sound: a machine violation
   is the only refusal it may carry."
  ([domain] (compile-unchecked domain nil))
  ([domain options] (compile-normalized domain options nil)))

(m/=> compile-unchecked
      [:function
       [:=> [:cat :map] :map]
       [:=> [:cat :map [:maybe :map]] :map]])

(defn compile-domain
  "Validate, install, and compile one DomainSpec, reusing the bounded
   machine report from validation during lowering.

   `options` may carry `:facets`, the ids of the derivations this project wants,
   and `:registry`, the facet map to resolve them against; omitting them selects
   `hive-domain.facet/default-selection`. The result carries whatever those
   facets project. `:report :assurance :proven` remains empty until a proof
   backend returns certificates. `:report :machine-checks` is what `check`
   reports under `:machines`: which bounded checks ran, and which were
   skipped, for which subject and why. An omitted machine `:state-domain` comes
   from its state schema, or from the union of explicit transition domains
   if that schema cannot be enumerated. Transitions without an explicit
   domain inherit the machine's. If a transition needs a domain and there
   is no explicit or derivable one, compilation throws with the derivation
   reason. A machine with neither transitions nor a finite domain omits it.

   Of the errors of `check` one kind does not stop a compilation: an invariant
   that a reachable state breaks. Those errors stand under
   `[:report :broken-invariants]`, a key that is absent when there are none.
   `:exploration-limit` in `options` is the one of `check`."
  ([domain] (compile-domain domain nil))
  ([domain options]
   (let [checked (checked! domain (select-keys options [:exploration-limit]))]
     (update (compile-normalized (:domain checked) options checked)
             :report merge (broken-invariants checked)))))

(m/=> compile-domain
      [:function
       [:=> [:cat :map] :map]
       [:=> [:cat :map [:maybe :map]] :map]])
