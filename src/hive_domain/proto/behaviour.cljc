(ns hive-domain.proto.behaviour
  "Machines, laws and named types from the behaviour options of Proto services.

   Input is plain data: per service the raw option text `hive-domain.proto`
   collected from the descriptor (see `proto/hive/domain/v1/options.proto`).
   Every Expr option is the EDN text of the portable Expr AST: EDN is the
   DomainSpec's own notation, so a guard in a proto is byte-for-byte the guard
   a hand-written spec holds, keywords, sets and integers stay exact, and no
   second grammar needs a lowering of its own. Each Expr is checked against
   `hive-domain.schema/Expression` and the closed fragment below; an option
   outside it is refused, naming the service and method. Nothing is
   approximated."
  (:require #?(:clj [clojure.edn :as edn] :cljs [cljs.reader :as edn])
            #?(:cljs [cljs.tools.reader.reader-types])
            [hive-domain.expr :as expr]
            [hive-domain.schema :as schema]
            [hive-domain.state-domain :as state-domain]
            [malli.core :as m]
            [hive-domain.declared :as declared]
            [hive-domain.law-parameter :as law-parameter]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; --- refusal -----------------------------------------------------------------

(defn- refusal-message
  [{:keys [service method]} option reason]
  (str "Proto behaviour option refused: " service (when method (str "/" method))
       " " (name option) " " (name reason)))

(defn- refuse!
  "Throw the refusal of `option` at `site` ({:service :method?}) for `reason`."
  [site option value reason]
  (throw (ex-info (refusal-message site option reason)
                  (merge {:error :hive-domain.proto/inexpressible
                          :option option :value value :reason reason}
                         site))))

;; --- the closed fragment -------------------------------------------------------

(def transition-variables
  "The only environment names a transition Expr may read."
  #{:state :input})

(defn- exact-number?
  "True for a number every evaluator and lowering reads alike: a fixed-width
   integer or a finite double. A ratio (`1/2`), a BigInt (`1N`), a BigDecimal
   (`1.0M`), `##NaN` and `##Inf` read as EDN, but nothing downstream says what
   they mean, so they are refused rather than passed on."
  [x]
  #?(:clj (or (int? x) (and (double? x) (Double/isFinite x)))
     :cljs (and (number? x) (js/isFinite x))))

(defn- scalar? [x]
  (or (keyword? x) (exact-number? x) (string? x) (boolean? x) (nil? x)))

(defn closed-literal?
  "True for EDN data an Expr can carry as a value: a scalar, or a vector, set
   or map of closed literals. Symbols, lists and host values are code, not data;
   a number is closed only when `exact-number?`."
  [x]
  (cond
    (scalar? x) true
    (map? x) (every? closed-literal? (mapcat identity x))
    (or (set? x) (vector? x)) (every? closed-literal? x)
    :else false))

(declare fragment-violation)

(defn- application-violation
  "The violation inside one well-shaped operator application, or nil."
  [[op & args] variables]
  (case op
    :literal (when-not (closed-literal? (first args)) :open-literal)
    :var (when-not (contains? variables (first args)) :unbound-variable)
    (some #(fragment-violation % variables) args)))

(defn fragment-violation
  "Nil when `expression` is a closed Expr reading only `variables`; else the
   reason: :not-an-expression, :open-literal or :unbound-variable."
  [expression variables]
  (cond
    (not (m/validate schema/Expression expression)) :not-an-expression
    (vector? expression) (application-violation expression variables)
    (closed-literal? expression) nil
    :else :open-literal))

;; --- option text ---------------------------------------------------------------

(defn- text-reader
  "A reader over `text` that knows its line and column."
  [text]
  #?(:clj (clojure.lang.LineNumberingPushbackReader. (java.io.StringReader. text))
     :cljs (cljs.tools.reader.reader-types/indexing-push-back-reader text)))

(defn- reader-position
  "`{:line :column}` (1-based) the reader of option text stopped at."
  [reader]
  #?(:clj {:line (.getLineNumber ^clojure.lang.LineNumberingPushbackReader reader)
           :column (.getColumnNumber ^clojure.lang.LineNumberingPushbackReader reader)}
     :cljs {:line (cljs.tools.reader.reader-types/get-line-number reader)
            :column (cljs.tools.reader.reader-types/get-column-number reader)}))

(defn- read-forms
  "`[forms nil]` for every EDN form of `text`, in order, or `[nil position]`
   at the point where reading failed."
  [text]
  (let [eof #?(:clj (Object.) :cljs (js-obj))
        reader (text-reader text)]
    (try
      (loop [forms []]
        (let [form (edn/read {:eof eof} reader)]
          (if (identical? eof form) [forms nil] (recur (conj forms form)))))
      (catch #?(:clj Throwable :cljs :default) _
        [nil (reader-position reader)]))))

(defn- read-edn
  "The one EDN value of option `text`. Refused when it does not read (naming
   the `:position` in the text where reading stopped), when it holds no form
   (empty, blank or only a comment) and when it holds more than one: a second
   form is never silently dropped."
  [site option text]
  (let [[forms position] (read-forms text)
        forms (if position
                (refuse! (assoc site :position position) option text :unreadable-edn)
                forms)]
    (case (count forms)
      1 (first forms)
      0 (refuse! site option text :no-form)
      (refuse! site option text :several-forms))))

(defn- edn-option
  "The EDN value of `option` text, nil when absent, refused unless `valid?`."
  [site option text valid?]
  (when (some? text)
    (let [value (read-edn site option text)]
      (if (valid? value) value (refuse! site option value :malformed)))))

(defn- checked-expr
  "`expression`, refused unless closed over `variables`."
  [site option expression variables]
  (when-let [reason (fragment-violation expression variables)]
    (refuse! site option expression reason))
  expression)

;; --- transitions ---------------------------------------------------------------

(defn- update-entry
  "One `[field Expr]` of an updates option, each part checked."
  [site [field expression]]
  (when-not (keyword? field) (refuse! site :updates field :malformed))
  [field (checked-expr site :updates expression transition-variables)])

(defn- updates-of
  "`{field Expr}` of the updates option; a transition must declare it."
  [site text]
  (when (nil? text) (refuse! site :updates nil :missing))
  (into {} (map #(update-entry site %)) (edn-option site :updates text map?)))

(defn- guard-of
  "The guard Expr of a transition; a transition must declare it."
  [site text]
  (when (nil? text) (refuse! site :guard nil :missing))
  (checked-expr site :guard (read-edn site :guard text) transition-variables))

(defn- input-domain-of
  [site text]
  (edn-option site :input-domain text
              #(and (vector? %) (seq %) (every? closed-literal? %))))

(def ^:private fairness-kinds
  "Fairness option text -> the DomainSpec fairness it declares."
  {"weak" :weak "strong" :strong})

(defn- fairness-of
  [site text]
  (or (get fairness-kinds text) (refuse! site :fairness text :malformed)))

(defn- transition
  "The transition one method declares. An omitted input domain stays absent
   here and is derived from the input type by `resolve-domains`."
  [service-name state-id {:keys [method id input guard updates input-domain fairness]}]
  (let [site {:service service-name :method method}]
    (cond-> {:id id
             :state state-id
             :input input
             :guard (guard-of site guard)
             :updates (updates-of site updates)}
      input-domain (assoc :input-domain (input-domain-of site input-domain))
      fairness (assoc :fairness (fairness-of site fairness)))))

(defn transition-method?
  "True for a method that declares any transition option."
  [method]
  (boolean (some #(some? (get method %)) [:guard :updates :input-domain :fairness :laws])))

;; --- laws and named types --------------------------------------------------------

(defn- law-variables
  "Names a law Expr may read: its params, and :output for a relation."
  [law]
  (into #{:output} (keys (:params law))))

(defn- checked-law
  "`law` with :assert and :when refused unless closed over its own variables."
  [site law]
  (doseq [[k expression] (keep #(% law) [declared/assertion declared/premise])]
    (checked-expr site k expression (law-variables law)))
  law)

(defn- law-entry
  "`[law-id law]` from the text of one law option."
  [site text]
  (let [law (edn-option site :law text #(and (map? %) (qualified-keyword? (:id %))))]
    [(:id law) (checked-law (assoc site :law (:id law)) (dissoc law :id))]))

(defn- type-entry
  "`[type-id {:schema form}]` from the text of one domain_type option."
  [site text]
  (let [{:keys [id schema]}
        (edn-option site :domain-type text
                    #(and (map? %) (qualified-keyword? (:id %)) (contains? % :schema)))]
    [id {:schema schema}]))

;; --- machines ------------------------------------------------------------------

(defn- law-ids
  "The law ids of a repeated option, each an EDN qualified keyword."
  [site option texts]
  (mapv #(edn-option site option % qualified-keyword?) texts))

(defn- unique-map
  "`[site [id value]]` pairs as a sorted `{id value}`. A second value for one
   id is refused at its site: it would silently replace the first."
  [option pairs]
  (reduce (fn [acc [site [id value]]]
            (if (contains? acc id)
              (refuse! site option id :duplicate-id)
              (assoc acc id value)))
          (sorted-map)
          pairs))

(defn- machine-transitions
  [{:keys [service state-id methods]}]
  (unique-map :transition
              (for [method methods
                    :when (transition-method? method)
                    :let [site {:service service :method (:method method)}
                          _ (when (:streaming? method)
                              (refuse! site :transition (:id method) :streaming-rpc))
                          declared (transition service state-id method)]]
                [site [(:id declared) declared]])))

(defn- state-domain-of
  [site text]
  (edn-option site :machine-state-domain text
              #(or (= :invariant-states %)
                   (and (vector? %) (seq %) (every? closed-literal? %)))))

(defn- machine
  "The machine one service declares. `:state-domain` may still be the keyword
   :invariant-states, resolved against the types by `resolve-domains`."
  [{:keys [service initial invariants liveness state-domain terminal terminates] :as declared}]
  (let [site {:service service}]
    (when (some? terminates)
      (refuse! site :machine-terminates terminates :removed))
    ;; A machine with no initial state has nothing to start from: refused
    ;; here, by name, never left for a later check to find as :initial nil.
    (when (nil? initial)
      (refuse! site :machine-initial nil :missing))
    (cond-> {:state (:state-id declared)
             :initial (edn-option site :machine-initial initial map?)
             :invariants (law-ids site :machine-invariants invariants)
             :liveness (law-ids site :machine-liveness liveness)
             :transitions (machine-transitions declared)}
      state-domain (assoc :state-domain (state-domain-of site state-domain))
      (some? terminal) (assoc :terminal (checked-expr site :machine-terminal
                                                      (read-edn site :machine-terminal terminal)
                                                      #{:state})))))

(defn machine-service?
  "True for a service that declares a machine state."
  [service]
  (some? (:state-id service)))

(def ^:private machine-options
  "Service option key -> the option name a refusal reports."
  (array-map :laws :law :initial :machine-initial :invariants :machine-invariants
             :liveness :machine-liveness :state-domain :machine-state-domain
             :terminal :machine-terminal :terminates :machine-terminates))

(defn- orphan-transitions!
  "Refuse a transition option, or a machine option, on a service that declares
   no machine state: either would otherwise be silently ignored."
  [service]
  (when-let [method (first (filter transition-method? (:methods service)))]
    (refuse! {:service (:service service) :method (:method method)}
             :machine-state nil :missing))
  (when-let [k (first (filter #(some? (get service %)) (keys machine-options)))]
    (refuse! {:service (:service service)} (get machine-options k) (get service k)
             :no-machine-state)))

(defn- service-entries
  "Every `[site [id value]]` the option texts under `k` of each service declare."
  [entry k services]
  (for [service services
        :let [site {:service (:service service)}]
        text (get service k)]
    [site (entry site text)]))

(defn- method-law-entry
  "`[law-id law]` of a law option on a transition method: checked on that
   transition, refused when it names another."
  [site transition-id text]
  (let [[id law] (law-entry site text)
        declared (get-in law [:checked-on :transition] transition-id)]
    (when-not (= transition-id declared)
      (refuse! (assoc site :law id) :law declared :checked-on-mismatch))
    [id (assoc-in law [:checked-on :transition] transition-id)]))

(defn- method-entries
  "Every `[site [law-id law]]` the law options of transition methods declare."
  [services]
  (for [service (filter machine-service? services)
        method (:methods service)
        :let [site {:service (:service service) :method (:method method)}]
        text (:laws method)]
    [site (method-law-entry site (:id method) text)]))

(defn behaviour
  "`{:machines :laws :types}` the services' behaviour options declare. Each
   service is `{:service :id :state-id :initial :invariants :liveness
   :laws :types :state-domain :terminates :methods [{:method :id :input :guard
   :updates :input-domain :fairness}]}` of raw option text. Throws a
   :hive-domain.proto/inexpressible refusal naming the service and method."
  [services]
  (run! orphan-transitions! (remove machine-service? services))
  {:machines (into (sorted-map)
                   (comp (filter machine-service?) (map (juxt :id machine)))
                   services)
   :laws (unique-map :law (concat (service-entries law-entry :laws services)
                                  (method-entries services)))
   :types (unique-map :domain-type (service-entries type-entry :types services))})

;; --- finite domains the options leave to the types -------------------------------

(defn- derived-values
  "The finite values of type `type-id` in `spec`, refused when not finite."
  [spec type-id site option]
  (let [{:keys [status values reason]} (state-domain/finite-domain spec type-id)]
    (if (= :derived status)
      values
      (refuse! site option type-id reason))))

(defn- with-input-domain
  "`transition` with its input domain, derived from its input type if omitted."
  [spec machine-id transition]
  (if (contains? transition :input-domain)
    transition
    (assoc transition :input-domain
           (derived-values spec (:input transition)
                           {:machine machine-id :transition (:id transition)}
                           :input-domain))))

(defn- invariant-states
  "Every value of the machine's state type at which all its invariants hold,
   each read under its `:when` (`hive-domain.declared/claim`). An invariant
   that faults at a value does not hold there."
  [spec machine-id {:keys [state invariants]}]
  (let [claims (into [] (comp (keep #(declared/claim (get-in spec [:laws %])))
                              (map :expression))
                     invariants)]
    (filterv (fn [value] (every? #(expr/holds? % {:state value}) claims))
             (derived-values spec state {:machine machine-id} :machine-state-domain))))

(defn- with-state-domain
  "`machine` with :invariant-states replaced by the states it names."
  [spec machine-id machine]
  (if (= :invariant-states (:state-domain machine))
    (assoc machine :state-domain (invariant-states spec machine-id machine))
    machine))

(defn- resolved-machine
  [spec machine-id machine]
  (->> (update machine :transitions update-vals #(with-input-domain spec machine-id %))
       (with-state-domain spec machine-id)))

(defn resolve-domains
  "`spec` with every omitted transition input domain derived from its input
   type and every :invariant-states state domain enumerated. `spec` is a
   DomainSpec whose machines came from `behaviour`. Its laws are evaluated
   here, so their parameters are bound first (`law-parameter/bind`)."
  [spec]
  (let [spec (law-parameter/bind spec)]
    (update spec :machines
            #(into (sorted-map)
                   (map (fn [[machine-id machine]]
                          [machine-id (resolved-machine spec machine-id machine)]))
                   %))))

;; --- contracts ------------------------------------------------------------------

(def ServiceFacts
  "One service as `behaviour` reads it: its name and id, and raw option text."
  [:map [:service :string] [:id :qualified-keyword]
   [:methods {:optional true} [:sequential :map]]])

(def Behaviour
  "What `behaviour` answers: machines, laws and named types, each keyed by id."
  [:map [:machines [:map-of :qualified-keyword :map]]
   [:laws [:map-of :qualified-keyword :map]]
   [:types [:map-of :qualified-keyword :map]]])

(m/=> behaviour [:=> [:cat [:sequential ServiceFacts]] Behaviour])
(m/=> resolve-domains [:=> [:cat [:map [:machines [:map-of :qualified-keyword :map]]]]
                       [:map [:machines [:map-of :qualified-keyword :map]]]])
