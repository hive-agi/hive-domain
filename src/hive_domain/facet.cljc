(ns hive-domain.facet
  "The derivations a DomainSpec can be projected through, as data.

   A facet is a map of projection functions keyed by the subject each one
   projects — `:facet/type`, `:facet/operation`, `:facet/method`, `:facet/law`,
   `:facet/machine`. Every key is optional; an absent key means the facet says
   nothing about that subject. A projection takes one context map and returns
   the map to merge into the compiled subject, or nil when it contributes
   nothing.

   `defaults` is a plain map of facet id to facet. A project selects ids and,
   when it has facets of its own, passes a registry with them added."
  (:require [clojure.string :as str]
            [hive-domain.expr :as expr]
            [hive-domain.lower.ansatz :as ansatz]
            [hive-domain.lower.bounds :as bounds]
            [hive-domain.lower.inductive :as inductive]
            [hive-spi.schema.derive :as derive]
            [hive-spi.schema.registry :as registry]
            [hive-spi.schema.typed :as typed]
            [hive-domain.law-parameter :as law-parameter]
            [hive-domain.lower.liveness :as liveness]
            [hive-domain.lower.obligation-id :as oid]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- pascal-case
  [s]
  (->> (str/split s #"-") (map str/capitalize) (apply str)))

(defn- alias-symbol
  [type-id]
  (symbol (namespace type-id) (pascal-case (name type-id))))

(defn- method-function-schema
  [{:keys [signature output]}]
  [:=> (into [:cat] signature) output])

(defn- operation-malli
  "malli models a `:function` as a set of DISTINCT ARITIES, so a method set that
   dispatches two same-arity signatures has no single function schema. Report
   that rather than fabricate one — the per-method `:=>` schemas always stand,
   and they are what the contract plans consume."
  [methods]
  (let [arities (mapv (comp count :signature) methods)]
    (if (apply distinct? arities)
      {:function-schema
       (registry/schema (into [:function] (map method-function-schema) methods))}
      {:function-schema nil
       :status :per-method
       :reason :malli.core/duplicate-arities})))

(defn- law-environment
  "Law environment for one dispatch call. `:input` aliases the first argument so
   single-argument laws stay portable; `:argN` addresses each position."
  [args output]
  (into {:args (vec args)
         :input (first args)
         :output output}
        (map-indexed (fn [position argument]
                       [(keyword (str "arg" position)) argument]))
        args))

(defn- method-relation
  "Relation projection in the arity hive-schemas' `contract-schema` will call it
   with: one argument for a single-argument method, the argument vector for a
   multi-argument one."
  [predicate arity]
  (when predicate
    (if (= 1 arity)
      (fn [input output] (predicate (law-environment [input] output)))
      (fn [args output] (predicate (law-environment args output))))))

(defn- positional?
  "True when `variable` addresses the argument vector or a position past the
   first: `:args`, `:arg1`, `:arg2`... `:arg0` is the first argument, which
   `:input` already names, so it does not make a law multi-argument."
  [variable]
  (let [label (name variable)]
    (and (nil? (namespace variable))
         (or (= "args" label)
             (and (str/starts-with? label "arg")
                  (some-> (parse-long (subs label 3)) pos?))))))

(defn law-relation
  "Relation projection for a law called outside any method, where no signature
   says how many arguments there are.

   The law's own `expression` decides. One that reads `:args` or `:arg1` and
   beyond takes `(fn [args output])` over the argument vector, the same shape a
   multi-argument method relation has, and refuses a non-sequential first
   argument: bound as a lone `:input` every position would read nil and the
   law would hold on a real violation. Any other law takes `(fn [input output])`."
  [expression predicate]
  (if (some positional? (expr/variables-in expression))
    (fn [args output]
      (when-not (sequential? args)
        (throw (ex-info "Law reads argument positions: call its relation with the argument vector"
                        {:error :hive-domain/relation-arity
                         :reads (into (sorted-set) (expr/variables-in expression))
                         :input args})))
      (predicate (law-environment args output)))
    (fn [input output] (predicate (law-environment [input] output)))))

(defn- triad-name
  [operation-id index multi?]
  (symbol (str (name operation-id)
               (when multi? (str "-method-" index))
               "-triad")))

(defn- law-name
  [law-id]
  (str (namespace law-id) "/" (name law-id)))

(def malli
  "Malli schemas plus the runtime validate/explain/coerce projections."
  {:facet/id :malli
   :facet/type
   (fn [{:keys [type/id]}]
     (let [bundle (derive/compile-op id)]
       {:malli {:schema (:schema bundle)
                :json-schema (:input-schema bundle)}
        :runtime (select-keys bundle
                              [:validate :explain :coerce :coerce->result])}))
   :facet/method
   (fn [{:keys [method]}]
     (let [{:keys [handler]} method
           function-schema (method-function-schema method)]
       {:malli {:function-schema (registry/schema function-schema)
                :=> (when handler
                      (list 'malli.core/=> handler function-schema))}}))
   :facet/operation
   (fn [{:keys [methods compiled multi?]}]
     {:malli (if multi?
               (operation-malli methods)
               (:malli (first compiled)))})})

(def typed-clojure
  "Typed Clojure types, aliases and annotation forms."
  {:facet/id :typed-clojure
   :facet/type
   (fn [{:keys [type/id]}]
     {:typed-clojure {:type (:type (derive/compile-op id))
                      :defalias (typed/defalias-form (alias-symbol id) id)}})
   :facet/method
   (fn [{:keys [method]}]
     (let [{:keys [handler]} method
           function-schema (method-function-schema method)]
       {:typed-clojure {:type (typed/schema->type function-schema)
                        :ann (when handler
                               (list 'typed.clojure/ann handler
                                     (typed/schema->type function-schema)))}}))
   :facet/operation
   (fn [{:keys [compiled multi?]}]
     {:typed-clojure (if multi?
                       {:type (cons 'typed.clojure/IFn
                                    (mapv #(get-in % [:typed-clojure :type])
                                          compiled))}
                       (:typed-clojure (first compiled)))})})

(def wire
  "Wire descriptors carried through from the type definitions."
  {:facet/id :wire
   :facet/type
   (fn [{:keys [definition]}]
     (when-let [descriptor (:wire definition)]
       {:wire descriptor}))})

(def hive-schemas
  "Per-method triad plans, and the relation projection they consume."
  {:facet/id :hive-schemas
   :facet/method
   (fn [{:keys [operation/id index multi? method law]}]
     (let [{:keys [signature output handler]} method
           arity (count signature)
           relation (method-relation (get-in law [:runtime :predicate]) arity)]
       {:runtime {:relation relation}
        :hive-schemas
        {:status :ready
         :name (triad-name id index multi?)
         :macro 'hive-schemas.test/deftriad-from-schema
         :subject handler
         :options {:in (if (= 1 arity) (first signature) (into [:cat] signature))
                   :out output
                   :relation (:law method)
                   :contract true}}}))})

(def sample
  "Marks a law as ready for sampling when supported by the sampler."
  {:facet/id :sample
   :facet/law
   (fn [{:keys [law]}]
     (when-not (#{:leads-to :always-eventually} (:kind law))
       {:sample {:status :ready :backend :hive-test}}))})

(defn binding-methods
  "Every method in `domain` whose `:law` is `law-id`, in operation-id order."
  [domain law-id]
  (into []
        (comp (mapcat (comp :methods val))
              (filter #(= law-id (:law %))))
        (sort-by key (:operations domain))))

(defn- law-typings
  "Every way the variables of `law` are typed, one parameter -> type-id map per
   use: by the signature of each method that binds it, and by the state and
   input of the transition it is checked on, in every machine that declares
   one. The type at a use wins over the law's own `:params`, which are all
   there is for a law nothing uses."
  [domain {:keys [params checked-on]} methods]
  (let [transition (:transition checked-on)
        steps (when transition
                (for [machine (vals (:machines domain))
                      :let [declared (get-in machine [:transitions transition])]
                      :when declared]
                  (law-parameter/step-types machine declared)))]
    (or (seq (map #(merge params %) (concat (map bounds/method-params methods) steps)))
        [params])))

(def ansatz
  "Proof obligations lowered from laws, and carried onto the methods they bind.

   One theorem stands for a law at all its uses, so a path is bounded over
   every typing of the law (`law-typings`, `bounds/of-typings`): over one
   method's alone it would say nothing of a transition that takes more. Under
   every typing each path must be an integer or a member of the encoding the
   law is lowered with, else the law is refused (`bounds/type-refusal`): the
   kernel knows of no other value. The temporal scope of leads-to and
   recurrence cannot be proved by lowering a single state expression."
  {:facet/id :ansatz
   :facet/law
   (fn [{:keys [domain law expression] law-id :law/id}]
     (let [methods (when (= :relation (:kind law))
                     (binding-methods domain law-id))
           types (bounds/raised (:types domain))
           paths (expr/read-paths expression)
           ;; A relation's variables are typed per method; only declared
           ;; parameters are encoded, so every method agrees on the table.
           encodings (bounds/encodings types (:params law) paths)
           typings (law-typings domain law methods)
           refusal (or (expr/ansatz-refusal expression)
                       (some #(bounds/type-refusal types % encodings paths) typings))]
       {:ansatz (cond-> {:status (if (and (not (#{:leads-to :always-eventually}
                                                  (:kind law)))
                                          (nil? refusal))
                                   :ready-to-lower
                                   :unsupported)
                         :backend :ansatz
                         :operators (expr/operators-in expression)
                         :obligation expression
                         :bounds (bounds/of-typings types typings paths)}
                  (seq encodings) (assoc :encodings encodings)
                  refusal (assoc :refusal refusal))}))
   :facet/method
   (fn [{:keys [domain method law]}]
     (when-let [obligation (:ansatz law)]
       {:ansatz (if (= :relation (:kind law))
                  (assoc obligation :bounds
                         (bounds/of-methods (:types domain) (:params law) [method]
                                            (ansatz/paths (:obligation obligation))))
                  obligation)}))
   ;; A machine with declared transitions carries the inductive obligations of
   ;; its invariants (the initial state and one step per transition and input)
   ;; and the ranking obligations of its temporal laws.
   :facet/machine
   (fn [{:keys [domain machine laws] machine-id :machine/id}]
     (let [safety (inductive/obligations (:types domain) machine-id machine laws)
           ranking (liveness/obligations domain machine-id machine laws)
           obligations (oid/distinct-index safety ranking)]
       (when (seq obligations)
         {:ansatz {:backend :ansatz
                   :kind :inductive
                   :obligations obligations}})))})

(def stateful
  "hive-test stateful command plans for a machine."
  {:facet/id :stateful
   :facet/machine
   (fn [{:keys [machine]}]
     (let [{:keys [initial commands invariants]} machine]
       {:hive-test.stateful {:status :ready-to-lower
                             :initial initial
                             :commands commands
                             :invariants invariants}}))})

(def recife
  "Recife model drafts and component plans. Only a machine with declared
   transitions supplies the moves for a derived explorer."
  {:facet/id :recife
   :facet/machine
   (fn [{:keys [machine/id machine laws operations]}]
     (let [property (fn [law-id]
                      (let [law (get laws law-id)]
                        (merge {:id law-id
                                :name (law-name law-id)
                                :predicate (get-in law [:runtime :predicate])}
                               (select-keys law [:kind :expression :antecedent]))))
           command (fn [[key {:keys [operation] :as declaration}]]
                     [key (assoc (select-keys declaration [:input :operation :doc])
                                 :methods
                                 (mapv #(select-keys % [:signature :output :handler])
                                       (get-in operations [operation :methods])))])]
       {:recife
        {:status (if (seq (:transitions machine)) :ready-to-lower :needs-components)
         :model-spec-draft {:name id
                            :init-state (:initial machine)
                            :components []
                            :safety (mapv law-name (:invariants machine))
                            :liveness (mapv law-name (:liveness machine))}
         :plan (cond-> {:state (:state machine)
                        :initial (:initial machine)
                        :transitions (:transitions machine)
                        :commands (into {} (map command) (:commands machine))
                        :invariants (mapv property (:invariants machine))
                        :liveness (mapv property (:liveness machine))}
                 (contains? machine :terminal) (assoc :terminal (:terminal machine)))}}))})

(defn- signature-accepts?
  [signature]
  (let [validators (mapv #(:validate (derive/compile-op %)) signature)
        arity (count signature)]
    (fn [args]
      (and (= arity (count args))
           (every? identity (map (fn [validate argument] (validate argument))
                                 validators args))))))

(def dispatch
  "A runtime dispatcher: the first method whose signature accepts the arguments."
  {:facet/id :dispatch
   :facet/operation
   (fn [{:keys [compiled]}]
     (let [table (mapv (juxt #(signature-accepts? (:signature %)) identity)
                       compiled)]
       {:runtime {:dispatch (fn [args]
                              (some (fn [[accepts? method]]
                                      (when (accepts? args) method))
                                    table))}}))})

(def defaults
  "Every facet hive-domain ships, by id."
  {:malli malli
   :typed-clojure typed-clojure
   :wire wire
   :hive-schemas hive-schemas
   :sample sample
   :ansatz ansatz
   :stateful stateful
   :recife recife
   :dispatch dispatch})

(def default-selection
  "Facets selected when a project names none.

   Everything except `:dispatch`, which builds validators eagerly and is opted
   into rather than inherited."
  [:malli :typed-clojure :wire :hive-schemas :sample :ansatz :stateful :recife])

(def law-scoped
  "Facet ids a law governs through its own `:targets`."
  #{:sample :ansatz :stateful :recife})

(defn select
  "Ordered facet values for `ids`, resolved against `registry`.

   Nil `ids` selects `default-selection`."
  ([ids] (select ids defaults))
  ([ids registry]
   (mapv (fn [id]
           (or (get registry id)
               (throw (ex-info "Unknown facet"
                               {:error :hive-domain.facet/unknown
                                :facet id
                                :known (vec (sort (keys registry)))}))))
         (or (seq ids) default-selection))))

(defn for-law
  "The facets that apply to `law`.

   A law-scoped facet applies only when the law also declares it in `:targets`,
   so a project widening its selection never grants a law a target it withheld."
  [facets law]
  (let [targets (set (:targets law))]
    (filterv (fn [{id :facet/id}]
               (or (not (contains? law-scoped id))
                   (contains? targets id)))
             facets)))

(defn merge-projection
  "Merge two projections, merging their nested maps one level down."
  [a b]
  (merge-with (fn [x y] (if (and (map? x) (map? y)) (merge x y) y)) a b))

(defn project
  "Fold every facet's `subject-key` projection over `context`.

   Returns `[projection ids]` — the merged contribution and the ids of the
   facets that actually contributed one."
  [facets subject-key context]
  (reduce (fn [[projection ids] facet]
            (if-let [projector (get facet subject-key)]
              (let [contribution (projector context)]
                (if (seq contribution)
                  [(merge-projection projection contribution)
                   (conj ids (:facet/id facet))]
                  [projection ids]))
              [projection ids]))
          [{} []]
          facets))
