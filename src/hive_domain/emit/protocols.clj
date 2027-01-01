(ns hive-domain.emit.protocols
  "Emit one Clojure namespace of ports from the proto services of a DomainSpec.

   One defprotocol per proto service, one method per RPC.

     Collect   collect-services   the services of a spec, as data
     Promote   promote-plan       validate + normalize into a ProtocolPlan
     Pipeline  render             resolve the backend, render source
     Boundary  emit!              read the module, write the .cljc

   Only emit! touches the filesystem. render resolves its backend through
   hive-domain.emit.protocols.port. The ProtocolPlan is a closed Malli schema."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [hive-domain.emit.protocols.port :as port]
            [hive-domain.fs :as fs]
            [hive-domain.module :as module]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def default-backend
  "The backend a plan uses when none is named: the zero-dependency native one."
  :native)

;; -----------------------------------------------------------------------------
;; The closed ProtocolPlan
;; -----------------------------------------------------------------------------

(def MethodPlan
  "One RPC of a service, as the emitter plans it.

   :method is the proto method name as declared (ListOwnListings); :fn-sym is
   the Clojure symbol it is emitted under, which is the backend's decision;
   :input and :output are the DomainSpec type ids of the request and response
   messages."
  [:map {:closed true}
   [:method :string]
   [:id :qualified-keyword]
   [:fn-sym :symbol]
   [:input :qualified-keyword]
   [:output :qualified-keyword]
   [:doc :string]])

(def ServicePlan
  "One proto service, as the emitter plans it: one segregated port."
  [:map {:closed true}
   [:service :string]
   [:package :string]
   [:id :qualified-keyword]
   [:protocol-sym :symbol]
   [:doc :string]
   [:methods [:vector {:min 1} MethodPlan]]])

(def ProtocolPlan
  "Everything a backend needs to render one protocols namespace.

   :source-namespace is the namespace the services came from, kept so the
   emitted file can name its origin; :namespace is the namespace it is written
   to. :services is sorted by service id and each service's methods by method
   id, so two runs of the same spec render byte-identical source."
  [:map {:closed true}
   [:namespace :symbol]
   [:source-namespace {:optional true} [:maybe :symbol]]
   [:backend :keyword]
   [:services [:vector ServicePlan]]])

(defn plan-valid?
  "True when plan conforms to the closed ProtocolPlan schema."
  [plan]
  (m/validate ProtocolPlan plan))

(defn plan-explain
  "Malli explanation for a malformed plan, else nil."
  [plan]
  (m/explain ProtocolPlan plan))

;; -----------------------------------------------------------------------------
;; Collect
;; -----------------------------------------------------------------------------

(def rpc-doc-prefix
  "The prefix hive-domain.proto writes into an operation's doc string."
  "Proto RPC ")

(defn- doc-service
  "The service name a :doc of the form 'Proto RPC Service/Method.' names, else
   nil.

   This is the fallback collect-services groups by when a spec carries no
   :metadata :proto/services: the doc hive-domain.proto writes for an operation
   is the only record of its service left in :operations."
  [doc]
  (when (and (string? doc) (str/starts-with? doc rpc-doc-prefix))
    (let [rest (subs doc (count rpc-doc-prefix))
          slash (str/index-of rest "/")]
      (when slash
        (not-empty (subs rest 0 slash))))))

(defn- doc-method
  "The RPC name a :doc of the form 'Proto RPC Service/Method.' names, else nil."
  [doc]
  (when (doc-service doc)
    (let [rest (subs doc (inc (str/index-of doc "/")))]
      (not-empty (cond-> rest
                   (str/ends-with? rest ".") (subs 0 (dec (count rest))))))))

(defn- operation-method
  "The first method of an operation, in the shape :proto/services holds.

   A proto RPC is single-dispatch, so a generated operation carries exactly one
   method; its :signature is the request type. :method is the RPC name parsed
   from the doc's \"Service/Method\" tail, nil when the doc has none."
  [operation-id operation]
  (when-let [method (first (:methods operation))]
    (let [input (first (:signature method))
          rpc (doc-method (or (:doc method) (:doc operation)))]
      (when (and (qualified-keyword? input) (qualified-keyword? (:output method))
                 rpc)
        {:method rpc
         :id operation-id
         :input input
         :output (:output method)
         :streaming? (boolean (:streaming? method))}))))

(defn- services-from-operations
  "Group :operations by the service named in their :doc.

   The fallback path: it recovers the same per-service view :proto/services
   holds directly, for a spec whose metadata predates that key. A service
   carries the package of its first operation's id; a method carries the RPC
   name parsed from the doc."
  [spec]
  (->> (:operations spec)
       (keep (fn [[operation-id operation]]
               (when-let [method (operation-method operation-id operation)]
                 (when-let [service (doc-service (or (:doc method)
                                                     (:doc operation)))]
                   [service method]))))
       (sort-by (comp str first))
       (reduce (fn [services [service method]]
                 (update services service (fnil conj []) method))
               (sorted-map))
       (map (fn [[service methods]]
              (let [package (namespace (:id (first methods)))]
                {:service service
                 :package package
                 :id (keyword package (port/kebab-case service))
                 :methods (vec methods)})))
       vec))

(defn- spec-services
  "The raw services of spec.

   :metadata :proto/services when present, else the services grouped back out
   of :operations. A hand-built :proto/services may hold a service with no
   RPC; `service-plan` drops it."
  [spec]
  (or (not-empty (get-in spec [:metadata :proto/services]))
      (services-from-operations spec)))

(defn collect-services
  "Collect: the proto services of spec, as raw data.

   Reads (get-in spec [:metadata :proto/services]), falling back to grouping
   :operations by the service name parsed from :doc when it is absent."
  [spec]
  (spec-services spec))

;; -----------------------------------------------------------------------------
;; Promote
;; -----------------------------------------------------------------------------

(defn- refuse!
  [message data]
  (throw (ex-info message data)))

(defn- collision!
  "Refuse a symbol two planned things would both define."
  [kind symbol sites]
  (refuse! (str "Protocol " (name kind) " collides: " symbol)
           {:error :hive-domain.emit.protocols/collision
            :kind kind
            :symbol symbol
            :sites (vec (sort (distinct sites)))}))

(defn- streaming!
  [service method]
  (refuse! (str "Streaming proto RPC is not supported: " service "/" method)
           {:error :hive-domain.emit.protocols/streaming-rpc
            :service service
            :method method}))

(def special-forms
  "The Clojure special-form names, which resolve to the special form and not to
   a var when called unqualified."
  #{"do" "new" "if" "def" "quote" "recur" "let*" "fn*" "loop*" "try" "catch"
    "finally" "throw" "var" "monitor-enter" "monitor-exit" "set!"})

(def namespace-forms
  "The clojure.core names `:refer-clojure :exclude` cannot remove."
  #{"ns" "in-ns"})

(def literal-names
  "Names the reader reads as a literal, never as a symbol a def can name."
  #{"nil" "true" "false"})

(def ^:private name-rules
  "[refusal predicate description], in order: the first a symbol's text meets
   names why no def can carry it."
  [[:hive-domain.emit.protocols/blank-name str/blank? "is blank"]
   [:hive-domain.emit.protocols/literal-name literal-names "reads as a literal"]
   [:hive-domain.emit.protocols/special-form-name special-forms "is a Clojure special form"]
   [:hive-domain.emit.protocols/namespace-form-name namespace-forms "is a namespace form"]
   [:hive-domain.emit.protocols/class-name #(port/class-name? (symbol %)) "names a java.lang class"]])

(def ^:private proto-identifier
  "What the name of a service or an RPC looks like in a proto file."
  #"[A-Za-z_][A-Za-z0-9_]*")

(defn- check-name!
  "Refuse, typed, a `kind` (:service or :method) whose symbol `text` no emitted
   def can carry (blank, a literal, a special form, a namespace form or a
   default-import class name), or whose own name is no proto identifier."
  [kind service method text]
  (when-let [[error _ description]
             (or (some #(when ((second %) text) %) name-rules)
                 (when-not (re-matches proto-identifier (str (or method service)))
                   [:hive-domain.emit.protocols/invalid-name nil "has a name no proto file can hold"]))]
    (refuse! (str (str/capitalize (name kind)) " symbol " (pr-str text)
                  " of service " service " " description)
             {:error error
              :kind kind
              :service service
              :method (some-> method str)
              :symbol (symbol text)})))

(defn- ensure-unique!
  "Refuse when symbols (each [symbol site]) names one symbol twice."
  [kind symbols]
  (let [collisions (->> symbols
                        (group-by first)
                        (filter (fn [[_ entries]] (> (count entries) 1)))
                        (sort-by key))]
    (doseq [[symbol entries] collisions]
      (collision! kind symbol (map second entries)))))

(defn- method-plan
  "The MethodPlan for one raw method of a service.

   A streaming RPC is refused: a defprotocol method is a single call, and
   silently dropping the stream would change the port's contract."
  [backend service raw]
  (let [method-name (:method raw)
        id (:id raw)
        fn-text (str (port/method-symbol backend method-name))
        fn-sym (symbol fn-text)]
    (when (:streaming? raw)
      (streaming! (:service service) method-name))
    (check-name! :method (:service service) method-name fn-text)
    (when-not (and (qualified-keyword? id)
                   (qualified-keyword? (:input raw))
                   (qualified-keyword? (:output raw)))
      (refuse! (str "Service " (:service service) " method " method-name
                    " is not a typed single-dispatch RPC")
               {:error :hive-domain.emit.protocols/malformed-service
                :service (:service service)
                :method method-name
                :method-id id}))
    {:method method-name
     :id id
     :fn-sym fn-sym
     :input (:input raw)
     :output (:output raw)
     :doc (str "Call " (:service service) " RPC " method-name ".")}))

(defn- blank-package!
  [service]
  (refuse! (str "Service " service " declares no proto package")
           {:error :hive-domain.emit.protocols/no-package
            :service service}))

(defn- service-plan
  "The ServicePlan for one raw service, or nil when it declares no method.

   A service with no RPC yields no protocol. A service with no proto package
   is refused (:no-package); a service whose name is a java.lang class is
   refused (:class-name)."
  [backend raw]
  (let [methods (vec (:methods raw))]
    (when (seq methods)
      (let [service (:service raw)
            id (:id raw)
            package (or (:package raw) (namespace id))]
        (when (str/blank? package) (blank-package! service))
        (check-name! :service service nil (str service))
        {:service service
         :package package
         :id id
         :protocol-sym (symbol service)
         :doc (str "The " service " port: " (count methods)
                   " RPC(s) of package " package ".")
         :methods (mapv #(method-plan backend raw %) methods)}))))

(defn- all-symbols
  "Every symbol `services` would define in the emitted namespace, as
   [symbol origin]: each method symbol, each protocol symbol and each def name
   `backend` reserves."
  [backend services]
  (concat
   (mapcat (fn [service]
             (cons [(:protocol-sym service) (str (:id service))]
                   (map (fn [method]
                          [(:fn-sym method)
                           (str (:id method) " of " (:id service))])
                        (:methods service))))
           services)
   (map (fn [symbol] [symbol (str "reserved def " symbol)])
        (port/reserved-symbols backend))))

(def ^:private namespace-name-pattern
  #"[A-Za-z_][A-Za-z0-9_*+!?<>=-]*(\.[A-Za-z_][A-Za-z0-9_*+!?<>=-]*)*")

(defn- ensure-namespace-name!
  "Refuse a symbol that is not a plain dotted namespace name."
  [key symbol]
  (when-not (and (simple-symbol? symbol)
                 (re-matches namespace-name-pattern (str symbol)))
    (refuse! (str "Invalid " (name key) ": " (pr-str (str symbol)))
             {:error :hive-domain.emit.protocols/invalid-namespace
              :key key
              :symbol (str symbol)})))

(defn promote-plan
  "Promote: validate and normalize spec into a closed ProtocolPlan.

   opts carries :namespace (the namespace to emit, REQUIRED), :backend (default
   :native) and :source-namespace (the spec's own namespace, for provenance).
   Refuses, with a typed ex-info, a protocol-symbol collision, a method-symbol
   collision and a streaming RPC; sorts services by id and methods by id so the
   plan is deterministic."
  [spec opts]
  (let [backend (or (:backend opts) default-backend)
        namespace (:namespace opts)]
    (when-not (keyword? backend)
      (refuse! (str "promote-plan requires a keyword :backend, got " (pr-str backend))
               {:error :hive-domain.emit.protocols/no-backend
                :backend backend}))
    (when-not (symbol? namespace)
      (refuse! (str "promote-plan requires a :namespace symbol, got "
                    (pr-str namespace))
               {:error :hive-domain.emit.protocols/no-namespace
                :namespace namespace}))
    (ensure-namespace-name! :namespace namespace)
    (when (:source-namespace opts)
      (ensure-namespace-name! :source-namespace (:source-namespace opts)))
    (let [services (->> (spec-services spec)
                        (keep #(service-plan backend %))
                        (sort-by :id)
                        vec)]
      (when (empty? services)
        (refuse! "The DomainSpec declares no proto service to emit"
                 {:error :hive-domain.emit.protocols/no-services
                  :domain-id (:domain/id spec)}))
      (ensure-unique! :service (map (juxt :protocol-sym :id) services))
      (ensure-unique! :method (all-symbols backend services))
      (let [plan {:namespace namespace
                  :backend backend
                  :services services}
            plan (cond-> plan
                   (:source-namespace opts)
                   (assoc :source-namespace (:source-namespace opts)))]
        (when-not (plan-valid? plan)
          (refuse! (str "Internal error: promoted plan does not validate: "
                        (pr-str (plan-explain plan)))
                   {:error :hive-domain.emit.protocols/invalid-plan
                    :explain (plan-explain plan)}))
        plan))))

;; -----------------------------------------------------------------------------
;; Pipeline
;; -----------------------------------------------------------------------------

(defn render
  "Pipeline: resolve the backend for spec and render its namespace.

   Pure: it resolves the IProtocolBackend through port/resolve-backend (default
   :native) and returns {:namespace :backend :services :source}, touching
   nothing. The backend is resolved, never named, so this namespace depends on
   the PORT (DIP)."
  [spec opts]
  (let [backend (port/resolve-backend (or (:backend opts) default-backend))
        plan (promote-plan spec (assoc opts :backend (port/backend-id backend)))]
    {:namespace (:namespace plan)
     :backend (port/backend-id backend)
     :services (count (:services plan))
     :source (port/render-namespace backend plan)}))

;; -----------------------------------------------------------------------------
;; Boundary
;; -----------------------------------------------------------------------------

(defn target-namespace
  "Namespace the protocols are emitted to.

   <:namespace>.protocols unless the module names one under
   :protocols :namespace."
  [{:keys [config]}]
  (or (get-in config [:protocols :namespace])
      (symbol (str (:namespace config) ".protocols"))))

(defn target-backend
  "Backend a module selects: :protocols :backend, else default-backend."
  [{:keys [config]}]
  (or (get-in config [:protocols :backend]) default-backend))

(defn emit!
  "Boundary: read module, render its protocols namespace, write it.

   Reads the emitted DomainSpec as data (no classpath needed), renders, and
   writes .cljc under the module's output directory. opts may override
   :namespace and :backend; by default they come from the module's
   domain-gen.edn (:protocols {:namespace .. :backend ..}). Returns a summary
   {:module :namespace :backend :services :output-file}."
  ([module] (emit! module {}))
  ([module opts]
   (let [spec (module/read-spec module)
         target-ns (or (:namespace opts) (target-namespace module))
         backend (or (:backend opts) (target-backend module))
         rendered (render spec {:namespace target-ns
                                :backend backend
                                :source-namespace (:namespace (:config module))})
         file (io/file (module/output-dir module)
                       (str (fs/namespace-path target-ns) ".cljc"))]
     {:module (:name module)
      :namespace target-ns
      :backend (:backend rendered)
      :services (:services rendered)
      :output-file (fs/write-text! file (:source rendered))})))

(m/=> plan-valid? [:=> [:cat :any] :boolean])
(m/=> plan-explain [:=> [:cat :any] [:maybe :map]])
(m/=> collect-services [:=> [:cat :map] [:sequential :map]])
(m/=> promote-plan [:=> [:cat :map :map] :map])
(m/=> render [:=> [:cat :map :map] :map])
(m/=> target-namespace [:=> [:cat :map] :symbol])
(m/=> target-backend [:=> [:cat :map] :keyword])
(m/=> emit! [:function
             [:=> [:cat :map] :map]
             [:=> [:cat :map :map] :map]])
