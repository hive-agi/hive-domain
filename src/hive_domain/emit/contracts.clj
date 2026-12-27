(ns hive-domain.emit.contracts
  "Emit one Clojure namespace of port CONTRACTS from the proto services of a
   DomainSpec.

   A proto RPC is a Hoare triple waiting to be read: its request type is the
   precondition, its response type is the postcondition, and the port method
   is the work between them. `hive-domain.emit.protocols` emits the port; this
   emitter emits what holds an implementation to it (correctness by
   construction), as a sibling namespace that requires only that port:

     def       rpc-contracts        every triple, as data, keyed by method id
     reify     checked-<service>    a decorator: the port, with both conditions
                                    held on every call
     defrecord <Service>Fns         the port over a map of functions
     defn      <service>            its TOTAL constructor: a missing or unknown
                                    RPC is refused when the port is built
     defmulti  invoke               call an RPC by its method id (a router)
     defmulti  checked, from-fns    the two constructors, by service id

   The emitted namespace validates nothing by itself and requires no schema
   library: the validator is INJECTED, a `(fn [type value])` answering nil
   when `value` conforms to DomainSpec type `type` and a problem otherwise.
   `hive-domain.contract/validator` builds one from a spec.

   Strata (CPPB): the service plan is `hive-domain.emit.protocols/promote-plan`
   (one plan, two renderings); this namespace adds promote-plan for the names
   it introduces, render, and the boundary emit!."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [hive-domain.emit.protocols :as protocols]
            [hive-domain.emit.protocols.port :as port]
            [hive-domain.fs :as fs]
            [hive-domain.module :as module]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; -----------------------------------------------------------------------------
;; The closed ContractPlan
;; -----------------------------------------------------------------------------

(def ServiceContract
  "One planned service and the symbols its contract forms are emitted under."
  [:map {:closed true}
   [:service protocols/ServicePlan]
   [:checked-sym :symbol]
   [:constructor-sym :symbol]
   [:record-sym :symbol]])

(def ContractPlan
  "Everything needed to render one contracts namespace.

   :protocols-namespace is the namespace the ports were emitted to, which the
   contracts namespace requires; :backend is the backend those ports were
   rendered by, because it decided the method symbols."
  [:map {:closed true}
   [:namespace :symbol]
   [:protocols-namespace :symbol]
   [:source-namespace {:optional true} [:maybe :symbol]]
   [:backend :keyword]
   [:services [:vector {:min 1} ServiceContract]]])

(defn plan-valid?
  "True when `plan` conforms to the closed ContractPlan schema."
  [plan]
  (m/validate ContractPlan plan))

(defn plan-explain
  "Malli explanation for a malformed plan, else nil."
  [plan]
  (m/explain ContractPlan plan))

;; -----------------------------------------------------------------------------
;; Promote
;; -----------------------------------------------------------------------------

(def reserved-symbols
  "Symbols the emitted namespace defines itself; no service may take one."
  '#{rpc-contracts hold! total! invoke checked from-fns})

(defn- refuse!
  [message data]
  (throw (ex-info message data)))

(defn- service-contract
  [service]
  (let [kebab (port/kebab-case (:service service))]
    {:service service
     :checked-sym (symbol (str "checked-" kebab))
     :constructor-sym (symbol kebab)
     :record-sym (symbol (str (:service service) "Fns"))}))

(defn- ensure-unique!
  "Refuse a symbol two emitted forms would both define, or a reserved one."
  [contracts]
  (let [sites (mapcat (fn [{:keys [service checked-sym constructor-sym record-sym]}]
                        (map (fn [sym] [sym (:id service)])
                             [checked-sym constructor-sym record-sym]))
                      contracts)]
    (doseq [[sym entries] (sort-by (comp str key) (group-by first sites))]
      (when (or (> (count entries) 1) (reserved-symbols sym))
        (refuse! (str "Contract symbol collides: " sym)
                 {:error :hive-domain.emit.contracts/collision
                  :symbol sym
                  :sites (vec (sort (distinct (map second entries))))})))))

(defn promote-plan
  "Promote: validate and normalize `spec` into a closed ContractPlan.

   `opts` carries `:namespace` and `:protocols-namespace` (both REQUIRED),
   `:backend` (default `:native`) and `:source-namespace`. The services are the
   ones `hive-domain.emit.protocols/promote-plan` plans for the same backend,
   so a contract can never name a method its port does not declare."
  [spec opts]
  (let [{:keys [namespace protocols-namespace]} opts]
    (when-not (symbol? namespace)
      (refuse! (str "promote-plan requires a :namespace symbol, got "
                    (pr-str namespace))
               {:error :hive-domain.emit.contracts/no-namespace
                :namespace namespace}))
    (when-not (symbol? protocols-namespace)
      (refuse! (str "promote-plan requires a :protocols-namespace symbol, got "
                    (pr-str protocols-namespace))
               {:error :hive-domain.emit.contracts/no-protocols-namespace
                :protocols-namespace protocols-namespace}))
    (let [ports (protocols/promote-plan
                 spec {:namespace protocols-namespace
                       :backend (or (:backend opts) protocols/default-backend)})
          contracts (mapv service-contract (:services ports))
          _ (ensure-unique! contracts)
          plan (cond-> {:namespace namespace
                        :protocols-namespace protocols-namespace
                        :backend (:backend ports)
                        :services contracts}
                 (:source-namespace opts)
                 (assoc :source-namespace (:source-namespace opts)))]
      (when-not (plan-valid? plan)
        (refuse! (str "Internal error: promoted plan does not validate: "
                      (pr-str (plan-explain plan)))
                 {:error :hive-domain.emit.contracts/invalid-plan
                  :explain (plan-explain plan)}))
      plan)))

;; -----------------------------------------------------------------------------
;; Pipeline
;; -----------------------------------------------------------------------------

(defn- port-sym
  "`sym` qualified by the alias the contracts namespace requires its ports as."
  [sym]
  (symbol "port" (name sym)))

(defn- contracts-form
  [plan]
  (list 'def 'rpc-contracts
        "Method id -> its triple: the type a call :requires and the type it :ensures."
        (into (sorted-map)
              (for [{:keys [service]} (:services plan)
                    method (:methods service)]
                [(:id method) {:service (:id service)
                               :method (:method method)
                               :fn (list 'quote (:fn-sym method))
                               :requires (:input method)
                               :ensures (:output method)}]))))

(def ^:private support-forms
  ['(defn hold!
      "Hold `value` to DomainSpec type `type` on behalf of `method`.

   `validator` answers nil when the value conforms and a problem otherwise. A
   problem is a contract violation: `phase` says which side broke it,
   `:requires` the caller and `:ensures` the implementation. Returns `value`."
      [validator phase method type value]
      (when-let [problem (validator type value)]
        (throw (ex-info (str "Contract " (name phase) " of " method
                             " is violated: the value is not a " type)
                        {:error (keyword "hive-domain.contract" (name phase))
                         :phase phase
                         :method method
                         :type type
                         :problem problem
                         :value value})))
      value)
   '(defn total!
      "Refuse a function map that is not exactly the RPCs of `service`."
      [service expected fns]
      (let [given (set (keys fns))
            missing (vec (sort (remove given expected)))
            unknown (vec (sort (remove (set expected) given)))
            not-fns (vec (sort (keep (fn [[k f]] (when-not (ifn? f) k)) fns)))]
        (when (or (seq missing) (seq unknown) (seq not-fns))
          (throw (ex-info (str "The functions given for " service
                               " are not exactly its RPCs")
                          {:error :hive-domain.contract/partial-port
                           :service service
                           :missing missing
                           :unknown unknown
                           :not-functions not-fns})))
        fns))])

(defn- checked-method
  [method]
  (let [{:keys [fn-sym id input output]} method]
    (list fn-sym '[_ request]
          (list 'hold! 'validator :requires id input 'request)
          (list 'let ['result (list (port-sym fn-sym) 'impl 'request)
                      'response '(response-of result)]
                (list 'when '(some? response)
                      (list 'hold! 'validator :ensures id output 'response))
                'result))))

(defn- checked-form
  [{:keys [service checked-sym]}]
  (list 'defn checked-sym
        (str "The " (:service service) " port over `impl`, held to its contract.\n\n"
             "   Every call holds the request to the type its RPC requires and the\n"
             "   response to the type it ensures, through `validator`. `response-of`\n"
             "   reads the response message out of what `impl` returned (default\n"
             "   identity); when it answers nil there is no response to hold.")
        (list '[impl validator] (list checked-sym 'impl 'validator 'identity))
        (list '[impl validator response-of]
              (list* 'reify (port-sym (:protocol-sym service))
                     (map checked-method (:methods service))))))

(defn- fns-record-form
  [{:keys [service record-sym]}]
  (list* 'defrecord record-sym (mapv :fn-sym (:methods service))
         (port-sym (:protocol-sym service))
         (map (fn [{:keys [fn-sym]}]
                (list fn-sym '[_ request] (list fn-sym 'request)))
              (:methods service))))

(defn- constructor-form
  [{:keys [service constructor-sym record-sym]}]
  (let [expected (mapv (comp keyword :fn-sym) (:methods service))]
    (list 'defn constructor-sym
          (str "The " (:service service) " port over `fns`, a map of one function\n"
               "   of the request per RPC: " (str/join ", " expected) ".\n"
               "   Total by construction: a missing or unknown RPC is refused here.")
          '[fns]
          (list (symbol (str "map->" record-sym))
                (list 'total! (:id service) expected 'fns)))))

(def ^:private dispatch-forms
  ['(defmulti invoke
      "Call the RPC `method` (a method id of rpc-contracts) on `impl`.

   OPEN: this is the router a transport dispatches through, and an RPC this
   namespace does not know is one `defmethod` away."
      (fn [_impl method _request] method))
   '(defmethod invoke :default
      [_impl method _request]
      (throw (ex-info (str "No RPC is registered under " method)
                      {:error :hive-domain.contract/unknown-rpc
                       :method method})))
   '(defmulti checked
      "The port of `service` (a service id) over `impl`, held to its contract."
      (fn [service _impl _validator] service))
   '(defmethod checked :default
      [service _impl _validator]
      (throw (ex-info (str "No port is registered under " service)
                      {:error :hive-domain.contract/unknown-service
                       :service service})))
   '(defmulti from-fns
      "The port of `service` (a service id) over a map of functions."
      (fn [service _fns] service))
   '(defmethod from-fns :default
      [service _fns]
      (throw (ex-info (str "No port is registered under " service)
                      {:error :hive-domain.contract/unknown-service
                       :service service})))])

(defn- invoke-methods
  [plan]
  (for [{:keys [service]} (:services plan)
        {:keys [id fn-sym]} (:methods service)]
    (list 'defmethod 'invoke id '[impl _method request]
          (list (port-sym fn-sym) 'impl 'request))))

(defn- service-methods
  [{:keys [service checked-sym constructor-sym]}]
  [(list 'defmethod 'checked (:id service) '[_service impl validator]
         (list checked-sym 'impl 'validator))
   (list 'defmethod 'from-fns (:id service) '[_service fns]
         (list constructor-sym 'fns))])

(defn- header
  [plan]
  (str ";; Generated by hive-domain.emit.contracts. Do not edit.\n"
       ";; Re-run `clojure -M:domain contracts`.\n"
       "\n"
       "(ns " (:namespace plan) "\n"
       "  \"The contract of every port, and what holds an implementation to it.\n"
       "\n"
       (when-let [source (:source-namespace plan)]
         (str "   Services of " source ".\n"))
       "   Each RPC is a triple: its request type is the precondition and its\n"
       "   response type the postcondition. Requires only the ports; the\n"
       "   validator is injected, so no schema library is required here.\"\n"
       "  (:require [" (:protocols-namespace plan) " :as port]))\n"))

(defn render-source
  "Source text for the contracts namespace of `plan`."
  [plan]
  (str (header plan)
       "\n"
       (str/join "\n\n"
                 (map fs/code-str
                      (concat [(contracts-form plan)]
                              support-forms
                              (mapcat (juxt checked-form
                                            fns-record-form
                                            constructor-form)
                                      (:services plan))
                              dispatch-forms
                              (invoke-methods plan)
                              (mapcat service-methods (:services plan)))))
       "\n"))

(defn render
  "Pipeline: promote `spec` and render its contracts namespace. Pure; returns
   `{:namespace :protocols-namespace :backend :services :source}`."
  [spec opts]
  (let [plan (promote-plan spec opts)]
    {:namespace (:namespace plan)
     :protocols-namespace (:protocols-namespace plan)
     :backend (:backend plan)
     :services (count (:services plan))
     :source (render-source plan)}))

;; -----------------------------------------------------------------------------
;; Boundary
;; -----------------------------------------------------------------------------

(defn target-namespace
  "Namespace the contracts are emitted to: `<:namespace>.contracts` unless the
   module names one under `:contracts :namespace`."
  [{:keys [config]}]
  (or (get-in config [:contracts :namespace])
      (symbol (str (:namespace config) ".contracts"))))

(defn emit!
  "Boundary: read `module`, render its contracts namespace, write it.

   The ports it requires are the ones `hive-domain.emit.protocols/emit!` writes
   for the same module, so the namespace and backend come from the module's
   `:protocols` configuration. Returns
   `{:module :namespace :protocols-namespace :backend :services :output-file}`."
  ([module] (emit! module {}))
  ([module opts]
   (let [spec (module/read-spec module)
         target-ns (or (:namespace opts) (target-namespace module))
         rendered (render spec {:namespace target-ns
                                :protocols-namespace
                                (or (:protocols-namespace opts)
                                    (protocols/target-namespace module))
                                :backend (or (:backend opts)
                                             (protocols/target-backend module))
                                :source-namespace (:namespace (:config module))})
         file (io/file (module/output-dir module)
                       (str (fs/namespace-path target-ns) ".cljc"))]
     (assoc (dissoc rendered :source)
            :module (:name module)
            :output-file (fs/write-text! file (:source rendered))))))

(m/=> plan-valid? [:=> [:cat :any] :boolean])
(m/=> plan-explain [:=> [:cat :any] [:maybe :map]])
(m/=> promote-plan [:=> [:cat :map :map] :map])
(m/=> render-source [:=> [:cat :map] :string])
(m/=> render [:=> [:cat :map :map] :map])
(m/=> target-namespace [:=> [:cat :map] :symbol])
(m/=> emit! [:function
             [:=> [:cat :map] :map]
             [:=> [:cat :map :map] :map]])
