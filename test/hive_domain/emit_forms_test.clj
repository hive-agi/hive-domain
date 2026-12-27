(ns hive-domain.emit-forms-test
  "HD-EMIT-FORMS: a DomainSpec becomes the Clojure forms a hand-written domain
   would use, and every port carries its contract.

   Three things are pinned here:

     records    one defrecord per message, which the type's closed schema still
                validates, plus the open ->record constructor table
     contracts  the checked reify decorator, the total function-map port and
                the invoke / checked / from-fns multimethods
     runtime    hive-domain.contract: the validator, the generator and the
                generative exercise that finds an implementation that lies

   Emitted source is LOADED and called, never matched as text: what is under
   test is the behaviour of the forms, not their spelling."
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.contract :as contract]
            [hive-domain.emit.contracts :as contracts]
            [hive-domain.emit.protocols :as protocols]
            [hive-domain.emit.protocols.native]
            [hive-domain.emit.protocols.protojure]
            [hive-domain.emit.records :as records]
            [hive-domain.module :as module]
            [hive-domain.proto :as proto]
            [hive-domain.workspace :as workspace]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def fixture-root "test/fixtures/proto")
(def market-file "kiosk/market/v1/market.proto")

(defn- temp-project []
  (.toFile (java.nio.file.Files/createTempDirectory
            "hive-domain-emit-forms-test"
            (make-array java.nio.file.attribute.FileAttribute 0))))

(def ^:private market-domain
  "The compiled three-service fixture domain, built once."
  (delay (:domain (proto/transpile!
                   {:project-dir (.getAbsolutePath (temp-project))
                    :proto-paths [(.getCanonicalPath (io/file fixture-root))]
                    :files [market-file]
                    :namespace 'kiosk.market.generated.v1
                    :output-dir "generated"
                    :domain-id :kiosk.market/v1
                    :domain-version "1.0.0"}))))

(def ^:private shop-spec
  "A hand-built spec with a nested message, a repeated one, a map of them and
   an optional field, so no test of the record shapes needs protoc."
  {:domain/id :shop/v1
   :domain/version "1.0.0"
   :types {:shop.v1/money {:schema [:map {:closed true}
                                    [:minor-units :int]
                                    [:currency [:string {:min 3 :max 3}]]]}
           :shop.v1/line {:schema [:map {:closed true}
                                   [:sku :string]
                                   [:price :shop.v1/money]
                                   [:note {:optional true} :string]]}
           :shop.v1/order {:schema [:map {:closed true}
                                    [:id :string]
                                    [:lines [:vector :shop.v1/line]]
                                    [:fees [:map-of :string :shop.v1/money]]
                                    [:total {:optional true} :shop.v1/money]]}
           :shop.v1/status {:schema [:enum :open :closed]}}
   :operations {} :laws {} :machines {}})

(defn- fresh-ns
  "A namespace symbol no other test has loaded, so a reloaded protocol never
   orphans the instances of an earlier test."
  [prefix]
  (symbol (str prefix "." (gensym "t"))))

(defn- load-source!
  "Evaluate emitted `source` and return a resolver of its public vars."
  [namespace source]
  (binding [*ns* *ns*] (load-string source))
  (fn [sym] @(ns-resolve (the-ns namespace) sym)))

(defn- error-of
  "The ex-data of the ExceptionInfo `f` throws, or `::no-throw`."
  [f]
  (try (f) ::no-throw
       (catch clojure.lang.ExceptionInfo e (ex-data e))))

;; -----------------------------------------------------------------------------
;; Records
;; -----------------------------------------------------------------------------

(deftest a-record-plan-separates-the-basis-from-the-optional-fields
  (let [plan (records/promote-plan shop-spec {:namespace 'a.records})
        by-id (into {} (map (juxt :id identity)) (:records plan))]
    (testing "an enum is not a product and yields no record"
      (is (= [:shop.v1/line :shop.v1/money :shop.v1/order] (mapv :id (:records plan)))))
    (testing "required fields are the basis, in declaration order"
      (is (= [:sku :price] (:required (by-id :shop.v1/line))))
      (is (= [:note] (:optional (by-id :shop.v1/line)))))
    (testing "a nested message is named with its cardinality"
      (is (= {:lines {:type :shop.v1/line :cardinality :many}
              :fees {:type :shop.v1/money :cardinality :map}
              :total {:type :shop.v1/money :cardinality :one}}
             (:nested (by-id :shop.v1/order)))))
    (is (records/plan-valid? plan))))

(deftest an-emitted-record-is-a-map-its-own-schema-validates
  (let [namespace (fresh-ns "probe.records")
        v (load-source! namespace (:source (records/render shop-spec {:namespace namespace})))
        valid? (contract/validator shop-spec)
        money ((v '->record) :shop.v1/money {:minor-units 5 :currency "BRL"})]
    (testing "a record answers its DomainSpec type"
      (is (record? money))
      (is (= :shop.v1/money ((v 'type-id) money))))
    (testing "the closed schema of the type validates the record unchanged"
      (is (nil? (valid? :shop.v1/money money))))
    (testing "an absent optional field is absent, not nil, so the closed schema holds"
      (let [line ((v '->record) :shop.v1/line {:sku "a" :price money})]
        (is (not (contains? line :note)))
        (is (nil? (valid? :shop.v1/line line)))))
    (testing "a missing required field is nil in the basis, which the schema refuses"
      (is (some? (valid? :shop.v1/money ((v '->record) :shop.v1/money {:currency "BRL"})))))
    (testing "the constructor table is open and refuses an unknown type by name"
      (is (= :hive-domain.records/unknown-type
             (:error (error-of #((v '->record) :shop.v1/nope {})))))))) 

(deftest deep-conversion-descends-one-many-and-map
  (let [namespace (fresh-ns "probe.records")
        v (load-source! namespace (:source (records/render shop-spec {:namespace namespace})))
        order {:id "o1"
               :lines [{:sku "a" :price {:minor-units 1 :currency "BRL"}}]
               :fees {"ship" {:minor-units 2 :currency "BRL"}}
               :total {:minor-units 3 :currency "BRL"}}
        deep ((v 'deep->record) :shop.v1/order order)]
    (is (record? deep))
    (is (record? (first (:lines deep))))
    (is (record? (:price (first (:lines deep)))))
    (is (record? (get-in deep [:fees "ship"])))
    (is (record? (:total deep)))
    (testing "->map is the inverse: plain maps all the way down"
      (is (= order ((v '->map) deep)))
      (is (not (record? (:total ((v '->map) deep))))))
    (testing "the deep record still validates"
      (is (nil? ((contract/validator shop-spec) :shop.v1/order deep))))))

(deftest colliding-message-names-take-the-package-qualified-spelling
  (let [spec (assoc shop-spec :types
                    {:a.v1/money {:schema [:map {:closed true} [:x :int]]}
                     :b.v1/money {:schema [:map {:closed true} [:y :int]]}
                     :b.v1/unique {:schema [:map {:closed true} [:z :int]]}})
        plan (records/promote-plan spec {:namespace 'a.records})]
    (is (= '{:a.v1/money AV1Money :b.v1/money BV1Money :b.v1/unique Unique}
           (into {} (map (juxt :id :record-sym)) (:records plan))))))

(deftest records-refuse-what-they-cannot-hold
  (testing "no namespace"
    (is (= :hive-domain.emit.records/no-namespace
           (:error (error-of #(records/promote-plan shop-spec {}))))))
  (testing "no message"
    (is (= :hive-domain.emit.records/no-messages
           (:error (error-of #(records/promote-plan (assoc shop-spec :types {})
                                                    {:namespace 'a.b}))))))
  (testing "a field defrecord reserves"
    (is (= :hive-domain.emit.records/reserved-field
           (:error (error-of #(records/promote-plan
                               (assoc shop-spec :types
                                      {:a.v1/m {:schema [:map [:__meta :int]]}})
                               {:namespace 'a.b})))))))

(deftest records-render-deterministically
  (is (= (:source (records/render @market-domain {:namespace 'a.b}))
         (:source (records/render @market-domain {:namespace 'a.b})))))

;; -----------------------------------------------------------------------------
;; Contracts
;; -----------------------------------------------------------------------------

(defn- load-ports-and-contracts!
  "Load the ports and the contracts of `spec` for `backend`; returns
   `{:port resolver :contract resolver}`."
  [spec backend]
  (let [ports-ns (fresh-ns "probe.ports")
        contracts-ns (fresh-ns "probe.contracts")]
    {:port (load-source! ports-ns
                         (:source (protocols/render spec {:namespace ports-ns
                                                          :backend backend})))
     :contract (load-source! contracts-ns
                             (:source (contracts/render
                                       spec {:namespace contracts-ns
                                             :protocols-namespace ports-ns
                                             :backend backend})))}))

(def ^:private list-id :kiosk.market.v1/list-own-listings)
(def ^:private own-catalog-id :kiosk.market.v1/own-catalog-service)

(deftest the-contract-table-is-the-triple-of-every-rpc
  (let [{:keys [contract]} (load-ports-and-contracts! @market-domain :native)]
    (is (= {:service own-catalog-id
            :method "ListOwnListings"
            :fn 'list-own-listings
            :requires :kiosk.market.v1/list-own-listings-request
            :ensures :kiosk.market.v1/list-own-listings-response}
           (get (contract 'rpc-contracts) list-id)))
    (is (= 3 (count (contract 'rpc-contracts))))))

(deftest a-checked-port-holds-both-conditions
  (let [{:keys [port contract]} (load-ports-and-contracts! @market-domain :native)
        valid? (contract/validator @market-domain)
        request {:owner-id "o" :page-size 10}
        response {:listing-ids ["a" "b"]}
        honest ((contract 'own-catalog-service) {:list-own-listings (constantly response)})
        liar ((contract 'own-catalog-service) {:list-own-listings (constantly {:nope 1})})
        checked (contract 'checked-own-catalog-service)
        call (port 'list-own-listings)]
    (testing "a conforming call passes through untouched"
      (is (= response (call (checked honest valid?) request))))
    (testing "a request that is not the required type is the CALLER's violation"
      (let [data (error-of #(call (checked honest valid?) {:owner-id 1}))]
        (is (= :hive-domain.contract/requires (:error data)))
        (is (= :requires (:phase data)))
        (is (= list-id (:method data)))
        (is (= :kiosk.market.v1/list-own-listings-request (:type data)))
        (is (some? (:problem data)))))
    (testing "a response that is not the ensured type is the IMPLEMENTATION's"
      (let [data (error-of #(call (checked liar valid?) request))]
        (is (= :hive-domain.contract/ensures (:error data)))
        (is (= :kiosk.market.v1/list-own-listings-response (:type data)))))
    (testing "the precondition is held BEFORE the implementation runs"
      (let [calls (atom 0)
            counting ((contract 'own-catalog-service)
                      {:list-own-listings (fn [_] (swap! calls inc) response)})]
        (error-of #(call (checked counting valid?) {:owner-id 1}))
        (is (zero? @calls))))
    (testing "response-of reads the message out of a wrapped result; nil holds nothing"
      (let [wrapped ((contract 'own-catalog-service)
                     {:list-own-listings (fn [_] {:ok response})})
            failed ((contract 'own-catalog-service)
                    {:list-own-listings (fn [_] {:error :boom})})]
        (is (= {:ok response} (call (checked wrapped valid? :ok) request)))
        (is (= {:error :boom} (call (checked failed valid? :ok) request)))))
    (testing "the decorator IS the port"
      (is (satisfies? (port 'OwnCatalogService) (checked honest valid?))))))

(deftest a-function-map-port-is-total-by-construction
  (let [{:keys [port contract]} (load-ports-and-contracts! @market-domain :native)
        build (contract 'own-catalog-service)]
    (testing "exactly the RPCs of the service build the port, as a record"
      (let [built (build {:list-own-listings (constantly :ok)})]
        (is (record? built))
        (is (satisfies? (port 'OwnCatalogService) built))
        (is (= :ok ((port 'list-own-listings) built {})))))
    (testing "a missing RPC, an unknown one and a non-function are each refused"
      (is (= {:missing [:list-own-listings] :unknown [] :not-functions []}
             (select-keys (error-of #(build {})) [:missing :unknown :not-functions])))
      (is (= [:extra] (:unknown (error-of #(build {:list-own-listings identity
                                                   :extra identity})))))
      (is (= [:list-own-listings]
             (:not-functions (error-of #(build {:list-own-listings 42})))))
      (is (= :hive-domain.contract/partial-port (:error (error-of #(build {}))))))))

(deftest the-multimethods-dispatch-by-id-and-refuse-the-unknown
  (let [{:keys [contract]} (load-ports-and-contracts! @market-domain :native)
        valid? (contract/validator @market-domain)
        impl ((contract 'from-fns) own-catalog-id
              {:list-own-listings (constantly {:listing-ids []})})]
    (is (= {:listing-ids []} ((contract 'invoke) impl list-id {})))
    (is (= {:listing-ids []}
           ((contract 'invoke) ((contract 'checked) own-catalog-id impl valid?)
                               list-id {:owner-id "o" :page-size 1})))
    (is (= :hive-domain.contract/unknown-rpc
           (:error (error-of #((contract 'invoke) impl :x/y {})))))
    (is (= :hive-domain.contract/unknown-service
           (:error (error-of #((contract 'checked) :x/y impl valid?)))))
    (is (= :hive-domain.contract/unknown-service
           (:error (error-of #((contract 'from-fns) :x/y {})))))
    (testing "invoke is open: a new RPC is one defmethod away"
      (.addMethod ^clojure.lang.MultiFn (contract 'invoke) ::extra
                  (fn [_ _ request] [:extra request]))
      (is (= [:extra 1] ((contract 'invoke) impl ::extra 1))))))

(deftest the-protojure-backend-carries-the-same-contracts
  (let [{:keys [port contract]} (load-ports-and-contracts! @market-domain :protojure)
        valid? (contract/validator @market-domain)
        impl ((contract 'own-catalog-service)
              {:ListOwnListings (constantly {:listing-ids ["a"]})})]
    (is (= 'ListOwnListings (:fn (get (contract 'rpc-contracts) list-id))))
    (is (= {:listing-ids ["a"]}
           ((port 'ListOwnListings) ((contract 'checked-own-catalog-service) impl valid?)
                                    {:owner-id "o" :page-size 1})))))

(deftest contracts-refuse-a-malformed-request-for-a-plan
  (is (= :hive-domain.emit.contracts/no-namespace
         (:error (error-of #(contracts/promote-plan @market-domain {})))))
  (is (= :hive-domain.emit.contracts/no-protocols-namespace
         (:error (error-of #(contracts/promote-plan @market-domain
                                                    {:namespace 'a.b})))))
  (testing "a service whose constructor would take a reserved symbol"
    (let [spec {:domain/id :p/v1 :domain/version "1" :types {} :operations {}
                :laws {} :machines {}
                :metadata {:proto/services
                           [{:service "Invoke" :package "p.v1" :id :p.v1/invoke
                             :methods [{:method "Go" :id :p.v1/go
                                        :input :p.v1/i :output :p.v1/o
                                        :streaming? false}]}]}}]
      (is (= :hive-domain.emit.contracts/collision
             (:error (error-of #(contracts/promote-plan
                                 spec {:namespace 'a.c
                                       :protocols-namespace 'a.p}))))))))

;; -----------------------------------------------------------------------------
;; The runtime: validator, generator, exercise
;; -----------------------------------------------------------------------------

(deftest the-validator-names-an-unknown-type-instead-of-passing
  (let [valid? (contract/validator shop-spec)]
    (is (nil? (valid? :shop.v1/money {:minor-units 1 :currency "BRL"})))
    (is (some? (valid? :shop.v1/money {:minor-units 1 :currency "BR"})))
    (is (= {:unknown-type :shop.v1/nope} (valid? :shop.v1/nope {})))))

(deftest the-generator-is-deterministic-and-meets-the-type
  (let [generate (contract/generator shop-spec {:seed 11})
        valid? (contract/validator shop-spec)]
    (is (= (generate :shop.v1/order 3) (generate :shop.v1/order 3)))
    (is (every? #(nil? (valid? :shop.v1/order (generate :shop.v1/order %)))
                (range 20)))))

(deftest exercise-passes-an-honest-port-and-finds-a-lying-one
  (let [{:keys [contract]} (load-ports-and-contracts! @market-domain :native)
        spec @market-domain
        generate (contract/generator spec {:seed 3})
        run (fn [impl opts]
              (contract/exercise (merge {:contracts (contract 'rpc-contracts)
                                         :invoke (contract 'invoke)
                                         :impl impl
                                         :validator (contract/validator spec)
                                         :generate generate
                                         :samples 6
                                         :only #{list-id}}
                                        opts)))
        port-of (fn [f] ((contract 'own-catalog-service) {:list-own-listings f}))]
    (testing "an honest implementation conforms"
      (let [report (run (port-of (fn [_] {:listing-ids ["x"]})) {})]
        (is (= {:calls 6 :methods 1 :violations []} report))
        (is (contract/conforms? report))))
    (testing "a response of the wrong type is an :ensures violation, with its request"
      (let [report (run (port-of (fn [_] {:listing-ids [1]})) {})]
        (is (= 6 (count (:violations report))))
        (is (= #{:ensures} (set (map :phase (:violations report)))))
        (is (every? :request (:violations report)))
        (is (not (contract/conforms? report)))))
    (testing "an implementation that lies only sometimes is still found"
      (let [report (run (port-of (fn [{:keys [page-size]}]
                                   {:listing-ids (if (even? page-size) ["x"] [:bad])}))
                        {:samples 40})]
        (is (seq (:violations report)))
        (is (< (count (:violations report)) 40))))
    (testing "a call that throws is a violation, not a crash of the run"
      (let [report (run (port-of (fn [_] (throw (ex-info "down" {:why :down})))) {})]
        (is (= #{:threw} (set (map :phase (:violations report)))))
        (is (= {:why :down} (:problem (first (:violations report)))))))
    (testing "a run that called nothing proves nothing"
      (is (not (contract/conforms? (run (port-of identity) {:only #{}})))))))

;; -----------------------------------------------------------------------------
;; The fallback path, the boundary and the workspace tasks
;; -----------------------------------------------------------------------------

(deftest a-spec-without-service-metadata-still-plans-its-ports
  (testing "the RPC name and the service id are recovered from the operation doc"
    (let [spec (update @market-domain :metadata dissoc :proto/services)
          plan (protocols/promote-plan spec {:namespace 'a.b})
          own (first (filter #(= own-catalog-id (:id %)) (:services plan)))]
      (is (= 3 (count (:services plan))))
      (is (= "ListOwnListings" (:method (first (:methods own)))))
      (is (= 'list-own-listings (:fn-sym (first (:methods own)))))
      (is (= (:services (protocols/promote-plan @market-domain {:namespace 'a.b}))
             (:services plan))
          "the fallback plans exactly what the metadata plans"))))

(defn- write-module!
  [root module-name spec extra-config]
  (let [dir (io/file root "modules" module-name)
        spec-file (io/file dir "src-generated" "kiosk" "market" "generated" "v1.cljc")]
    (io/make-parents (io/file dir "domain-gen.edn"))
    (spit (io/file dir "domain-gen.edn")
          (str "{:project-dir \".\"\n"
               " :namespace kiosk.market.generated.v1\n"
               " :output-dir \"src-generated\"\n"
               extra-config
               " :domain-version \"0.0.1\"}\n"))
    (spit (io/file dir "VERSION") "0.0.1\n")
    (io/make-parents spec-file)
    (spit spec-file (str "(ns kiosk.market.generated.v1)\n\n"
                         "(def spec\n  " (pr-str spec) ")\n"))
    dir))

(defn- workspace-run [root arguments]
  (binding [*out* (java.io.StringWriter.)]
    (workspace/run root arguments)))

(deftest emit-writes-the-sibling-namespaces-under-the-output-dir
  (let [root (temp-project)
        _ (write-module! root "market" @market-domain "")
        [module] (module/discover root)
        recs (records/emit! module)
        cons (contracts/emit! module)]
    (is (= 'kiosk.market.generated.v1.records (:namespace recs)))
    (is (= 6 (:records recs)))
    (is (.isFile (io/file (:output-file recs))))
    (is (= 'kiosk.market.generated.v1.contracts (:namespace cons)))
    (is (= 'kiosk.market.generated.v1.protocols (:protocols-namespace cons)))
    (is (= :native (:backend cons)))
    (is (= 3 (:services cons)))
    (is (.isFile (io/file (:output-file cons))))))

(deftest the-records-and-contracts-tasks-are-opt-in-when-sweeping
  (let [root (temp-project)]
    (write-module! root "alpha" @market-domain "")
    (write-module! root "beta" @market-domain " :records {}\n :contracts {}\n")
    (testing "a sweep emits only for the modules that declare the key"
      (is (= ["beta"] (mapv :module (:results (workspace-run root ["records"])))))
      (is (= ["beta"] (mapv :module (:results (workspace-run root ["contracts"]))))))
    (testing "naming a module emits unconditionally"
      (is (= ["alpha"] (mapv :module (:results (workspace-run root ["records" "alpha"])))))
      (is (= ["alpha"] (mapv :module (:results (workspace-run root ["contracts" "alpha"]))))))
    (testing "the contracts follow the module's protocols backend"
      (write-module! root "gamma" @market-domain
                     " :protocols {:backend :protojure}\n :contracts {}\n")
      (is (= :protojure
             (:backend (first (:results (workspace-run root ["contracts" "gamma"])))))))))

(deftest the-protocols-task-needs-no-test-to-have-loaded-a-backend
  (testing "the workspace is the composition root: it registers the backends"
    (is (contains? (set (keys (methods hive-domain.emit.protocols.port/resolve-backend)))
                   :native))
    (is (contains? (set (keys (methods hive-domain.emit.protocols.port/resolve-backend)))
                   :protojure))))
