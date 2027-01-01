(ns hive-domain.emit-protocols-test
  "HD-EMIT-PROTOCOLS: proto services become Clojure ports.

   A proto service is a bounded-context port (DDD); this suite pins the CPPB
   core (collect-services, promote-plan, render, emit!), the two shipped
   backends (native and protojure) against a SHARED contract, the optional
   protoc boundary, and the metadata preservation that makes it all possible.

   Fixture: test/fixtures/proto/kiosk/market/v1/market.proto, a three-service
   package modeling OwnCatalogService + CompetitorObserverService +
   SalesHistoryService as three segregated ports."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.java.shell]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.emit.protocols :as protocols]
            [hive-domain.emit.protocols.native :as native]
            [hive-domain.emit.protocols.port :as port]
            [hive-domain.emit.protocols.protojure :as protojure]
            [hive-domain.module :as module]
            [hive-domain.proto :as proto]
            [hive-domain.schema :as schema]
            [hive-domain.workspace :as workspace]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def fixture-root "test/fixtures/proto")
(def market-file "kiosk/market/v1/market.proto")

(def ^:private market-service-ids
  [:kiosk.market.v1/competitor-observer-service
   :kiosk.market.v1/own-catalog-service
   :kiosk.market.v1/sales-history-service])

(defn- temp-project []
  (.toFile (java.nio.file.Files/createTempDirectory
            "hive-domain-emit-protocols-test"
            (make-array java.nio.file.attribute.FileAttribute 0))))

(defn- market-config [project]
  {:project-dir (.getAbsolutePath project)
   :proto-paths [(.getCanonicalPath (io/file fixture-root))]
   :files [market-file]
   :namespace 'kiosk.market.generated.v1
   :output-dir "generated"
   :domain-id :kiosk.market/v1
   :domain-version "1.0.0"})

(def ^:private market-domain
  "The compiled three-service fixture domain, built once."
  (delay (:domain (proto/transpile! (market-config (temp-project))))))

;; -----------------------------------------------------------------------------
;; A hand-built spec, so unit tests never need protoc
;; -----------------------------------------------------------------------------

(defn- kebab
  "CamelCase -> kebab-case, the id spelling hive-domain.proto derives."
  [value]
  (-> (str value)
      (str/replace #"([a-z0-9])([A-Z])" "$1-$2")
      str/lower-case))

(defn- service
  [service-name package methods]
  {:service service-name
   :package package
   :id (keyword package (kebab service-name))
   :methods methods})

(defn- method
  [method-name package]
  {:method method-name
   :id (keyword package (kebab method-name))
   :input (keyword package (str "input-" (str/lower-case method-name)))
   :output (keyword package (str "output-" (str/lower-case method-name)))
   :streaming? false})

(defn- spec-with-services [services]
  {:domain/id :pkg/v1
   :domain/version "1.0.0"
   :types {} :operations {} :laws {} :machines {}
   :metadata {:source :protobuf
              :proto/files ["pkg/v1/svc.proto"]
              :proto/packages ["pkg.v1"]
              :proto/services services}})

(def ^:private own-catalog
  (service "OwnCatalogService" "pkg.v1" [(method "ListOwnListings" "pkg.v1")]))

(def ^:private two-service-spec
  (spec-with-services
   [own-catalog
    (service "SalesHistoryService" "pkg.v1" [(method "GetSalesHistory" "pkg.v1")])]))

;; -----------------------------------------------------------------------------
;; Collect
;; -----------------------------------------------------------------------------

(deftest collect-services-reads-the-metadata-directly
  (let [services (protocols/collect-services two-service-spec)]
    (is (= ["OwnCatalogService" "SalesHistoryService"]
           (mapv :service services)))
    (is (= [:pkg.v1/own-catalog-service :pkg.v1/sales-history-service]
           (mapv :id services)))
    (is (= ["ListOwnListings" "GetSalesHistory"]
           (mapv :method (mapcat :methods services))))))

(deftest collect-services-falls-back-to-grouping-operations-by-doc
  (testing "a spec with no :proto/services recovers the same view from :operations"
    (let [spec {:domain/id :pkg/v1 :domain/version "1.0.0"
                :types {} :laws {} :machines {}
                :metadata {:source :protobuf}
                :operations
                {:pkg.v1/plan-allocation
                 {:methods [{:signature [:pkg.v1/plan-allocation-input]
                            :output :pkg.v1/plan-allocation-output}]
                  :doc "Proto RPC PaymentApplications/PlanAllocation."}
                 :pkg.v1/list-own-listings
                 {:methods [{:signature [:pkg.v1/list-own-listings-request]
                            :output :pkg.v1/list-own-listings-response}]
                  :doc "Proto RPC OwnCatalogService/ListOwnListings."}}}]
      (let [services (protocols/collect-services spec)]
        (is (= ["OwnCatalogService" "PaymentApplications"]
               (mapv :service services)))
        (is (= ["pkg.v1" "pkg.v1"] (mapv :package services)))
        (is (= [:pkg.v1/list-own-listings :pkg.v1/plan-allocation]
               (mapv :id (mapcat :methods services)))))))
  (testing "an operation whose doc names no service is not a port"
    (is (empty? (protocols/collect-services
                 {:domain/id :pkg/v1 :types {} :laws {} :machines {}
                  :metadata {:source :protobuf}
                  :operations {:pkg.v1/x {:methods [{:signature [:pkg.v1/i]
                                                     :output :pkg.v1/o}]
                                          :doc "no service here"}}})))))

(deftest the-operations-fallback-promotes-and-renders
  (testing "a spec whose metadata predates :proto/services still emits"
    (let [spec {:domain/id :pkg/v1 :domain/version "1.0.0"
                :types {} :laws {} :machines {}
                :metadata {:source :protobuf}
                :operations
                {:pkg.v1/list-own-listings
                 {:methods [{:signature [:pkg.v1/list-own-listings-request]
                            :output :pkg.v1/list-own-listings-response}]
                  :doc "Proto RPC OwnCatalogService/ListOwnListings."}}}
          plan (protocols/promote-plan spec {:namespace 'a.b})
          rendered (protocols/render spec {:namespace 'a.b})]
      (is (= [:pkg.v1/own-catalog-service]
             (mapv :id (:services plan))))
      (is (= ["ListOwnListings"]
             (mapv :method (mapcat :methods (:services plan)))))
      (is (string? (:source rendered))))))

(deftest collect-services-prefers-the-metadata-over-operations
  (testing "the direct form wins, so a service with no RPC is still collected"
    (let [spec (-> two-service-spec
                   (assoc-in [:metadata :proto/services]
                             [(assoc own-catalog :methods [])]))
          services (protocols/collect-services spec)]
      (is (= ["OwnCatalogService"] (mapv :service services)))
      (is (empty? (:methods (first services)))))))

;; -----------------------------------------------------------------------------
;; Promote
;; -----------------------------------------------------------------------------

(deftest promote-plan-normalizes-into-a-closed-plan
  (let [plan (protocols/promote-plan two-service-spec {:namespace 'acme.ports})]
    (testing "the plan validates against its closed schema"
      (is (protocols/plan-valid? plan))
      (is (nil? (protocols/plan-explain plan))))
    (testing "it carries the namespace, the backend and the services"
      (is (= 'acme.ports (:namespace plan)))
      (is (= :native (:backend plan)))
      (is (= 2 (count (:services plan)))))
    (testing "each service is a port with a protocol symbol and its methods"
      (let [own (first (:services plan))]
        (is (= 'OwnCatalogService (:protocol-sym own)))
        (is (= :pkg.v1/own-catalog-service (:id own)))
        (is (= 'list-own-listings (-> own :methods first :fn-sym)))
        (is (= :pkg.v1/list-own-listings (-> own :methods first :id)))
        (is (= :pkg.v1/input-listownlistings (-> own :methods first :input)))
        (is (string? (-> own :methods first :doc)))))))

(deftest promote-plan-requires-a-namespace
  (is (= :hive-domain.emit.protocols/no-namespace
         (try (protocols/promote-plan two-service-spec {})
              (catch clojure.lang.ExceptionInfo e (:error (ex-data e)))))))

(deftest promote-plan-is-deterministic
  (testing "services sort by id and methods by id, so two runs agree"
    (let [shuffled (spec-with-services
                    (reverse [own-catalog
                              (service "SalesHistoryService" "pkg.v1"
                                       [(method "GetSalesHistory" "pkg.v1")])]))]
      (is (= (protocols/promote-plan two-service-spec {:namespace 'a.b})
             (protocols/promote-plan shuffled {:namespace 'a.b}))))))

(deftest promote-plan-refuses-a-method-symbol-collision
  (testing "two RPCs that kebab to one symbol are refused, naming the symbol"
    (let [collide (spec-with-services
                   [(service "AService" "pkg.v1"
                             [(method "DoThing" "pkg.v1")
                              (assoc (method "Do_Thing" "pkg.v1")
                                     :id :pkg.v1/do-thing-2)])])
          data (try (protocols/promote-plan collide {:namespace 'a.b})
                    (catch clojure.lang.ExceptionInfo e (ex-data e)))]
      (is (= :hive-domain.emit.protocols/collision (:error data)))
      (is (= :method (:kind data)))
      (is (= 'do-thing (:symbol data)))))
  (testing "protojure refuses the same collision: PascalCase folds separators too"
    (let [spec (spec-with-services
                [(service "AService" "pkg.v1"
                          [(method "DoThing" "pkg.v1")
                           (assoc (method "Do_Thing" "pkg.v1") :id :pkg.v1/do-thing-2)])])
          data (try (protocols/promote-plan spec {:namespace 'a.b :backend :protojure})
                    (catch clojure.lang.ExceptionInfo e (ex-data e)))]
      (is (= :hive-domain.emit.protocols/collision (:error data)))
      (is (= 'DoThing (:symbol data)))))
  (testing "two DISTINCT methods plan cleanly under either backend"
    (let [spec (spec-with-services
                [(service "AService" "pkg.v1"
                          [(method "DoThing" "pkg.v1")
                           (assoc (method "DoOther" "pkg.v1") :id :pkg.v1/do-other)])])]
      (is (map? (protocols/promote-plan spec {:namespace 'a.b :backend :protojure})))
      (is (map? (protocols/promote-plan spec {:namespace 'a.b}))))))

(deftest promote-plan-refuses-a-protocol-symbol-collision
  (testing "two services with one name are refused, naming the symbol"
    (let [collide (spec-with-services
                   [(service "Same" "pkg.v1" [(method "A" "pkg.v1")])
                    (assoc (service "Same" "pkg.v1" [(method "B" "pkg.v1")])
                           :id :pkg.v1/same-2)])
          data (try (protocols/promote-plan collide {:namespace 'a.b})
                    (catch clojure.lang.ExceptionInfo e (ex-data e)))]
      (is (= :hive-domain.emit.protocols/collision (:error data)))
      (is (= :service (:kind data)))
      (is (= 'Same (:symbol data))))))

(deftest promote-plan-refuses-one-rpc-name-in-two-services
  (testing "every defprotocol method is a var of the ONE emitted namespace"
    (let [spec (spec-with-services
                [(service "Alpha" "pkg.a" [(method "Get" "pkg.a")])
                 (service "Beta" "pkg.b" [(method "Get" "pkg.b")])])
          data (try (protocols/promote-plan spec {:namespace 'a.b})
                    (catch clojure.lang.ExceptionInfo e (ex-data e)))]
      (is (= :hive-domain.emit.protocols/collision (:error data)))
      (is (= :method (:kind data)))
      (is (= 'get (:symbol data)))
      (is (= [":pkg.a/get of :pkg.a/alpha" ":pkg.b/get of :pkg.b/beta"]
             (:sites data))))))

(deftest promote-plan-refuses-a-method-named-like-a-reserved-def
  (testing "a native RPC ServiceDescriptors would overwrite the def"
    (let [spec (spec-with-services
                [(service "Svc" "pkg.v1" [(method "ServiceDescriptors" "pkg.v1")])])
          data (try (protocols/promote-plan spec {:namespace 'a.b})
                    (catch clojure.lang.ExceptionInfo e (ex-data e)))]
      (is (= :hive-domain.emit.protocols/collision (:error data)))
      (is (= 'service-descriptors (:symbol data)))))
  (testing "each backend declares the defs it emits beside its protocols"
    (is (= #{'service-descriptors (symbol "grpc-routes")}
           (port/reserved-symbols :protojure)))
    (is (= #{'service-descriptors} (port/reserved-symbols :native))))
  (testing "a method named like another backend's reserved def is fine"
    (doseq [[backend rpc] [[:protojure "ServiceDescriptors"]
                           [:native "GrpcRoutes"]]]
      (let [spec (spec-with-services
                  [(service "Svc" "pkg.v1" [(method rpc "pkg.v1")])])]
        (is (map? (protocols/promote-plan spec {:namespace 'a.b :backend backend}))
            (name backend))))))

(deftest promote-plan-refuses-a-protojure-method-that-shadows-its-service
  (let [spec (spec-with-services
              [(service "Echo" "pkg.v1" [(method "Echo" "pkg.v1")])])
        data (try (protocols/promote-plan spec {:namespace 'a.b :backend :protojure})
                  (catch clojure.lang.ExceptionInfo e (ex-data e)))]
    (is (= :hive-domain.emit.protocols/collision (:error data)))
    (is (= 'Echo (:symbol data)))))

(deftest promote-plan-refuses-a-streaming-rpc
  (let [spec (spec-with-services
              [(service "S" "pkg.v1"
                        [(assoc (method "Watch" "pkg.v1") :streaming? true)])])
        data (try (protocols/promote-plan spec {:namespace 'a.b})
                  (catch clojure.lang.ExceptionInfo e (ex-data e)))]
    (is (= :hive-domain.emit.protocols/streaming-rpc (:error data)))
    (is (= "S" (:service data)))
    (is (= "Watch" (:method data)))))

(deftest promote-plan-refuses-a-spec-with-no-service
  (is (= :hive-domain.emit.protocols/no-services
         (try (protocols/promote-plan (spec-with-services []) {:namespace 'a.b})
              (catch clojure.lang.ExceptionInfo e (:error (ex-data e)))))))

(declare load-source!)

(defn- refusal-data
  "The ex-data of the refusal promote-plan raises for spec, else nil."
  [spec opts]
  (try (protocols/promote-plan spec (merge {:namespace 'a.b} opts))
       nil
       (catch clojure.lang.ExceptionInfo e (ex-data e))))

(defn- one-method-spec [service-name method-name]
  (spec-with-services
   [(service service-name "pkg.v1" [(method method-name "pkg.v1")])]))

(deftest promote-plan-refuses-a-clojure-special-form-name
  (doseq [special ["do" "recur" "set!" "monitor-exit"]]
    (testing special
      (let [data (refusal-data (one-method-spec "Svc" special) {})]
        (is (= :hive-domain.emit.protocols/special-form-name (:error data)))
        (is (= special (:method data)))))))

(deftest a-protojure-method-is-tested-under-the-symbol-it-is-emitted-as
  (testing "raw `do` is the safe symbol `Do` under protojure"
    (let [spec (one-method-spec "Svc" "do")
          plan (protocols/promote-plan spec {:namespace 'a.b :backend :protojure})]
      (is (= ['Do] (mapv :fn-sym (mapcat :methods (:services plan)))))
      (is (string? (:source (protocols/render
                             spec {:namespace 'a.b :backend :protojure}))))))
  (testing "while native still refuses it, since it stays `do`"
    (is (= :hive-domain.emit.protocols/special-form-name
           (:error (refusal-data (one-method-spec "Svc" "do") {}))))))

(deftest promote-plan-refuses-the-namespace-forms-as-method-names
  (doseq [rpc ["Ns" "InNs" "ns" "in-ns"]]
    (testing rpc
      (let [data (refusal-data (one-method-spec "Svc" rpc) {})]
        (is (= :hive-domain.emit.protocols/namespace-form-name (:error data)))
        (is (= rpc (:method data)))
        (is (contains? #{'ns 'in-ns} (:symbol data))))))
  (testing "protojure spells them Ns and InNs, which are ordinary symbols"
    (doseq [rpc ["Ns" "InNs"]]
      (is (nil? (refusal-data (one-method-spec "Svc" rpc) {:backend :protojure}))))))

(deftest promote-plan-refuses-a-java-lang-class-name
  (testing "a protocol symbol that names a class cannot be defined as a var"
    (doseq [service-name ["String" "Thread" "Error"]
            backend [:native :protojure]]
      (let [data (refusal-data (one-method-spec service-name "Ping") {:backend backend})]
        (is (= :hive-domain.emit.protocols/class-name (:error data)) service-name)
        (is (= (symbol service-name) (:symbol data)))
        (is (= :service (:kind data))))))
  (testing "a protojure method symbol that names a class is refused"
    (doseq [rpc ["Process" "Error" "Override"]]
      (let [data (refusal-data (one-method-spec "Svc" rpc) {:backend :protojure})]
        (is (= :hive-domain.emit.protocols/class-name (:error data)) rpc)
        (is (= (symbol rpc) (:symbol data)))
        (is (= :method (:kind data))))))
  (testing "the same RPC names are ordinary kebab symbols under native"
    (doseq [rpc ["Process" "Error" "Override"]]
      (is (nil? (refusal-data (one-method-spec "Svc" rpc) {}))))))

(deftest core-shadows-lists-core-vars-and-never-classes
  (let [plan {:services [{:protocol-sym 'Svc
                          :methods [{:fn-sym 'Process}
                                    {:fn-sym 'Error}
                                    {:fn-sym 'map}
                                    {:fn-sym 'count}]}]}]
    (is (= ["count" "map"] (port/core-shadows :protojure plan)))))

(deftest a-method-named-defprotocol-still-loads
  (doseq [backend [:native :protojure]]
    (testing (name backend)
      (let [spec (one-method-spec "Svc" "Defprotocol")
            ns-sym (symbol (str "pkg.defprotocol." (name backend)))
            source (:source (protocols/render spec {:namespace ns-sym :backend backend}))
            err (java.io.StringWriter.)
            printed (binding [*err* err]
                      (with-out-str (load-source! ns-sym source)))
            _ (is (= "" printed (str err)) "the namespace loads silently")
            ns (find-ns ns-sym)
            plan (protocols/promote-plan spec {:namespace ns-sym :backend backend})
            fn-sym (-> plan :services first :methods first :fn-sym)
            impl (binding [*ns* ns]
                   (eval (list 'reify (symbol (str ns-sym) "Svc")
                               (list fn-sym '[_ r] [:ok 'r]))))]
        (is (str/includes? source "clojure.core/defprotocol"))
        (is (= [:ok 1] (@(ns-resolve ns fn-sym) impl 1))
            "the emitted method answers under its own name")))))

(deftest promote-plan-refuses-a-namespace-that-is-not-a-namespace-name
  (let [hostile (symbol "p.x) (println :PWNED-NS) (comment")]
    (testing ":namespace"
      (let [data (refusal-data two-service-spec {:namespace hostile})]
        (is (= :hive-domain.emit.protocols/invalid-namespace (:error data)))
        (is (= :namespace (:key data)))))
    (testing ":source-namespace"
      (let [data (refusal-data two-service-spec {:source-namespace hostile})]
        (is (= :hive-domain.emit.protocols/invalid-namespace (:error data)))
        (is (= :source-namespace (:key data)))))
    (testing "render refuses before any backend renders source"
      (doseq [backend [:native :protojure]]
        (is (= :hive-domain.emit.protocols/invalid-namespace
               (try (protocols/render two-service-spec
                                      {:namespace hostile :backend backend})
                    (catch clojure.lang.ExceptionInfo e (:error (ex-data e))))))))
    (testing "an ordinary dotted namespace is accepted"
      (is (map? (protocols/promote-plan
                 two-service-spec
                 {:namespace 'kiosk.market-2.generated.v1.protocols
                  :source-namespace 'kiosk.market.generated.v1}))))))

(deftest promote-plan-refuses-a-proto-with-no-package
  (testing "a package-less service is refused, naming it"
    (let [spec (spec-with-services
                [(service "Greeter" "" [(method "SayHello" "")])])
          data (try (protocols/promote-plan spec {:namespace 'a.b})
                    (catch clojure.lang.ExceptionInfo e (ex-data e)))]
      (is (= :hive-domain.emit.protocols/no-package (:error data)))
      (is (= "Greeter" (:service data)))))
  (testing "and render refuses before any backend renders source"
    (let [spec (spec-with-services
                [(service "Greeter" "" [(method "SayHello" "")])])]
      (doseq [backend [:native :protojure]]
        (is (= :hive-domain.emit.protocols/no-package
               (try (protocols/render spec {:namespace 'a.b :backend backend})
                    (catch clojure.lang.ExceptionInfo e (:error (ex-data e))))))))))

;; -----------------------------------------------------------------------------
;; Pipeline: render
;; -----------------------------------------------------------------------------

(deftest render-resolves-the-backend-through-the-port
  (testing "the default backend is :native"
    (is (= :native (:backend (protocols/render two-service-spec
                                               {:namespace 'a.b})))))
  (testing "naming a backend selects it"
    (is (= :protojure (:backend (protocols/render two-service-spec
                                                  {:namespace 'a.b
                                                   :backend :protojure})))))
  (testing "an unknown backend is refused, typed, before anything renders"
    (let [data (try (protocols/render two-service-spec
                                      {:namespace 'a.b :backend :nope})
                    (catch clojure.lang.ExceptionInfo e (ex-data e)))]
      (is (= :hive-domain.emit.protocols/unknown-backend (:error data)))
      (is (= :nope (:backend data)))
      (is (contains? (set (:known data)) :native))
      (is (contains? (set (:known data)) :protojure)))))

(defn- load-source!
  "Load emitted `source` into a fresh namespace `ns-sym` and return it. The
   emitted ns form refers clojure.core itself, with its own :exclude, so a
   load that shadows a core var stays silent."
  [ns-sym source]
  (let [ns (create-ns ns-sym)]
    (binding [*ns* ns]
      (load-string source))
    (find-ns ns-sym)))

(deftest the-native-ns-form-closes-on-its-last-clause-line
  ;; Since b59f521 the ns form of a generated
  ;; protocols.cljc closed with a `)` alone on the line after the docstring.
  ;; The closing parenthesis follows the last clause, docstring or
  ;; :refer-clojure, on its own line.
  (testing "without core shadows the docstring line closes the ns form"
    (let [source (:source (protocols/render two-service-spec {:namespace 'a.b}))]
      (is (str/includes? source "   you like; nothing here is required at runtime.\")\n") source)
      (is (not (re-find #"(?m)^\)$" source)) source)))
  (testing "with core shadows the :refer-clojure line closes it, on a line of its own"
    (let [spec (spec-with-services
                [(service "Coll" "pkg.v1" (mapv #(method % "pkg.v1") ["List" "Count"]))])
          source (:source (protocols/render spec {:namespace 'pkg.ns.form}))]
      (is (str/includes? source "   you like; nothing here is required at runtime.\"\n  (:refer-clojure :exclude [")
          source)
      (is (re-find #"(?m)^  \(:refer-clojure :exclude \[[^\]]*\]\)\)$" source) source)
      (is (not (re-find #"(?m)^\)$" source)) source))))

(deftest emitted-core-shadows-load-without-warning
  (testing "core-shadowing method names are excluded from clojure.core, so no warning"
    (let [spec (spec-with-services
                [(service "Coll" "pkg.v1" (mapv #(method % "pkg.v1")
                                                ["List" "Get" "Map" "Count"]))])
          source (:source (protocols/render spec {:namespace 'pkg.core.shadows}))
          out (java.io.StringWriter.)
          err (java.io.StringWriter.)
          captured (binding [*out* out *err* err]
                     (with-out-str
                       (binding [*ns* (create-ns 'pkg.core.shadows)]
                         (load-string source))))]
      (doseq [text [captured (str out) (str err)]]
        (is (not (str/includes? text "already refers to")) text)
        (is (not (str/includes? text "is overwriting")) text))
      (testing "and the methods still call through"
        (let [ns (find-ns 'pkg.core.shadows)
              impl (binding [*ns* ns]
                     (eval '(reify pkg.core.shadows/Coll
                             (list [_ r] [:list r])
                             (get [_ r] [:get r])
                             (map [_ r] [:map r])
                             (count [_ r] [:count r]))))]
          (is (= [:map 1] (@(ns-resolve ns 'map) impl 1)))
          (is (= [:count 1] (@(ns-resolve ns 'count) impl 1))))))))

(deftest a-class-only-clojure-core-imports-is-an-ordinary-service-name
  ;; HD-EMIT-PROTOCOLS-NITS-2 (a): Type, Method, Array and Writer are imported
  ;; into clojure.core but not into a fresh namespace, which defines them.
  (doseq [service-name ["Type" "Method" "Array" "Writer"]
          backend [:native :protojure]]
    (testing (str service-name " " (name backend))
      (is (false? (port/class-name? (symbol service-name))))
      (let [spec (one-method-spec service-name "Ping")
            ns-sym (symbol (str "pkg.imported." (str/lower-case service-name) "." (name backend)))
            source (:source (protocols/render spec {:namespace ns-sym :backend backend}))
            err (java.io.StringWriter.)
            printed (binding [*err* err]
                      (with-out-str (load-source! ns-sym source)))]
        (is (= "" printed (str err)) "the namespace loads silently")
        (is (some? (ns-resolve (find-ns ns-sym) (symbol service-name))))))))

(deftest literal-and-blank-names-are-refused-typed
  ;; HD-EMIT-PROTOCOLS-NITS-2 (b): such names failed at load with an untyped error.
  (testing "a native RPC named True, False or Nil kebabs to a literal"
    (doseq [[rpc symbol] [["True" 'true] ["False" 'false] ["Nil" 'nil]]]
      (let [data (refusal-data (one-method-spec "Svc" rpc) {})]
        (is (= :hive-domain.emit.protocols/literal-name (:error data)) rpc)
        (is (= :method (:kind data)))
        (is (= (pr-str symbol) (pr-str (:symbol data))))))
    (testing "while protojure keeps them PascalCase, ordinary symbols"
      (doseq [rpc ["True" "False" "Nil"]]
        (is (nil? (refusal-data (one-method-spec "Svc" rpc) {:backend :protojure}))))))
  (testing "a service named like a literal or a namespace form"
    (doseq [[service-name error] [["nil" :hive-domain.emit.protocols/literal-name]
                                  ["true" :hive-domain.emit.protocols/literal-name]
                                  ["false" :hive-domain.emit.protocols/literal-name]
                                  ["ns" :hive-domain.emit.protocols/namespace-form-name]
                                  ["in-ns" :hive-domain.emit.protocols/namespace-form-name]
                                  ["" :hive-domain.emit.protocols/blank-name]]
            backend [:native :protojure]]
      (let [data (refusal-data (one-method-spec service-name "Ping") {:backend backend})]
        (is (= error (:error data)) (pr-str service-name))
        (is (= :service (:kind data))))))
  (testing "a method name whose emitted symbol is blank"
    (doseq [[rpc backends] [["_" [:protojure]] ["." [:protojure]] ["" [:native :protojure]]]
            backend backends]
      (is (= :hive-domain.emit.protocols/blank-name
             (:error (refusal-data (one-method-spec "Svc" rpc) {:backend backend})))
          (str (pr-str rpc) " " (name backend))))))

(deftest a-name-that-is-no-proto-identifier-is-refused
  (doseq [backend [:native :protojure]
          bad ["S \"x\") (spit \"ran\" 1) (comment" "S,[]),(spit,\"ran\",1),(comment"
               "a b" "a;b" "a-b" "a.b" "1a" "S\n" "\u00e9"]]
    (testing (str (name backend) " " (pr-str bad))
      (is (= [:hive-domain.emit.protocols/invalid-name :service bad]
             ((juxt :error :kind :service)
              (refusal-data (one-method-spec bad "Ping") {:backend backend}))))
      (is (= [:hive-domain.emit.protocols/invalid-name :method bad]
             ((juxt :error :kind :method)
              (refusal-data (one-method-spec "Svc" bad) {:backend backend}))))))
  (testing "names a proto file can hold"
    (doseq [good ["Svc" "S_1" "_s" "snake_case"]]
      (is (nil? (refusal-data (one-method-spec good "Ping") {})))
      (is (nil? (refusal-data (one-method-spec "Other" good) {}))))))

(deftest every-special-form-is-refused-as-a-native-method
  ;; HD-EMIT-PROTOCOLS-NITS-2 (c, d): "." kebabs to "-" before the check, so
  ;; it is no longer in the set; every other special form is refused.
  (is (not (contains? protocols/special-forms ".")))
  (doseq [special ["do" "new" "if" "def" "quote" "recur" "let*" "fn*" "loop*"
                   "try" "catch" "finally" "throw" "var" "monitor-enter"
                   "monitor-exit" "set!"]]
    (let [data (refusal-data (one-method-spec "Svc" special) {})]
      (is (= :hive-domain.emit.protocols/special-form-name (:error data)) special)
      (is (= special (:method data))))))

;; -----------------------------------------------------------------------------
;; The OCP seams
;; -----------------------------------------------------------------------------

(deftest the-workspace-composition-root-loads-both-backends
  (testing "a fresh JVM that loads only hive-domain.workspace can resolve both backends"
    (let [classpath (System/getProperty "java.class.path")
          java (str (System/getProperty "java.home") "/bin/java")
          form (str "(require 'hive-domain.workspace)"
                    " (let [port (requiring-resolve 'hive-domain.emit.protocols.port/resolve-backend)]"
                    " (println (pr-str (sort (filter keyword? (keys (methods @port)))))))")
          {:keys [exit out err]} (clojure.java.shell/sh
                                  java "-cp" classpath "clojure.main" "-e" form)]
      (is (zero? exit) err)
      (is (str/includes? out ":native") out)
      (is (str/includes? out ":protojure") out))))

(deftest resolve-backend-passes-an-instance-through
  (is (identical? native/backend (port/resolve-backend native/backend)))
  (is (identical? protojure/backend (port/resolve-backend protojure/backend)))
  (is (= :native (port/backend-id (port/resolve-backend :native))))
  (is (= :protojure (port/backend-id (port/resolve-backend :protojure)))))

(deftest method-symbol-is-the-naming-seam
  (is (= 'list-own-listings (port/method-symbol :native "ListOwnListings")))
  (is (= 'ListOwnListings (port/method-symbol :protojure "ListOwnListings")))
  (is (= "ListOwnListings" (port/pascal-case "list_own_listings"))))

;; -----------------------------------------------------------------------------
;; The SHARED backend contract
;; -----------------------------------------------------------------------------

(defn- contract! [backend-id]
  (let [ns-sym (symbol (str "kiosk.market.contract." (name backend-id)))
        rendered (protocols/render @market-domain
                                   {:namespace ns-sym :backend backend-id})
        backend (port/resolve-backend backend-id)
        plan (protocols/promote-plan @market-domain
                                     {:namespace ns-sym :backend backend-id})
        source (:source rendered)
        ns (load-source! ns-sym source)]
    (testing "the backend satisfies the port"
      (is (port/backend? backend))
      (is (= backend-id (port/backend-id backend)))
      (is (string? (port/render-namespace backend plan))))
    (testing "the emitted source is loadable Clojure"
      (is (some? ns))
      (is (str/includes? source (str "(ns " ns-sym)))
      (is (str/includes? source "defprotocol")))
    (testing "one defprotocol per service, and a service-descriptors map"
      (doseq [service (:services plan)]
        (is (some? (ns-resolve ns (:protocol-sym service)))))
      (is (map? (var-get (ns-resolve ns 'service-descriptors)))))
    (testing "reify + satisfies? work end-to-end on EVERY method of every port"
      (doseq [service (:services plan)]
        (let [protocol (ns-resolve ns (:protocol-sym service))
              proto-sym (symbol (str ns) (str (:protocol-sym service)))
              methods (:methods service)
              impl (binding [*ns* ns]
                     (eval (list* 'reify proto-sym
                                  (map (fn [m] (list (:fn-sym m) '[_# request#]
                                                     (list 'hash-map (:method m) 'request#)))
                                       methods))))]
          (is (seq methods))
          (is (satisfies? @protocol impl))
          (doseq [m methods]
            (let [method-fn (ns-resolve ns (:fn-sym m))]
              (is (var? method-fn))
              (is (= {(:method m) {:ping true}} (method-fn impl {:ping true}))))))))
    (testing "the descriptors resolve their protocol to the LIVE value"
      (let [descriptors (var-get (ns-resolve ns 'service-descriptors))
            own (get descriptors :kiosk.market.v1/own-catalog-service)
            plan-own (first (filter #(= :kiosk.market.v1/own-catalog-service (:id %))
                                    (:services plan)))]
        (is (= "OwnCatalogService" (:service own)))
        (is (= "kiosk.market.v1" (:package own)))
        (is (identical? @(ns-resolve ns 'OwnCatalogService) (:protocol own))
            "the descriptor carries the protocol VALUE, not a quoted symbol")
        (is (= (-> plan-own :methods first :fn-sym) (-> own :methods first :fn)))
        (is (= :kiosk.market.v1/list-own-listings-request
               (-> own :methods first :input)))))))

(deftest native-backend-satisfies-the-shared-contract
  (contract! :native))

(deftest protojure-backend-satisfies-the-shared-contract
  (contract! :protojure))

(defn- refusal-of [spec backend]
  (try (protocols/promote-plan spec {:namespace 'a.b :backend backend})
       (catch clojure.lang.ExceptionInfo e (:error (ex-data e)))))

(deftest both-backends-hold-the-second-method-and-the-refusals
  (testing "a second method of a service is emitted and calls through"
    (let [spec (spec-with-services
                [(service "Svc" "pkg.v1" [(method "First" "pkg.v1")
                                          (method "Second" "pkg.v1")])])]
      (doseq [backend [:native :protojure]]
        (testing (name backend)
          (let [ns-sym (symbol (str "pkg.second." (name backend)))
                ns (load-source! ns-sym (:source (protocols/render
                                                  spec {:namespace ns-sym
                                                        :backend backend})))
                plan (protocols/promote-plan spec {:namespace ns-sym :backend backend})
                methods (-> plan :services first :methods)
                impl (binding [*ns* ns]
                       (eval (list* 'reify (symbol (str ns-sym) "Svc")
                                    (map (fn [m] (list (:fn-sym m) '[_# r#]
                                                       (list 'hash-map (:method m) 'r#)))
                                         methods))))]
            (is (= 2 (count methods)))
            (doseq [m methods]
              (is (= {(:method m) 7} (@(ns-resolve ns (:fn-sym m)) impl 7)))))))))
  (testing "two services with one RPC name are refused on both backends"
    (let [spec (spec-with-services
                [(service "Alpha" "pkg.a" [(method "Get" "pkg.a")])
                 (service "Beta" "pkg.b" [(method "Get" "pkg.b")])])]
      (doseq [backend [:native :protojure]]
        (is (= :hive-domain.emit.protocols/collision (refusal-of spec backend))))))
  (testing "a package-less service is refused on both backends"
    (let [spec (spec-with-services [(service "Greeter" "" [(method "Hi" "")])])]
      (doseq [backend [:native :protojure]]
        (is (= :hive-domain.emit.protocols/no-package (refusal-of spec backend)))))))

;; -----------------------------------------------------------------------------
;; Backend-specific shapes
;; -----------------------------------------------------------------------------

(deftest native-emits-kebab-methods-and-a-pure-table
  (let [plan (protocols/promote-plan @market-domain {:namespace 'acme.ports})
        source (:source (protocols/render @market-domain {:namespace 'acme.ports}))]
    (testing "method names are kebab-cased"
      (is (= '[list-own-listings]
             (-> (first (filter #(= "OwnCatalogService" (:service %))
                                (:services plan)))
                 :methods
                 (->> (mapv :fn-sym))))))
    (testing "the emitted namespace requires nothing"
      (is (not (str/includes? source "(:require"))))
    (testing "service-descriptors is keyed by service id"
      (is (str/includes? source ":kiosk.market.v1/own-catalog-service")))))

(deftest protojure-emits-pascalcase-methods-and-grpc-routes
  (let [plan (protocols/promote-plan @market-domain
                                     {:namespace 'acme.pj :backend :protojure})
        source (:source (protocols/render @market-domain
                                          {:namespace 'acme.pj :backend :protojure}))]
    (testing "method names keep Protojure's PascalCase spelling"
      (is (= '[ListOwnListings]
             (-> (first (filter #(= "OwnCatalogService" (:service %))
                                (:services plan)))
                 :methods
                 (->> (mapv :fn-sym))))))
    (testing "grpc-routes keys the full gRPC path"
      (is (str/includes? source
                         "/kiosk.market.v1.OwnCatalogService/ListOwnListings"))
      (is (str/includes? source
                         "/kiosk.market.v1.SalesHistoryService/GetSalesHistory")))
    (testing "the namespace is still dependency-free"
      (is (not (str/includes? source "(:require"))))))

(deftest both-backends-render-byte-identically-twice
  (doseq [backend [:native :protojure]]
    (testing (name backend)
      (let [a (protocols/render @market-domain {:namespace 'a.b :backend backend})
            b (protocols/render @market-domain {:namespace 'a.b :backend backend})]
        (is (= (:source a) (:source b)))))))

;; -----------------------------------------------------------------------------
;; The protoc boundary
;; -----------------------------------------------------------------------------

(defn- stub-runner
  "An IProtocRunner that records its opts and answers a canned result."
  [record]
  (reify port/IProtocRunner
    (run-protoc [_ opts] (reset! record opts)
      {:exit 0 :out "" :err "" :files ["generated.cljc"]})))

(deftest emit-via-protoc-invokes-the-runner-and-returns-its-result
  (let [seen (atom nil)
        plan (protocols/promote-plan @market-domain
                                     {:namespace 'acme.pj :backend :protojure})
        result (protojure/emit-via-protoc!
                (stub-runner seen) plan
                {:proto-paths ["proto"] :files [market-file] :out "src-gen"})]
    (testing "the runner is handed the invocation"
      (is (= {:backend :protojure
              :namespace 'acme.pj
              :proto-paths ["proto"]
              :files [market-file]
              :out "src-gen"
              :plugin "protoc-gen-clojure"
              :services market-service-ids}
             @seen)))
    (testing "and its result is returned untouched"
      (is (= {:exit 0 :out "" :err "" :files ["generated.cljc"]} result)))))

(deftest emit-via-protoc-refuses-a-non-runner
  (let [plan (protocols/promote-plan @market-domain {:namespace 'acme.pj})]
    (is (= :hive-domain.emit.protocols/no-protoc-runner
           (try (protojure/emit-via-protoc! {:not "a runner"} plan {})
                (catch clojure.lang.ExceptionInfo e (:error (ex-data e))))))))

;; -----------------------------------------------------------------------------
;; The boundary + workspace task
;; -----------------------------------------------------------------------------

(defn- write-module!
  "A generated module on disk: domain-gen.edn, VERSION, and an emitted spec."
  [root module-name spec extra-config]
  (let [dir (io/file root "modules" module-name)
        config (io/file dir "domain-gen.edn")
        spec-file (io/file dir "src-generated" "kiosk" "market" "generated"
                           "v1.cljc")]
    (io/make-parents config)
    (spit config (str "{:project-dir \".\"\n"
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

(deftest emit-writes-a-sibling-cljc-under-the-output-dir
  (let [root (temp-project)
        _ (write-module! root "market" @market-domain " :protocols {}\n")
        [module] (module/discover root)
        result (protocols/emit! module)]
    (is (= 'kiosk.market.generated.v1.protocols (:namespace result)))
    (is (= :native (:backend result)))
    (is (= 3 (:services result)))
    (is (.isFile (io/file (:output-file result))))
    (testing "the written file loads as ordinary Clojure"
      (is (str/includes? (slurp (:output-file result)) "defprotocol")))))

(deftest protocols-task-is-opt-in-when-sweeping
  (let [root (temp-project)]
    (write-module! root "alpha" @market-domain "")
    (write-module! root "beta" @market-domain " :protocols {}\n")
    (testing "a sweep skips modules that do not declare :protocols"
      (is (= ["beta"] (mapv :module (:results (workspace-run root ["protocols"]))))))
    (testing "naming a module emits unconditionally"
      (is (= ["alpha"] (mapv :module (:results (workspace-run root ["protocols" "alpha"]))))))
    (testing "--backend selects the protojure adapter"
      (let [{:keys [results]} (workspace-run root ["protocols" "alpha" "--backend" "protojure"])]
        (is (= :protojure (:backend (first results))))))
    (testing "the module's :protocols :backend is the default"
      (write-module! root "gamma" @market-domain " :protocols {:backend :protojure}\n")
      (is (= :protojure
             (:backend (first (:results (workspace-run root ["protocols" "gamma"])))))))))

;; -----------------------------------------------------------------------------
;; The proto round-trip
;; -----------------------------------------------------------------------------

(deftest proto-metadata-populates-and-survives-validation
  (let [spec @market-domain
        services (get-in spec [:metadata :proto/services])]
    (testing ":metadata :proto/services is populated, one entry per service"
      (is (= market-service-ids (mapv :id services)))
      (is (every? #(= "kiosk.market.v1" (:package %)) services))
      (is (= [:kiosk.market.v1/observe-competitor
              :kiosk.market.v1/list-own-listings
              :kiosk.market.v1/get-sales-history]
             (mapv (comp :id first :methods) services))
          "one RPC per service, in service-id order"))
    (testing "each method carries its input, output and streaming flag"
      (let [own (first (filter #(= :kiosk.market.v1/own-catalog-service (:id %))
                               services))]
        (is (= :kiosk.market.v1/list-own-listings-request
               (-> own :methods first :input)))
        (is (= :kiosk.market.v1/list-own-listings-response
               (-> own :methods first :output)))
        (is (false? (-> own :methods first :streaming?)))))
    (testing "the metadata survives validate!"
      (is (= services
             (get-in (domain/validate! spec) [:metadata :proto/services]))))
    (testing "and compile-domain accepts the spec without disturbing the source"
      (is (map? (domain/compile-domain spec)))
      (is (= services (get-in spec [:metadata :proto/services]))
          "the source spec is untouched by compilation"))
    (testing "the schema stays closed: :metadata is the only open door"
      (is (schema/valid? spec))
      (is (nil? (schema/explain spec))))))

(deftest a-machine-service-is-not-a-port
  (testing "a service whose every RPC is a transition is consumed by behaviour"
    (let [project (temp-project)
          spec (:domain (proto/transpile!
                         {:project-dir (.getAbsolutePath project)
                          :proto-paths [(.getCanonicalPath (io/file fixture-root))
                                        (.getCanonicalPath (io/file "proto"))]
                          :files ["behaviour/caixa.proto"]
                          :namespace 'probe.caixa :output-dir "gen"
                          :domain-id :probe/caixa :domain-version "1.0.0"
                          :tooling? false}))]
      (is (empty? (get-in spec [:metadata :proto/services])))
      (is (= [:caixa/machine] (keys (:machines spec))))
      (is (= :hive-domain.emit.protocols/no-services
             (try (protocols/promote-plan spec {:namespace 'a.b})
                  (catch clojure.lang.ExceptionInfo e (:error (ex-data e)))))))))
