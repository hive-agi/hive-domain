(ns hive-domain.emit.protocols.port
  "The ports a protocol emitter is built from.

   `IProtocolBackend` names itself and renders one `ProtocolPlan` as Clojure
   source. `IProtocRunner` invokes an optional external protoc-gen-clojure and
   answers a map `{:exit :out :err :files}`. `resolve-backend`, `method-symbol` and
   `reserved-symbols` are the multimethods a backend registers against."
  (:require [clojure.string :as str]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; -----------------------------------------------------------------------------
;; Ports
;; -----------------------------------------------------------------------------

(defprotocol IProtocolBackend
  "One rendering strategy for a `ProtocolPlan`."
  (backend-id [this]
    "The keyword id this backend is registered and selected under.")
  (render-namespace [this plan]
    "Clojure source text for `plan` (a validated ProtocolPlan)."))

(defprotocol IProtocRunner
  "The boundary port of an OPTIONAL external protoc-plugin invocation."
  (run-protoc [this opts]
    "Invoke protoc-gen-clojure for `opts`; a map `{:exit :out :err :files}`."))

(defn backend?
  "True when `x` implements `IProtocolBackend`."
  [x]
  (satisfies? IProtocolBackend x))

(def IProtocRunner?
  "Malli schema for a value that implements `IProtocRunner`."
  [:fn {:error/message "must implement hive-domain.emit.protocols.port/IProtocRunner"}
   #(satisfies? IProtocRunner %)])

;; -----------------------------------------------------------------------------
;; OCP seams
;; -----------------------------------------------------------------------------

(defmulti resolve-backend
  "Resolve `backend` to an `IProtocolBackend`.

   An instance passes through untouched, so a caller may hand in its own; a
   keyword is looked up among the registered backends. Anything else \u2014 and
   any keyword no backend claims \u2014 is refused with
   `:hive-domain.emit.protocols/unknown-backend`."
  (fn [backend]
    (if (satisfies? IProtocolBackend backend) ::instance backend)))

(defmethod resolve-backend ::instance
  [backend]
  backend)

(defmethod resolve-backend :default
  [backend]
  (throw (ex-info (str "Unknown protocol backend: " (pr-str backend))
                  {:error :hive-domain.emit.protocols/unknown-backend
                   :backend backend
                   :known (->> (keys (methods resolve-backend))
                               (remove #{::instance :default})
                               sort
                               vec)})))

;; --- naming -----------------------------------------------------------------
;; The symbol a proto method is emitted under is the ONE thing a backend must
;; still decide, and it decides it here, beside its rendering.

(def ^:private camel-boundary #"([a-z0-9])([A-Z])")

(defn kebab-case
  "The default method-symbol rule: `ListOwnListings` -> `list-own-listings`."
  [value]
  (-> (str value)
      (str/replace camel-boundary "$1-$2")
      (str/replace #"[_\s.]+" "-")
      str/lower-case))

(defn pascal-case
  "`list_own_listings` -> `ListOwnListings`; an already PascalCase RPC name is
   unchanged."
  [value]
  (->> (str/split (str value) #"[_\s.\-]+")
       (remove str/blank?)
       (map (fn [segment]
              (str (str/upper-case (subs segment 0 1)) (subs segment 1))))
       (apply str)))

(defmulti method-symbol
  "The Clojure symbol a backend emits a proto method under.

   Dispatches on the backend id, so a backend declares its naming beside its
   rendering; the default kebabs the proto method name."
  (fn [backend _method-name] backend))

(defmethod method-symbol :default
  [_ method-name]
  (symbol (kebab-case method-name)))

(defmulti reserved-symbols
  "The top-level defs a backend emits beside its protocols, as a set of symbols."
  identity)

(defmethod reserved-symbols :default
  [_]
  #{(symbol "service-descriptors")})

(defn emitted-symbols
  "Every top-level symbol `plan` would define: protocols, methods, reserved
   defs."
  [backend plan]
  (concat (map :protocol-sym (:services plan))
          (mapcat (comp (partial map :fn-sym) :methods) (:services plan))
          (reserved-symbols backend)))

(defn class-name?
  "True when the bare symbol `s` resolves to a class in EVERY namespace: one of
   Clojure's default imports (java.lang and the few it adds). A class only
   clojure.core happens to import, such as java.lang.reflect.Type or
   java.lang.reflect.Method, is not one: a fresh namespace defines that name
   as a var."
  [s]
  (and (not (str/includes? (str s) "."))
       (class? (get clojure.lang.RT/DEFAULT_IMPORTS (symbol (str s))))))

(defn core-shadows
  "The emitted symbols of `plan` that name a `clojure.core` var, sorted."
  [backend plan]
  (->> (emitted-symbols backend plan)
       (filter #(var? (ns-resolve (the-ns 'clojure.core) %)))
       (map str)
       sort
       vec))

(m/=> backend? [:=> [:cat :any] :boolean])
(m/=> kebab-case [:=> [:cat :any] :string])
(m/=> pascal-case [:=> [:cat :any] :string])
