(ns hive-domain.core.port
  "The type ports of the neutral core: lowering out, checking in.

   The core knows a neutral type algebra (`hive-domain.core.type`) and nothing
   of any target. Malli, Typed Clojure, Go or any later language is an adapter
   that supplies one or both of these ports; the core depends on the PORT and
   never on an adapter (DIP), and an adapter is added by registration, never by
   an edit here (OCP).

   `TypeLowering` projects a neutral type into one target's form. It is one
   function with a companion, `refusals`, so a caller can ask what would be
   refused WITHOUT throwing: an adapter that cannot express a kind says so, and
   `refusals` is empty exactly when `lower-type` answers. Refusing is never
   approximating — an `:opaque` type another adapter kept is the first case.

   `TypeChecker` is the orthogonal port: whether a value inhabits a type, and
   why not. It takes the `:types` map of a normalized DomainSpec (the TypeDefs,
   as the core holds them today), so an adapter reads the whole registry rather
   than one form at a time. A type id the checker cannot resolve answers a
   validator that is false for every value, never an exception: an unresolvable
   type validates nothing.

   `resolve-lowering` and `resolve-checker` are the registration seams, in the
   shape `hive-domain.emit.protocols.port/resolve-backend` already uses. An
   instance passes through, a keyword is looked up among the registered
   adapters, and anything else is refused naming the keys there are.

   `conformance` is the shared suite every adapter runs from its own test: the
   Liskov test. An adapter is substitutable only if its two answers agree, so
   an adapter that refuses and lowers the same type, or that throws with a
   reason nobody can read, is named here rather than at a call site.

   Both protocols are pure: no namespace here requires a target library."
  (:refer-clojure :exclude [ref]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; -----------------------------------------------------------------------------
;; Ports
;; -----------------------------------------------------------------------------

(defprotocol TypeLowering
  "One target's projection of the neutral type algebra."
  (adapter-id [this]
    "The keyword this adapter is registered and selected under.")
  (lower-type [this type]
    "The target's form for the neutral `type`.

     Throws `ex-info` with `{:reason :cannot-lower :adapter <id> ...}` for a
     type the target cannot express. Never approximate.")
  (refusals [this type]
    "`[{:path [..] :kind <kind> :reason <reason>}]`, every part of `type` this
     adapter would refuse, without throwing, in declaration order.

     Empty exactly when `lower-type` answers for `type`."))

(defprotocol TypeChecker
  "Whether a value inhabits a type of a DomainSpec, and why not."
  (checker-id [this]
    "The keyword this checker is registered and selected under.")
  (validator [this types type-id]
    "`(fn [value] boolean)` for the type `type-id` under the `:types` map.

     A `type-id` the checker cannot resolve answers a validator that is false
     for every value, never an exception.")
  (explain [this types type-id value]
    "Nil when `value` is valid for `type-id`; else data saying why not."))

;; -----------------------------------------------------------------------------
;; Registration
;; -----------------------------------------------------------------------------

(defn- known
  "The registered adapter keys of `resolver`, sorted, without its own methods."
  [resolver]
  (->> (keys (methods resolver))
       (remove #{::instance :default})
       sort
       vec))

(defmulti resolve-lowering
  "Resolve `lowering` to a `TypeLowering`.

   An instance passes through untouched; a keyword is looked up among the
   registered adapters. Anything else — and any keyword no adapter claims — is
   refused with `:hive-domain.core.port/unknown-adapter`."
  (fn [lowering]
    (if (satisfies? TypeLowering lowering) ::instance lowering)))

(defmethod resolve-lowering ::instance
  [lowering]
  lowering)

(defmethod resolve-lowering :default
  [lowering]
  (throw (ex-info (str "Unknown type lowering: " (pr-str lowering))
                  {:error :hive-domain.core.port/unknown-adapter
                   :port :lowering
                   :adapter lowering
                   :known (known resolve-lowering)})))

(defmulti resolve-checker
  "Resolve `checker` to a `TypeChecker`, on the same rules as
   `resolve-lowering` and refusing with the same error."
  (fn [checker]
    (if (satisfies? TypeChecker checker) ::instance checker)))

(defmethod resolve-checker ::instance
  [checker]
  checker)

(defmethod resolve-checker :default
  [checker]
  (throw (ex-info (str "Unknown type checker: " (pr-str checker))
                  {:error :hive-domain.core.port/unknown-adapter
                   :port :checker
                   :adapter checker
                   :known (known resolve-checker)})))

;; -----------------------------------------------------------------------------
;; Conformance
;; -----------------------------------------------------------------------------

(defn- parts
  "The types, and the kept entry forms, directly inside `type`."
  [type]
  (case (:kind type)
    :record (into []
                  (mapcat (fn [field]
                            (cond-> [(:type field)]
                              (contains? field :opaque) (conj (:opaque field)))))
                  (:fields type))
    :list [(:element type)]
    :map [(:key type) (:value type)]
    []))

(defn- foreign-opacities
  "The `:opaque` parts of `type`, `type` included, that `adapter` did not keep:
   the forms no lowering may pass off as its own."
  [adapter type]
  (into []
        (filter #(and (= :opaque (:kind %)) (not= adapter (:adapter %))))
        (tree-seq map? parts type)))

(defn- malformed
  "The refusals of `found` that are not `{:path [..] :kind .. :reason ..}`."
  [found]
  (into []
        (remove (fn [refusal]
                  (and (map? refusal)
                       (vector? (:path refusal))
                       (keyword? (:kind refusal))
                       (keyword? (:reason refusal)))))
        found))

(defn- lowering-outcome
  "`{:lowered form}` when `lowering` answers for `type`, else `{:threw e}`."
  [lowering type]
  (try
    {:lowered (lower-type lowering type)}
    (catch #?(:clj Exception :cljs :default :cljr Exception :lpy python/Exception
              :default :default)
            e
      {:threw e})))

(defn- violations-of
  "The conformance violations of one `[type-id type]`."
  [lowering adapter type-id type]
  (let [found (refusals lowering type)
        outcome (lowering-outcome lowering type)
        lowered? (contains? outcome :lowered)
        threw (:threw outcome)
        data (ex-data threw)
        foreign (foreign-opacities adapter type)]
    (cond-> []
      (and (empty? found) (not lowered?))
      (conj {:type type-id :kind :lowers-when-it-should-refuse
             :detail (or (ex-message threw) (pr-str threw))})

      (and (seq found) lowered?)
      (conj {:type type-id :kind :refuses-but-lowers :detail (vec found)})

      (and threw (not= :cannot-lower (:reason data)))
      (conj {:type type-id :kind :wrong-throw-reason
             :detail {:reason (:reason data) :message (ex-message threw)}})

      (and (seq (malformed found)) lowered?)
      (conj {:type type-id :kind :malformed-refusal
             :detail (vec (malformed found))})

      (and (seq foreign) lowered?)
      (conj {:type type-id :kind :foreign-opaque-lowered
             :detail (vec foreign)}))))

(defn conformance
  "The Liskov suite of `lowering` over `types`, a map or seq of
   `[type-id neutral-type]`.

   For each entry it checks that `refusals` is empty exactly when `lower-type`
   answers, that a throw carries `:reason :cannot-lower`, that a refusal has
   the declared shape, and that an `:opaque` type another adapter kept is
   refused. Answers `{:checked n :violations [..]}`, the count of entries
   examined and every disagreement found."
  [lowering types]
  (let [adapter (adapter-id lowering)]
    (reduce (fn [acc [type-id type]]
              (-> acc
                  (update :checked inc)
                  (update :violations into (violations-of lowering adapter type-id type))))
            {:checked 0 :violations []}
            types)))
