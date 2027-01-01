(ns hive-domain.lower.bounds
  "The integer bounds a domain's schemas place on the paths a law reads.

   A path is `[parameter & keys]`. The parameter's type comes from the law's
   `:params`; each key descends one `:map` entry. The answer for a path is
   `{:min m :max n}` with either key absent when the schema does not bound that
   side. A path whose schema cannot be read is simply absent: no bound is ever
   invented.

   A law a method is bound to reads `:input`, `:output` and `:argN`, which its
   `:params` do not declare: `method-params` types them from the method's
   signature. A law bound to several methods is claimed for the values of
   each, so `of-methods` keeps, per path, the smallest interval containing
   every method's bound, and no bound at all when one method leaves the path
   unbounded.

   A path whose schema is a closed `:enum` or `:boolean` has an ENCODING
   instead: its members in declaration order (`false` before `true`), each
   coded by its index, so the path ranges over `0..n-1`.

   Every reader here raises the domain's type once into an index of neutral
   types and answers from that (`hive-domain.core.bounds`)."
  (:require [hive-domain.adapter.malli :as adapter]
            [hive-domain.core.bounds :as neutral]
            [malli.core :as m]
            [hive-domain.own-registry :as own-registry]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- index
  "`{type-id neutral-type}` of a domain's `:types`."
  [types]
  (into {} (map (fn [[type-id definition]] [type-id (adapter/raise (:schema definition))]))
        types))

(defrecord ^:private Raised [types index])

(defn raised
  "Internal to hive-domain, public only because other namespaces of the library
   call it. A domain's `types` with their index, raised once at the first
   question. Every reader of this namespace takes it in place of the `types`; a
   caller with many questions about the same types asks them through it. It is
   no types map: a type id looked up in it answers nil."
  [types]
  (if (instance? Raised types) types (->Raised types (delay (index types)))))

(defn- query
  "`f` over the index of `types`, raised here unless they are `raised`."
  [f types & args]
  (apply f (if (instance? Raised types) @(:index types) (index types)) args))

(defn interval
  "The bounds the schema `form` places on an integer, `{}` when it places none."
  [types form]
  (query neutral/interval types (adapter/raise form)))

(defn of-paths
  "Path -> bounds for every one of `paths` the schemas bound.

   `types` is the domain's normalized `:types`; `params` is the law's
   parameter-name -> type-id map."
  [types params paths]
  (query neutral/of-paths types params paths))

(defn members
  "The members of the closed finite schema `form` in encoding order: an
   `:enum`'s in declaration order, `[false true]` for `:boolean`. Nil for any
   other schema, and for an enum whose members are not pairwise distinct."
  [types form]
  (query neutral/members types (adapter/raise form)))

(defn encodings
  "Path -> members (see `members`) for every one of `paths` whose schema is a
   closed `:enum` or `:boolean`. `types` and `params` are read as by
   `of-paths`."
  [types params paths]
  (query neutral/encodings types params paths))

(defn type-refusal
  "Why a law over `paths` cannot be stated over the integers, or nil.

   `{:reason :type-with-own-registry :paths [...]}` when the type of any of
   `params` carries a `:registry` (`hive-domain.own-registry/refusal`). Else
   `{:reason :path-not-an-integer :paths [...]}`: every path needs a
   type known from `params` whose values are integers, or members of the
   encoding the law is lowered with: `encodings`, path -> members, exactly as
   the obligation carries it. A parameter without a type, a field that may be
   absent and an enum nobody encodes are refused. `types` and `params` are read
   as by `of-paths`."
  [types params encodings paths]
  (or (own-registry/refusal (if (instance? Raised types) (:types types) types) params)
      (when-let [found (seq (query neutral/unfaithful-paths types params encodings paths))]
        {:reason :path-not-an-integer :paths (vec found)})))

(defn never-nil?
  "True when every value of the parameter's type has a value other than nil at
   `path`, `[parameter & keys]`. False for a type with a `:registry` of its own
   and for one that Malli cannot read. `types` and `params` are read as by
   `of-paths`."
  [types params path]
  (let [plain (if (instance? Raised types) (:types types) types)
        found (when-not (own-registry/refusal plain (select-keys params [(first path)]))
                (query neutral/type-below types params path))]
    (try (and (some? found)
              (not (m/validate (adapter/lower found) nil
                               {:registry (merge (m/default-schemas) (update-vals plain :schema))})))
         (catch #?(:clj Exception :cljs :default) _ false))))

(defn element
  "The schema of the elements of the vector every value of the parameter's type
   has at `path`, or nil. `types`, `params` and `path` are read as by
   `never-nil?`."
  [types params path]
  (some-> (query neutral/element-below types params path) adapter/lower))

(defn method-params
  "Parameter -> type-id for the variables a method binds a law's environment
   to: `:input` and `:arg0` are the first signature type, `:argN` the nth,
   `:output` the output type. `:args`, the whole argument vector, has no single
   type and is left out."
  [{:keys [signature output]}]
  (cond-> (into {}
                (map-indexed (fn [position type-id]
                               [(keyword (str "arg" position)) type-id]))
                signature)
    (seq signature) (assoc :input (first signature))
    (some? output) (assoc :output output)))

(defn hull
  "The smallest interval containing both `a` and `b`. A side either leaves
   open stays open."
  [a b]
  (cond-> {}
    (and (:min a) (:min b)) (assoc :min (min (:min a) (:min b)))
    (and (:max a) (:max b)) (assoc :max (max (:max a) (:max b)))))

(defn of-typings
  "Path -> bounds for the `paths` of a law read under several `typings`, each a
   parameter -> type-id map: the `hull` of the path's bounds under every one,
   absent when one leaves the path unbounded. So every value the law meets
   under some typing satisfies the bound stated."
  [types typings paths]
  (let [per-typing (mapv #(of-paths types % paths) typings)]
    (into {}
          (keep (fn [path]
                  (let [found (map #(get % path) per-typing)]
                    (when (and (seq found) (every? some? found))
                      (let [joined (reduce hull found)]
                        (when (seq joined) [path joined]))))))
          paths)))

(defn of-methods
  "Path -> bounds for the `paths` of a law that `methods` bind.

   Each method types the law's environment through `method-params`; a
   parameter the law declares in `params` keeps its declared type. The bounds
   are those of all methods together (`of-typings`). With no method this is
   `of-paths` over `params` alone."
  [types params methods paths]
  (if (empty? methods)
    (of-paths types params paths)
    (of-typings types (map #(merge (method-params %) params) methods) paths)))

(m/=> members [:=> [:cat [:maybe :map] :any] [:maybe [:vector :any]]])
(m/=> type-refusal
  [:=> [:cat [:maybe :map] [:maybe :map] [:maybe :map] [:sequential [:vector :any]]]
   [:maybe :map]])
(m/=> encodings
  [:=> [:cat [:maybe :map] [:maybe :map] [:sequential [:vector :any]]]
   [:map-of [:vector :any] [:vector :any]]])
