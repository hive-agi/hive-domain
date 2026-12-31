(ns hive-domain.autonomous.ownership
  "What belongs to which start of `hive-domain.autonomous`. Pure, but for the
   reading of `:ended`.

   A start is `{:id :domain :surface :offers :ended}`: the surface it derived,
   what that offers (see `offers`), and an atom that is true once a stop or a
   later start has taken it back. Everything a start registers is marked with
   it. So the live registry itself says what a later start may replace and a stop
   may take: never a tool or a resource something else registered, not even one
   under an id, a name or a URI that the start offered."
  (:require [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private Offer
  [:or [:tuple [:= :tool] :keyword :string] [:tuple [:= :resource] :string]])

(def ^:private Key
  [:tuple [:enum :tool :resource] [:or :keyword :string]])

(defn marked
  "`thing`, a tool or a resource, as one of `start`: the start is its metadata,
   and its id also a key, which a decorator that drops the metadata leaves."
  [start thing]
  (vary-meta (assoc thing ::owner (:id start)) assoc ::start start))

(defn- owner
  "The id of the start that registered `thing`, nil for anything else."
  [thing]
  (or (::owner thing) (:id (::start (meta thing)))))

(defn starts
  "The starts whose tools are in surface `live`, each once."
  [live]
  (vals (into {}
              (keep (fn [tool] (when-let [start (::start (meta tool))] [(:id start) start])))
              (vals (:tools live)))))

(defn offers
  "What surface `s` offers, as `[:tool id name]` and `[:resource uri]`."
  [s]
  (into (mapv (fn [[tool-name tool]] [:tool (:id tool) tool-name]) (:tools s))
        (map (fn [uri] [:resource uri]))
        (keys (:resources s))))

(defn registered-as
  "An offer without the name of its tool: `[:tool id]` or `[:resource uri]`."
  [offer]
  (subvec offer 0 2))

(defn place
  "Where the registry keeps an offer: `[:tool name]` or `[:resource uri]`. Two
   tools can have one id there, but not one name."
  [[kind :as offer]]
  [kind (peek offer)])

(defn renamed
  "The offers of surface `before` whose tool has another name in surface `after`,
   or whose name is another tool's there."
  [before after]
  (let [names (into {} (map (juxt :id :name)) (vals (:tools after)))]
    (vec (for [[tool-name {:keys [id]}] (:tools before)
               :when (or (not= tool-name (get names id tool-name))
                         (not= id (get-in after [:tools tool-name :id] id)))]
           [:tool id tool-name]))))

(defn left-out
  "The offers of surface `before` in whose place surface `after` has nothing."
  [before after]
  (into [] (remove (comp (into #{} (map place) (offers after)) place)) (offers before)))

(defn- shown
  "Surface `live` with the tools and resources whose owner `pred` holds of."
  [live pred]
  (let [chosen #(into {} (filter (comp pred owner val)) %)]
    (-> live (update :tools chosen) (update :resources chosen))))

(defn apart-from
  "Surface `live` without what the starts with these `ids` registered."
  [live ids]
  (shown live (complement (set ids))))

(defn registry-keys
  "What the registry takes `offered`, offers of a start, back by, as `[kind key]`:
   the name of a tool that surface `live` shows as one of a start, because
   something else can have its id; else its id, because something else can have
   its name, and a decorator can hide that or show it under another."
  [live offered]
  (let [seen (into #{} (map registered-as) (offers (shown live some?)))]
    (mapv #(if (seen (registered-as %)) (place %) (registered-as %)) offered)))

(defn held
  "The offers of `start` that are still its own, by what surface `live` shows.
   Something else can use the id of a tool under another name: then both are
   live, and the start still holds its own. One that `live` does not show counts
   as its own when nothing else has its id, name or URI, because a decorator can
   hide a tool. A start that has ended holds nothing."
  [live {:keys [id ended] :as start}]
  (if (or (nil? start) @ended)
    []
    (let [own (into #{} (map registered-as) (offers (shown live #{id})))
          others (into #{} (mapcat (juxt registered-as place))
                       (into (offers (apart-from live [id]))
                             (comp (remove (comp #{id} :id)) (mapcat :offers))
                             (starts live)))]
      (filterv #(or (own (registered-as %))
                    (not-any? others [(registered-as %) (place %)]))
               (:offers start)))))

(defn still-held
  "`start` with no more than it still owns, by what surface `live` shows."
  [live start]
  (let [held (held live start)
        {names :tool uris :resource} (update-vals (group-by first held) #(map peek %))]
    (-> (assoc start :offers held)
        (update-in [:surface :tools] select-keys names)
        (update-in [:surface :resources] select-keys uris))))

(m/=> marked [:=> [:cat :map :map] :map])
(m/=> starts [:=> [:cat :map] [:maybe [:sequential :map]]])
(m/=> offers [:=> [:cat :map] [:vector Offer]])
(m/=> registered-as [:=> [:cat Offer] Key])
(m/=> place [:=> [:cat Offer] Key])
(m/=> registry-keys [:=> [:cat :map [:sequential Offer]] [:vector Key]])
(m/=> renamed [:=> [:cat :map :map] [:vector Offer]])
(m/=> left-out [:=> [:cat :map :map] [:vector Offer]])
(m/=> apart-from [:=> [:cat :map [:sequential :uuid]] :map])
(m/=> held [:=> [:cat :map [:maybe :map]] [:vector Offer]])
(m/=> still-held [:=> [:cat :map :map] :map])
