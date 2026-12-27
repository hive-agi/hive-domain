(ns hive-domain.emit.component-names
  "The name of a law's recife component, computed in one place, and the table
   that maps component names back to law ids.

   `component-name` is a pure, total, injective function of the FULL law id
   (namespace and name). Nothing downstream parses a component name back into a
   law id: it looks the name up in `table`. Recife munges a component's name
   into a TLA+ identifier; two laws of one model whose names would munge to the
   same identifier are refused with `:identifier-collision`, naming both law
   ids and the identifier.

   Pure: nothing here loads recife."
  (:require [clojure.string :as str]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def reasons
  "The closed set of reasons the recife lowering refuses a model for.

     :identifier-collision two law ids of one model yield the same recife
                           identifier"
  #{:identifier-collision})

(def reserved
  "Names the lowering gives its own forms; no law component may take one."
  #{"hive-domain-stays-in-domain" "explorer" "advance" "initial-state"
    "transitions" "model-spec" "component-laws"})

(defn- escape
  "`part` with `+` written `+p`, `_` written `+u` and `.` written `+d`: the
   result holds no `_` or `.`, never holds `++` and never ends in `+`."
  [part]
  (-> part (str/replace "+" "+p") (str/replace "_" "+u") (str/replace "." "+d")))

(defn component-name
  "The recife component name of law `law-id`: `<ns>++<name>` with each part
   escaped, or the escaped name alone for an unqualified id. Injective, because
   an escaped part never holds `++` nor ends in `+`. It holds no `_`, so the
   name recife reports back (munged to a TLA+ identifier, then demunged) is
   the name itself."
  [law-id]
  (if-let [ns-part (namespace law-id)]
    (str (escape ns-part) "++" (escape (name law-id)))
    (escape (name law-id))))

(defn identifier
  "The TLA+ identifier recife derives from component name `component`, up to
   the namespace prefix every component of one model shares."
  [component]
  (str/replace (munge component) "." "___"))

(defn- collision
  [law-ids]
  (let [by-identifier (group-by (comp identifier component-name) law-ids)
        clash (some (fn [[ident ids]] (when (< 1 (count ids)) [ident ids])) (sort by-identifier))
        taken (some #(when (reserved (component-name %)) %) law-ids)]
    (cond clash {:reason :identifier-collision :identifier (first clash)
                 :laws (vec (sort-by str (second clash)))}
          taken {:reason :identifier-collision :identifier (component-name taken)
                 :laws [taken]})))

(defn table
  "`{:component->law {name law-id} :law->component {law-id name}}` for the
   `law-ids` of one model. Throws ex-info with `:reason :identifier-collision`,
   the colliding `:laws` and the `:identifier`, when two ids yield one recife
   identifier or an id takes a name the lowering reserves."
  [law-ids]
  (let [law-ids (vec (distinct law-ids))]
    (when-let [refusal (collision law-ids)]
      (throw (ex-info (str "Recife lowering refused: law ids " (pr-str (:laws refusal))
                           " yield the identifier " (:identifier refusal))
                      refusal)))
    {:component->law (into (sorted-map) (map (juxt component-name identity)) law-ids)
     :law->component (into (sorted-map-by #(compare (str %1) (str %2)))
                           (map (juxt identity component-name)) law-ids)}))

(defn plan-law-ids
  "The ids of every law a machine plan lowers to a component, safety first."
  [plan]
  (mapv :id (concat (:invariants plan) (:liveness plan))))

(defn refusal
  "The refusal data of `table` on `law-ids`, or nil when it is accepted."
  [law-ids]
  (try (table law-ids) nil
       (catch clojure.lang.ExceptionInfo e
         (when (reasons (:reason (ex-data e))) (ex-data e)))))

(m/=> component-name [:=> [:cat :keyword] :string])
(m/=> identifier [:=> [:cat :string] :string])
(m/=> table [:=> [:cat [:sequential :keyword]] :map])
(m/=> plan-law-ids [:=> [:cat :map] [:vector :keyword]])
(m/=> refusal [:=> [:cat [:sequential :keyword]] [:maybe :map]])
