(ns hive-domain.glue.route
  "The failure route of each effectful transition: the internal pure step that
   records a failed, ambiguous or expired effect. A route is part of the
   reviewed table. It is derived only when one candidate exists, and refused
   when its result cannot be told from success."
  (:require [hive-domain.deadlock :as deadlock]
            [hive-domain.glue.data :as data]
            [hive-domain.transition :as transition]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- candidate? [{:keys [direction effect]}]
  (and (= :internal direction) (= :pure effect)))

(defn- only
  "The single element of `found`, else a refusal under `none` or `several` that
   names what was found."
  [{:keys [refuse!]} found [none several] site]
  (case (count found)
    0 (refuse! none site)
    1 (first found)
    (refuse! several (assoc site :candidates (vec found)))))

(defn- derived [{:keys [entries rules] :as context} site]
  (let [ids (sort (keep (fn [[id row]] (when (candidate? row) id)) entries))
        id (only context ids [:no-failure-route :several-failure-routes] site)]
    {:transition id
     :input (only context (:input-domain (get rules id))
                  [:no-failure-input :several-failure-inputs]
                  (assoc site :failure-transition id))}))

(defn- checked [{:keys [refuse! entries rules]} {:keys [transition input] :as route} site]
  (let [site (assoc site :failure-transition transition)]
    (when-not (candidate? (get entries transition))
      (refuse! :bad-failure-route site))
    (let [value (try (data/plain input)
                     (catch clojure.lang.ExceptionInfo _ (refuse! :bad-failure-input site)))]
      (when-not (some #(= value %) (:input-domain (get rules transition)))
        (refuse! :bad-failure-input site))
      (assoc route :input value))))

(defn- pre-states
  "The states `rule` may start its effect from, each with its success results."
  [rule states]
  (let [index (transition/domain-index rule)]
    (keep (fn [state]
            (when-let [results (seq (keep #(transition/step rule index state %) (:input-domain rule)))]
              [state (set results)]))
          states)))

(defn- check-enabled!
  "The route must be enabled before the effect, in every declared state."
  [{:keys [refuse!]} rule after site]
  (doseq [[before _] (pre-states rule (:state-domain rule))]
    (when-not (after before)
      (refuse! :disabled-failure-route (assoc site :state before)))))

(defn- check-distinct! [{:keys [refuse! reachable]} rule after site]
  (doseq [[before successes] (pre-states rule @reachable)
          :let [result (after before)]]
    (when (contains? successes result)
      (refuse! :failure-looks-like-success (assoc site :state before :result result)))))

(defn- check-effect! [{:keys [rules] :as context} id {:keys [transition input same-as-success]}]
  (let [rule (get rules id)
        failure (get rules transition)
        index (transition/domain-index failure)
        after #(let [next-state (transition/step failure index % input)]
                 (when (and next-state (transition/in-state-domain? failure index next-state))
                   next-state))
        site {:transition id :failure-transition transition}]
    (check-enabled! context rule after site)
    (when-not same-as-success
      (check-distinct! context rule after site))))

(defn- reachable-states
  "States reachable from `initial`; every declared state when the exploration
   stops at its limit, so a cut-short search never hides a collision."
  [rules initial]
  (let [{:keys [states complete?]} (deadlock/reachable {:initial initial :transitions rules})]
    (if complete?
      states
      (distinct (mapcat :state-domain (vals rules))))))

(defn- routed [context id {:keys [effect failure] :as row}]
  (let [site {:transition id}]
    (if (= :pure effect)
      (do (when failure ((:refuse! context) :failure-on-pure site)) row)
      (let [route (if failure (checked context failure site) (derived context site))]
        (check-effect! context id route)
        (assoc row :failure (data/plain route))))))

(defn with-routes
  "`entries` (transition id -> binding row) with the checked `:failure` route of
   every effectful row. `rules` are the compiled transitions and `refuse!` is
   called with a reason and a site; it must throw."
  [{:keys [entries rules initial] :as context}]
  (let [context (assoc context :reachable (delay (reachable-states rules initial)))]
    (into (sorted-map) (map (fn [[id row]] [id (routed context id row)])) entries)))
