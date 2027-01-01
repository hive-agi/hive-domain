(ns hive-domain.emit.recife.fairness
  "The declared fairness of a move as a Recife fairness component that reads the
   machine state alone.

   Recife's own `:fair` metadata compares whole successors, and each successor
   names the process that made it under `:recife/metadata`, while the VIEW that
   Recife gives TLC hides that name. With the two together, false temporal laws
   passed on machines where two moves have one effect; where TLC loses the
   endless run is not known. Here a step takes every move that has its effect,
   whichever process made it, as in the printed TLA+ module."
  (:require [hive-domain.transition :as transition]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn enabled?
  "True when `move` is enabled in the machine state `state` and changes it."
  [transitions state {:keys [transition input]}]
  (let [next-state (transition/step (get transitions transition) state input)]
    (and (some? next-state) (not= state next-state))))

(defn taken?
  "True when the step from `state` to `next-state` is one `move` makes."
  [transitions state next-state {:keys [transition input]}]
  (and (not= state next-state)
       (= next-state (transition/step (get transitions transition) state input))))

(defmacro defmove-fairness
  "Declare the fairness of one move, `:weak` or `:strong`, as a Recife fairness
   component. `process` is the name of the step that makes the move.

   The action is `enabled /\\ (step \\/ taken)`. `step` stands before `taken`
   because TLC asks whether the action is enabled before the next state has a
   value, and `step` gives it one. The caller requires recife.core and holds the
   machine's `transitions`."
  [component process move strength]
  (let [id #(keyword (str (ns-name *ns*)) (str %))
        operator (case strength :weak :fair :strong :fair+)]
    `(def ~component
       (let [enabled# (recife.core/temporal-property
                       ~(id (str component "-enabled"))
                       (fn [db#]
                         (enabled? ~'transitions (:hive-domain/state db#) '~move)))
             taken# (recife.core/temporal-property
                     ~(id (str component "-taken"))
                     (fn [db# next-db#]
                       (taken? ~'transitions (:hive-domain/state db#)
                               (:hive-domain/state next-db#) '~move))
                     {:action? true})
             step# (recife.core/parse [:call ~(id process) '~'self [:current-state]])
             action# (str "(" (:form enabled#) " /\\ ((" step# ") \\/ " (:form taken#) "))")]
         (with-meta
           {:name ~(id component)
            :property ~strength
            :operator {:identifier '~(symbol (munge (str component)))
                       :identifiers (into (:identifiers enabled#) (:identifiers taken#))
                       :form (recife.core/parse
                              [:for-all {'~'self #{~(id process)}} [~operator [:raw action#]]])
                       :recife.operator/type :fairness}}
           {:type :recife.core/Fairness})))))

(defn forms
  "One `defmove-fairness` form per move of `moves` whose transition declares
   `:fairness`. `name-of` gives the name of a move's step. Throws on a fairness
   that is not `:weak` or `:strong`."
  [name-of transitions moves]
  (into []
        (keep (fn [{:keys [transition] :as move}]
                (when-let [[_ strength] (find (get transitions transition) :fairness)]
                  (when-not (#{:weak :strong} strength)
                    (throw (ex-info "Unknown Recife transition fairness"
                                    {:transition transition :fairness strength})))
                  (list `defmove-fairness (symbol (str "hive-domain-fair-" (name-of move)))
                        (name-of move) move strength))))
        moves))

(m/=> enabled? [:=> [:cat :map :map :map] :boolean])
(m/=> taken? [:=> [:cat :map :map :map :map] :boolean])
(m/=> forms [:=> [:cat ifn? :map [:sequential :map]] [:vector :any]])
