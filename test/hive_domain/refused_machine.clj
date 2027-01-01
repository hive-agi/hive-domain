(ns hive-domain.refused-machine
  "Compiling a fixture `check` refuses for a reachable domain exit (a twin, a
   mutant, a counterexample), for the tests that measure it in a later layer.
   Each caller names the refusals it expects, so a refusal nobody expected
   fails the fixture instead of being swallowed."
  (:require [hive-domain.core :as domain]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def exit
  "The reason `check` gives for an enabled step, from a reachable state, that
   leaves the finite state domain."
  :enabled-transition-leaves-finite-state-domain)

(def exit-only
  "The refusal set of a fixture whose single defect is one domain exit."
  #{exit})

(defn exits
  "The domain exits `check` refuses `spec` for, one per transition, each as
   `{:transition :state :input :next}`."
  [spec]
  (for [{:keys [subject reason] :as error} (:errors (domain/check spec))
        :when (= exit reason)]
    (assoc (select-keys error [:state :input :next]) :transition (peek subject))))

(defn compiled
  "The artifact `hive-domain.core/compile-unchecked` answers for `spec`, with
   the `options` of `compile-domain`. Throws unless `check` refuses `spec` with
   exactly the `reasons` named here, and for nothing else: each fixture states
   what it is refused for, so a refusal nobody expected fails it."
  ([spec reasons] (compiled spec reasons nil))
  ([spec reasons options]
   (let [{:keys [domain errors]} (domain/check spec)
         produced (set (map :reason errors))
         expected (set reasons)]
     (when-not (= expected produced)
       (throw (ex-info "The fixture is not refused with the reasons it names"
                       {:expected expected :reasons produced
                        :subjects (mapv :subject errors)})))
     (domain/compile-unchecked domain options))))

(def law-breaks
  "The reasons `check` gives for a law that a reachable state or step breaks."
  #{:reachable-violates-invariant :step-violates-law})

(defn step-breaks-only
  "`compiled` for a fixture whose only expected refusal is a step that breaks a
   law: the machine stays in its domain and keeps every invariant."
  [spec]
  (compiled spec #{:step-violates-law}))

(defn exits-only
  "`compiled` for a fixture whose expected refusals are domain exits, and the
   laws the same defect breaks (`law-breaks`): which laws those are is what the
   later layers measure. Any other refusal fails the fixture."
  ([spec] (exits-only spec nil))
  ([spec options]
   (let [reasons (map :reason (:errors (domain/check spec)))]
     (compiled spec (into exit-only (filter law-breaks) reasons) options))))
