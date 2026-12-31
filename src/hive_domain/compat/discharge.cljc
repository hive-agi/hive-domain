(ns hive-domain.compat.discharge
  "One compatibility obligation judged by a backend: proved, enumerated over a
   bounded domain, or only lowered. Each says which it was, and only a proof is
   `:proven`."
  (:require [hive-domain.expr :as expr]
            [hive-domain.lower.ansatz :as ansatz]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn kind
  "How `backend` judges an obligation: by `:proof`, over a bounded `:model`, by
   the lowering alone (`:lower`), or nil when it does not."
  [backend]
  (cond
    (:prove backend) :proof
    (contains? backend :model) :model
    (true? (:lower backend)) :lower
    :else nil))

(defn- unsupported
  "The `:unsupported` result of `obligation` for `refusal`, under the refusal's
   own reason: the precise cause, not the bucket it falls in."
  [obligation refusal]
  {:law (:law obligation)
   :status :unsupported
   :reason (or (:reason refusal) (:reason obligation) :outside-the-ansatz-subset)
   :refusal refusal})

;; ------------------------------------------------------------ enumeration

(defn- states
  "Every map from `vars` to a value of its domain, in a stable order. A domain
   that leaves a variable out is the default `-2..2`: a bounded check never
   silently ranges over nothing."
  [vars domain]
  (let [domain (cond (fn? domain) domain
                     (map? domain) #(get domain %)
                     (sequential? domain) (constantly domain)
                     :else (constantly nil))]
    (reduce (fn [acc x] (for [s acc d (or (seq (domain x)) (range -2 3))] (assoc s x d)))
            [{}] (sort vars))))

(defn- outcome
  "Whether `expression` `:holds` in `state` or is `:broken` there; `:undecided`
   when its evaluation raises, as an ordering of a field the state lacks does."
  [expression state]
  (try (if (true? (expr/evaluate expression state)) :holds :broken)
       (catch #?(:clj Exception :cljs :default) _ :undecided)))

(defn- searched
  "`[outcome state]` for the first state over `domain` that breaks `expression`,
   else for the first that does not decide it, else nil."
  [expression domain]
  (reduce (fn [found state]
            (case (outcome expression state)
              :broken (reduced [:broken state])
              :undecided (or found [:undecided state])
              found))
          nil
          (states (expr/variables-in expression) domain)))

(defn- undecided
  "The refusal of a half `state` does not decide, with the `:paths` that have no
   value there."
  [expression state]
  {:reason :assertion-not-evaluated :state state
   :paths (filterv #(nil? (get-in state %)) (expr/read-paths (expr/unrolled expression)))})

(defn- enumerated
  "`obligation` over the bounded `domain`: `:refuted` with the state that breaks
   it; `:unsupported` when none does and one does not decide it; else `:checked`,
   which says no more than that this domain holds no such state."
  [{:keys [law expression] :as obligation} domain]
  (let [[found state] (searched expression domain)]
    (case found
      :broken {:law law :status :refuted :checked :model :counterexample state}
      :undecided (assoc (unsupported obligation (undecided expression state)) :checked :model)
      {:law law :status :checked :checked :model})))

;; ---------------------------------------------------------------- lowering

(defn- lowered
  "`obligation` lowered and not proved."
  [obligation]
  (let [answer (ansatz/lower obligation)]
    (if (= :lowered (:status answer))
      {:law (:law obligation) :status :lowered :checked :lower}
      (unsupported obligation (dissoc answer :status :law)))))

;; ---------------------------------------------------------------- judging

(defn- refused
  "The result of an `obligation` its statement refused. A state of the bounded
   `:model` that breaks it is kept, since a refutation is sound even where a
   proof is not."
  [backend obligation]
  (cond-> (unsupported obligation (:refusal obligation))
    (= :model (kind backend))
    (merge {:checked :model}
           (select-keys (enumerated obligation (:model backend)) [:counterexample]))))

(defn judged
  "The result of `obligation` under `backend`: a proof backend through
   `hive-domain.proof`, a bounded `:model` domain by enumeration, or the lowering
   alone. Only the first can answer `:proven`.

   An obligation its statement already refused (`:unsupported`) stays so
   whatever the backend, with the reason and refusal its statement carried: a
   proof backend is not asked to lower it, so the precise cause is not flattened
   into a lowering refusal."
  [backend obligation]
  (if (= :unsupported (:status obligation))
    (refused backend obligation)
    (case (kind backend)
      :proof #?(:clj ((requiring-resolve 'hive-domain.proof/attempt) backend obligation)
                :cljs {:law (:law obligation) :status :unsupported
                       :reason :no-proof-backend})
      :model (enumerated obligation (:model backend))
      :lower (lowered obligation)
      {:law (:law obligation) :status :unsupported :reason :no-backend})))
