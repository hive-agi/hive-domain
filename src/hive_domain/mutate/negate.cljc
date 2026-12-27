(ns hive-domain.mutate.negate
  "Negate mutants beside the conjunct drops of `hive-domain.mutate`, and the
   `:constant-true-guard` class.

   A negate mutant replaces a transition's guard by its negation: on every
   state the original takes the transition the mutant refuses it, so the
   transition is disabled wherever it was enabled. A guard that is the
   constant `true` has nothing to drop: its only conjunct drop gives the same
   machine back and survives every law for a vacuous reason. That drop is
   classed `:equivalent` `:constant-true-guard`, and the negate mutant of the
   same transition carries the judgement."
  (:require [hive-domain.mutate :as mutate]
            [malli.core :as m]
            [hive-domain.declared :as declared]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def NegateMutant
  [:map
   [:transition :qualified-keyword]
   [:kind [:= :negate]]
   [:negated :any]
   [:machine :map]])

(defn negate-mutants
  "One labelled machine per guarded transition of `compiled-machine`, in
   transition order, its guard replaced by `[:not guard]`: `{:transition id
   :kind :negate :negated guard :machine mutant-machine}`. A guard of nil or
   false never holds, so its negation enables the transition; a transition
   that declares no guard has none to negate."
  [compiled-machine]
  (vec (for [[transition-id declaration] (sort-by key (:transitions compiled-machine))
             :let [[_ guard :as declared] (declared/guard declaration)]
             :when declared]
         {:transition transition-id
          :kind :negate
          :negated guard
          :machine (assoc-in compiled-machine [:transitions transition-id :guard]
                             [:not guard])})))

(defn- constant-true-drop?
  "True when `survivor` drops the only conjunct of a guard that is the constant
   `true` in `compiled-machine`: the drop is the original machine."
  [compiled-machine {:keys [transition dropped]}]
  (let [[_ guard :as declared] (declared/guard (get-in compiled-machine
                                                       [:transitions transition]))]
    (boolean (and declared (true? dropped) (= [true] (mutate/conjuncts guard))))))

(defn classify
  "`mutate/classify` of `survivors` (conjunct-drop survivors of
   `compiled-machine`), with every drop of a constant-true guard taken out
   first and classed `{:transition :dropped true :class :constant-true-guard}`
   under `:equivalent`, ahead of the stutter verdicts."
  ([compiled-machine survivors]
   (classify compiled-machine survivors nil))
  ([compiled-machine survivors limit]
   (let [{constant true others false}
         (group-by (comp boolean (partial constant-true-drop? compiled-machine)) survivors)
         classified (if limit
                      (mutate/classify compiled-machine (vec others) limit)
                      (mutate/classify compiled-machine (vec others)))]
     (update classified :equivalent
             #(into (mapv (fn [{:keys [transition]}]
                            {:transition transition :dropped true
                             :class :constant-true-guard})
                          constant)
                    %)))))

(defn- refuted?
  [compiled-machine {:keys [machine]}]
  (boolean (:refuted? (mutate/check-mutant compiled-machine machine))))

(defn negated
  "The negate half of a mutant report of `compiled-machine`: `{:mutants n
   :unjustified [{:transition :negated}] :equivalent [{:transition :negated
   :class}]}`. A negate mutant no invariant, goal, dead-end check or step law
   refutes (`mutate/check-mutant`) is a survivor; survivors are split by
   `mutate/classify` (`:stutter-only`: the transition only ever looped on its
   state), and a refused classification leaves them `:unjustified`."
  [compiled-machine]
  (let [mutants (negate-mutants compiled-machine)
        survivors (into [] (comp (remove (partial refuted? compiled-machine))
                                 (map #(assoc % :dropped (:negated %))))
                        mutants)
        {:keys [unjustified equivalent]} (mutate/classify compiled-machine survivors)
        entry (fn [{:keys [transition dropped]}] {:transition transition :negated dropped})]
    {:mutants (count mutants)
     :unjustified (mapv entry unjustified)
     :equivalent (mapv #(assoc (entry %) :class (:class %)) equivalent)}))

(defn report
  "`mutate/report` of `compiled-machine` (the conjunct drops, through `check-fn`
   when given) with the negate half under `:negated` (`negated`)."
  ([compiled-machine] (report compiled-machine nil))
  ([compiled-machine check-fn]
   (assoc (mutate/report compiled-machine check-fn)
          :negated (negated compiled-machine))))

(def Negated
  [:map {:closed true}
   [:mutants nat-int?]
   [:unjustified [:vector [:map {:closed true}
                           [:transition :qualified-keyword] [:negated :any]]]]
   [:equivalent [:vector [:map {:closed true}
                          [:transition :qualified-keyword] [:negated :any]
                          [:class [:enum :stutter-only]]]]]])

(m/=> negate-mutants [:=> [:cat :map] [:vector NegateMutant]])
(m/=> negated [:=> [:cat :map] Negated])
