(ns hive-domain.mutant-speed-fixture
  "A spec of several machines and the verdict of every guard mutant of it, for
   the verdict test and for `bench-mutants/profile.clj`.

   Mutants are judged in the two ways a consumer does: `machine-verdicts`
   compiles the spec once and judges each mutated MACHINE; `spec-verdicts`
   checks the whole mutated SPEC again for each mutant of one machine."
  (:require [hive-domain.core :as domain]
            [hive-domain.examples.caixa :as caixa]
            [hive-domain.examples.outbound :as outbound]
            [hive-domain.examples.parcela :as parcela]
            [hive-domain.examples.todo :as todo]
            [hive-domain.mutate :as mutate]
            [hive-domain.mutate.negate :as negate]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn spec
  "The four example machines in one spec."
  []
  (let [specs [(caixa/spec) (parcela/spec) (todo/spec) outbound/spec]]
    (into {:domain/id :mutant-speed/v1 :domain/version "0.1.0"}
          (map (fn [section] [section (into {} (map section) specs)]))
          [:types :operations :laws :machines])))

(defn machine-verdicts
  "Machine id -> the verdict of each of its guard mutants, conjunct drops and
   negations, for every machine of `compiled`."
  [compiled]
  (into (sorted-map)
        (map (fn [[id machine]]
               [id {:dropped (mapv (fn [{:keys [transition dropped] mutant :machine}]
                                     (let [result (mutate/check-mutant machine mutant)]
                                       {:transition transition
                                        :dropped dropped
                                        :killed? (:refuted? result)
                                        :states (:states result)}))
                                   (mutate/guard-mutants machine))
                    :negated (negate/negated machine)}]))
        (:machines compiled)))

(defn spec-verdicts
  "The verdict of `hive-domain.core/check` on `spec` with each guard mutant of
   machine `machine-id` in its place."
  [spec machine-id]
  (mapv (fn [{:keys [transition dropped machine]}]
          (let [{:keys [valid? errors]} (domain/check (assoc-in spec [:machines machine-id] machine))]
            {:transition transition
             :dropped dropped
             :killed? (not valid?)
             :errors (mapv (juxt :subject :reason) errors)}))
        (mutate/guard-mutants (get-in spec [:machines machine-id]))))
