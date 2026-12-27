(ns stamp-probe
  "REPL probe: expand one `defmachine` against a bundle and report the size
   of the expansion and where the stamp sits."
  (:require [hive-domain.evidence :as evidence]
            [hive-domain.machine :as machine]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn expansion-report
  "`{:stamp-chars :form-chars :largest-form-chars :obligations :held :reference-chars}`
   for the expansion of `declaration` named `sym` over `bundle` (or nil)."
  [sym declaration bundle]
  (let [{:keys [form stamp]} (machine/expansion sym declaration bundle)
        sizes (map (comp count pr-str) (rest form))
        held (first (filter #(and (seq? %) (= 'def (first %))
                                  (re-find #"__proof__" (name (second %))))
                            form))
        reference (:hive/proof (meta (second (second form))))]
    {:stamp-chars (count (evidence/canonical-form stamp))
     :obligations (count (mapcat :obligations (vals (:invariants stamp))))
     :form-chars (reduce + sizes)
     :largest-form-chars (apply max sizes)
     :held (some-> held second name)
     :reference-chars (count (pr-str reference))}))
