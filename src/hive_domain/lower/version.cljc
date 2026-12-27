(ns hive-domain.lower.version
  "The version of the reading that turns laws into theorems.

   A certificate proves a theorem, and a stamp calls a law proven because of
   how the lowering reads the law. When that reading was wrong, a stored stamp
   is wrong although its certificate still checks. So bundles and stamps carry
   the version they were made under, and one of another version, or of none, is
   stale.

     1  never written down: obligation ids could collide, invariants were
        proven from siblings that were not, and values that are no integers
        were read as integers
     2  ids are injective, a certificate records what it assumes, and only
        paths of an exactly encoded type are quantified
     3  a parameter is bound by its role and has the type of each use of the
        law, and a theorem covers the values of every use; before, a false law
        could pass the kernel, or the model checker under another name for its
        state
     4  a step law is proven at the machine's states, never at a narrower type
        of its transition; before, one false at a reachable step could pass")

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def lowering
  "Raise this whenever a law may lower to another theorem, or a proven theorem
   may say less about its law, than before."
  4)

(defn older?
  "True when `evidence` was made under an earlier version, or names none."
  [evidence]
  (< (:lowering/version evidence 1) lowering))

(defn current?
  "True when `evidence`, a bundle or a proof stamp, was made under `lowering`."
  [evidence]
  (= lowering (:lowering/version evidence)))
