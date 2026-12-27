(ns hive-domain.behaviour
  "Dispatch over behaviour notations.

   A behaviour entry is plain data carrying a `:notation`. The multimethod
   keeps the notation open: a second notation (TLA+, a B front end) is a
   `defmethod` in its own namespace and nothing here changes. An entry with a
   notation nobody implements is an error, never a pass.

   Each notation namespace requires THIS one and registers its own method, so
   a caller loads the notation it means and nothing here changes. Requiring a
   notation from here would be a cycle.")

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defmulti check-behaviour
  "Check one behaviour entry against `context` (`:module-dir`, `:runner`,
   `:quint`). Returns `{:ok? bool :verdict kw :detail str}` and, when the
   notation runs more than one check, the per-check `:results`.

   `:ok?` is true only when the tool gave the answer the entry expected, so an
   expected violation that was found is green and an expected violation that
   was not found is red."
  (fn [entry _context] (:notation entry)))

(defmethod check-behaviour :default
  [entry _context]
  {:ok? false
   :verdict :error
   :detail (str "unknown behaviour notation " (pr-str (:notation entry)))})
