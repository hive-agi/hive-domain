(ns hive-domain.emit.web.js.module
  "How a generated ES module is asked for and filed, for every emitter of this
   library."
  (:require [hive-domain.emit.web.js.form :as form]
            [hive-domain.emit.web.port :as port]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn require-options!
  "`:module` is the path of the file without its extension, `shop/offers`; `:form`
   is `:js` or `:ts`. Refuses as the emitter `emitter-id`."
  [emitter-id {:keys [module form]}]
  (when-not (and (string? module)
                 (re-matches #"[A-Za-z0-9][A-Za-z0-9_-]*(/[A-Za-z0-9][A-Za-z0-9_-]*)*" module))
    (port/refuse! emitter-id :js/invalid-module {:module module}))
  (when-not (contains? form/extensions form)
    (port/refuse! emitter-id :js/unknown-form
                  {:form form :known (vec (sort (keys form/extensions)))})))

(defn file-name
  "The path of the module below its source root: `shop/offers.ts`."
  [{:keys [module form]}]
  (str module "." (get form/extensions form)))
