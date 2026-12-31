(ns hive-domain.emit.web.python.module
  "How a generated Python module is named and filed, for every emitter of this
   library."
  (:require [clojure.string :as str]
            [hive-domain.emit.web.port :as port]
            [hive-domain.emit.web.python.spelling :as spelling]
            [hive-domain.fs :as fs]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- package-name?
  "True when `segment` is a lower snake case name and no Python keyword."
  [segment]
  (and (= segment (spelling/snake segment) (str/lower-case segment))
       (not (contains? spelling/keywords segment))))

(defn- segments
  "The names between the dots of `module`."
  [module]
  (str/split (str module) #"\." -1))

(defn require-module!
  "`module` is a symbol of two or more names, such as `demo.counter`: a file at
   the source root could hide a module of the standard library. Refuses as the
   emitter `emitter-id`."
  [emitter-id module]
  (when-not (and (simple-symbol? module)
                 (next (segments module))
                 (every? package-name? (segments module)))
    (port/refuse! emitter-id :python/invalid-module {:module module})))

(defn top-package
  "The first name of `module`."
  [module]
  (first (segments module)))

(defn file-name
  "The path of `module` below its source root: `demo/counter.py`."
  [module]
  (str (fs/namespace-path module) ".py"))
