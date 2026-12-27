(ns hive-domain.examples.order
  "One `.proto` file, many languages.

   `examples/order/proto/order/v1/order.proto` says what an order may do. The
   task `gen` made the spec `examples/order/src/order.cljc` from it. This program
   writes the rules of that spec as code: Go, TypeScript, Elm, Python and
   Clojure.

   Before a file is written, its code runs on every case of the model, with the
   tools of its own language. A wrong answer, or a missing tool, means that no
   file is written.

   Run it from the root of the repository. It needs go, node, deno, elm and
   python3; a language without its tools is reported and left out.

     clojure -M:dev:emit-js:emit-elm:emit-python -m hive-domain.examples.order"
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [hive-domain.core :as domain]
            [hive-domain.emit.go :as go]
            [hive-domain.emit.web :as web]
            [hive-domain.module :as module]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def languages
  "Each language, the directory of its files, and the options of its emitter."
  [{:language "Go" :directory "go" :emitter :go :options {:package "order"}}
   {:language "TypeScript" :directory "typescript" :emitter :js
    :options {:module "order" :form :ts}}
   {:language "Elm" :directory "elm" :emitter :elm :options {:module 'Order}}
   {:language "Python" :directory "python" :emitter :python 
    :options {:module 'shop.order}}
   {:language "Clojure" :directory "clojure" :emitter :cljc
    :options {:namespace 'shop.order}}])

(def machine
  "The service `Orders` of the `.proto` file, as the spec names it."
  :order.v1/orders)

(defn compiled
  "The compiled spec of `examples/order`, read as data."
  []
  (domain/compile-domain (module/read-spec (module/describe (io/file "examples" "order")))))

(defn installed?
  "Is the emitter of this language on the classpath? Go is part of the library."
  [{:keys [emitter]}]
  (or (= :go emitter) (contains? (web/installed) emitter)))

(defn render
  "The code in this language as `{path text}`. Nothing is run."
  [compiled {:keys [emitter options]}]
  (:files (if (= :go emitter)
            (go/render compiled machine options)
            (web/render emitter compiled machine options))))

(defn write!
  "Run the code in this language against the model, then write it below `root`."
  [compiled root {:keys [emitter directory options]}]
  (let [target (str (io/file root directory))]
    (if (= :go emitter)
      (go/emit! compiled machine options target)
      (web/emit! emitter compiled machine (assoc options :dir target)))))

(defn line
  "What happened to this language, in one line."
  [{:keys [language]} {:keys [status reason export-header]}]
  (if (= :emitted status)
    (str language ": " (:count export-header) " cases, all agree with the model")
    (str language ": nothing written, " (pr-str reason))))

(defn lines
  "Write every language below `root`. Answers one line for each."
  [root]
  (let [compiled (compiled)]
    (mapv (fn [language]
            (line language
                  (if (installed? language)
                    (write! compiled root language)
                    {:reason :emitter-not-on-the-classpath})))
          languages)))

(defn -main
  "Write the code below `root`, by default the directory that is in Git."
  [& [root]]
  (println (str/join "\n" (lines (or root (str (io/file "examples" "order" "generated"))))))
  (shutdown-agents))
