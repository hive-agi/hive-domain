(ns hive-domain.workspace.deps
  "The deps.edn files `new` writes, and the one place their versions stand.

   hive-domain itself is written as the coordinate it runs from: the Maven
   version of its jar, the sha of a git dependency, or `:local/root` for a
   checkout."
  (:require [clojure.string :as str]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def versions
  "Library -> the coordinate a new repository gets: the one this repository tests
   with."
  '{org.clojure/clojure {:mvn/version "1.12.8"}
    org.clojure/test.check {:mvn/version "1.1.3"}
    io.github.hive-agi/hive-ansatz {:mvn/version "0.1.9"}
    org.replikativ/ansatz {:mvn/version "0.2.748"}
    io.github.hive-agi/recife {:mvn/version "0.23.1"}
    io.github.hive-agi/hive-recife {:mvn/version "0.2.7"
                                    :exclusions [pfeodrippe/recife]}
    io.github.hive-agi/tla-edn {:mvn/version "0.33.0"}})

(defn known
  "`coordinate`, the one hive-domain runs from; throws when it is nil. Nothing is
   written instead: `RELEASE` in a deps.edn takes another version each time."
  [coordinate]
  (or coordinate
      (throw (ex-info (str "this hive-domain does not say which version it is: its jar has no"
                           " META-INF/maven/io.github.hive-agi/hive-domain/pom.properties;"
                           " run `new` with the published jar, a git dependency or a checkout")
                      {:error :hive-domain.workspace/unknown-version}))))

(defn- pinned
  "The dependency entry of `lib` as text."
  [lib]
  (str lib " " (binding [*print-namespace-maps* false] (pr-str (get versions lib)))))

(defn- generator
  "The dependency entry of hive-domain at `coordinate` as text."
  [coordinate]
  (str "io.github.hive-agi/hive-domain "
       (binding [*print-namespace-maps* false] (pr-str coordinate))))

(defn root-deps
  "The deps.edn at the root of a new repository."
  [coordinate]
  (str "{:paths []\n"
       "\n"
       " :deps {" (pinned 'org.clojure/clojure) "}\n"
       "\n"
       " :aliases\n"
       " ;; Every repository task runs through one alias. Modules are discovered\n"
       " ;; from their domain-gen.edn, so this alias never lists them.\n"
       " {:domain\n"
       "  {:extra-deps {" (generator coordinate) "\n"
       "                ;; test.check powers the generate-then-validate facet of\n"
       "                ;; `verify`; without it that facet skips.\n"
       "                " (pinned 'org.clojure/test.check) "}\n"
       "   :main-opts [\"-m\" \"hive-domain.workspace\"]}\n"
       "\n"
       "  ;; `prove` alone needs the kernel, the model checker, TLC's writer and a\n"
       "  ;; class directory (create classes/ before the JVM starts: recife AOT-\n"
       "  ;; compiles its operators there). Kept off :domain so every other task\n"
       "  ;; stays cheap; none of it enters a published module, which stays\n"
       "  ;; dependency-free data. An ansatz below 0.2.715 does not decide\n"
       "  ;; Int laws with numerals.\n"
       "  :prove\n"
       "  {:extra-paths [\"classes\"]\n"
       "   :extra-deps {"
       (str/join "\n                "
                 (cons (generator coordinate)
                       (map pinned '[io.github.hive-agi/hive-ansatz
                                     org.replikativ/ansatz
                                     io.github.hive-agi/recife
                                     io.github.hive-agi/hive-recife
                                     io.github.hive-agi/tla-edn])))
       "}\n"
       "   :main-opts [\"-m\" \"hive-domain.workspace\" \"prove\"]}}}\n"))

(defn module-deps
  "The deps.edn of one module of a new `modules/*` repository."
  [coordinate]
  (str "{;; The published module is dependency-free DATA. hive-domain is a\n"
       " ;; generator, never a runtime dependency of what ships.\n"
       " :paths [\"src-generated\" \"resources\"]\n"
       "\n"
       " :deps {" (pinned 'org.clojure/clojure) "}\n"
       "\n"
       " :aliases\n"
       " {:generate\n"
       "  {:extra-deps {" (generator coordinate) "}\n"
       "   :main-opts  [\"-m\" \"hive-domain.proto\" \"domain-gen.edn\"]}}}\n"))

(m/=> known [:=> [:cat [:maybe :map]] :map])
(m/=> root-deps [:=> [:cat :map] :string])
(m/=> module-deps [:=> [:cat :map] :string])
