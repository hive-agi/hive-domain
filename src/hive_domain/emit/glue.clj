(ns hive-domain.emit.glue
  "Source text that a module with a reviewed glue table gets after its spec:
   the manifest, the table, the preview and driver constructors, and the JVM
   host side (a config skeleton, the host and one function per transition)."
  (:require [clojure.string :as str]
            [hive-domain.fs :as fs]
            [hive-domain.glue :as glue]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private entries
  "Direction -> function prefix and where the host keeps its entry."
  {:command {:prefix "request-" :path [:port :request!]}
   :observation {:prefix "observe-" :path [:runtime :observe!]}
   :internal {:prefix "internal-" :path [:runtime :internal!]}})

(defn- function-name [[id {:keys [direction]}]]
  (str (get-in entries [direction :prefix]) (name id) "!"))

(defn- check-names! [{:keys [machine transitions]}]
  (doseq [[function rows] (sort-by key (group-by function-name transitions))
          :when (next rows)]
    (throw (ex-info (str "Invalid glue for " machine ": two transitions would be " function)
                    {:error :hive-domain.glue/invalid :reason :same-function-name :machine machine
                     :function function :transitions (mapv key rows)}))))

(defn- on-jvm [form]
  (str "#?(:clj\n" (fs/indent-form form) ")\n"))

(defn- docstring [[id {:keys [direction effect]}]]
  (str/join "\n   "
            (remove nil?
                    [(str (str/capitalize (name direction)) " " id
                          (if (= :pure effect) ", no effect." (str ", effect " effect ".")))
                     (if (= :pure effect)
                       "Answers :ack or :refused."
                       "Answers :reserved (accepted, NOT done yet) or :refused.")
                     (when-not (= :command direction)
                       "Answers :buffered (kept, NOT applied yet) while an effect is in flight.")])))

(defn- transition-function [[id {:keys [direction]} :as row]]
  (let [call (str "((get-in host " (get-in entries [direction :path]) ") " id " input")]
    (on-jvm
     (str "(defn " (function-name row) "\n"
          "  \"" (docstring row) "\"\n"
          (if (= :command direction)
            (str "  ([host input]\n   " call "))\n"
                 "  ([host input expected-version]\n   " call " expected-version)))")
            (str "  [host input]\n  " call "))"))))))

(defn- skeleton [{:keys [transitions]}]
  (let [effects (sort (into #{} (comp (map :effect) (remove #{:pure})) (vals transitions)))]
    (on-jvm
     (str "(defn host-config\n"
          "  \"What a person writes: one leaf (fn [intent done!] ...) per effect and\n"
          "   the timeout. A leaf must call its done! with :ack, :failure (definitely\n"
          "   not applied) or :ambiguous; returning one of them settles nothing.\"\n"
          "  []\n"
          "  {:timeout-ns nil\n   :leaves\n   {"
          (str/join "\n    " (map #(str % " nil") effects))
          "}})"))))

(def ^:private constructor
  (on-jvm
   (str "(defn host\n"
        "  \"Run a filled in (host-config): a worker, a tick and the buffer. Returns\n"
        "   {:port :runtime}; application callers need only {:port ...}.\"\n"
        "  [config]\n"
        "  ((requiring-resolve 'hive-domain.glue.host/start) driver config))")))

(defn host-source
  "Generated forms for `manifest`, to follow its `driver` constructor. Two
   transitions that would share a function name are refused."
  [{:keys [transitions] :as manifest}]
  (check-names! manifest)
  (str/join "\n" (into [(skeleton manifest) constructor]
                       (map transition-function)
                       transitions)))

(defn source
  "Everything generated for the `reviewed` table of `spec`. The embedded table
   is the reviewed generator input, not a presented projection; its rows carry
   the derived failure routes, so a diff shows them."
  [spec reviewed]
  (binding [*print-length* nil *print-level* nil *print-meta* false
            *print-namespace-maps* false]
    (let [manifest (glue/manifest spec reviewed)
          table (glue/reviewed-table spec reviewed)]
      (str "\n(def manifest\n" (fs/indent-form (fs/pprint-str manifest)) ")\n"
           "\n(def ^:private glue-table\n" (fs/indent-form (fs/pprint-str table)) ")\n"
           "\n#?(:clj (defn preview []\n"
           "          ((requiring-resolve 'hive-domain.glue/preview) spec glue-table manifest)))\n"
           "\n#?(:clj (defn driver [runtime]\n"
           "          ((requiring-resolve 'hive-domain.glue.driver/driver) spec glue-table manifest runtime)))\n"
           "\n" (host-source manifest)))))
