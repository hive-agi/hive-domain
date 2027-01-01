(ns hive-domain.proto-behaviour-fixtures
  "Author the behaviour fixtures: render one DomainSpec machine as a Proto file
   carrying hive-domain behaviour options. Test support only; the fixtures it
   wrote are committed under test/fixtures/proto/behaviour, and
   `proto-behaviour-test` checks they still render identically."
  (:require [clojure.string :as str]
            [hive-domain.state-domain :as state-domain]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- pascal [k]
  (apply str (map str/capitalize (str/split (name k) #"-"))))

(defn- snake [k]
  (str/replace (name k) "-" "_"))

(defn- screaming [k]
  (str/upper-case (snake k)))

(defn- quoted
  "A Proto string literal of `text`."
  [text]
  (str "\"" (-> text (str/replace "\\" "\\\\") (str/replace "\"" "\\\"")) "\""))

(defn- edn-literal [value]
  (quoted (binding [*print-namespace-maps* false] (pr-str value))))

(defn- schema-of [spec type-id]
  (get-in spec [:types type-id :schema]))

(defn- enum-type? [spec type-id]
  (let [schema (schema-of spec type-id)]
    (and (vector? schema) (= :enum (first schema)) (every? keyword? (rest schema)))))

(defn- map-type? [spec type-id]
  (let [schema (schema-of spec type-id)]
    (and (vector? schema) (= :map (first schema)))))

(defn- enum-block [spec type-id]
  (let [prefix (screaming type-id)]
    (str "enum " (pascal type-id) " {\n"
         (apply str (map-indexed (fn [i value]
                                   (str "  " prefix "_" (screaming value) " = " i ";\n"))
                                 (rest (schema-of spec type-id))))
         "}\n")))

(defn- int-range
  "`[min max]` of an integer schema with exactly those two bounds, else nil."
  [schema]
  (when (and (vector? schema) (= :int (first schema)) (= 2 (count schema))
             (= #{:min :max} (set (keys (second schema)))))
    ((juxt :min :max) (second schema))))

(defn- field-line
  "An integer range is a buf.validate rule. What no rule says, a named type or
   an enum of integers, stays a `domain_schema`: those lines are the fixtures of
   that deprecated option."
  [spec number [field schema]]
  (if (and (keyword? schema) (enum-type? spec schema))
    (str "  " (pascal schema) " " (snake field) " = " number ";\n")
    (str "  int64 " (snake field) " = " number
         (if-let [[lo hi] (int-range schema)]
           (str " [(buf.validate.field).int64 = {gte: " lo ", lte: " hi "}]")
           (when-not (= :int schema)
             (str " [(hive.domain.v1.domain_schema) = " (edn-literal schema) "]")))
         ";\n")))

(defn- message-block [spec type-id]
  (let [entries (drop 2 (schema-of spec type-id))]
    (str "message " (pascal type-id) " {\n"
         (apply str (map-indexed #(field-line spec (inc %1) %2) entries))
         "}\n")))

(defn- option-line [indent option value-text]
  (str indent "option (hive.domain.v1." option ") = " value-text ";\n"))

(defn- derived-input-domain [spec input]
  (:values (state-domain/finite-domain spec input)))

(defn- rpc-block [spec state {:keys [id input guard updates input-domain fairness]}]
  (str "  rpc " (pascal id) "(" (pascal input) ") returns (" (pascal state) ") {\n"
       (option-line "    " "guard" (edn-literal guard))
       (option-line "    " "updates" (edn-literal updates))
       (when-not (= input-domain (derived-input-domain spec input))
         (option-line "    " "input_domain" (edn-literal input-domain)))
       (when fairness (option-line "    " "fairness" (quoted (name fairness))))
       "  }\n"))

(defn- state-domain-text
  "The state domain option: :invariant-states when it names exactly those
   states, else the literal vector, one state per line."
  [machine invariant-states]
  (if (= (:state-domain machine) invariant-states)
    (edn-literal :invariant-states)
    ;; Adjacent Proto string literals concatenate: one state per line.
    (str "\n" (str/join "\n" (map #(str "      " (quoted %))
                                  (concat ["["]
                                          (map #(str (pr-str %) " ") (:state-domain machine))
                                          ["]"]))))))

(defn- other-types [spec]
  (remove #(or (enum-type? spec %) (map-type? spec %)) (sort (keys (:types spec)))))

(defn- service-block [spec machine-id invariant-states]
  (let [{:keys [state initial invariants liveness transitions] :as machine}
        (get-in spec [:machines machine-id])
        package (namespace machine-id)]
    (str "service " (pascal machine-id) " {\n"
         (option-line "  " "machine_state" (quoted (str package "." (pascal state))))
         (option-line "  " "machine_initial" (edn-literal initial))
         (apply str (map #(option-line "  " "machine_invariants" (edn-literal %)) invariants))
         (apply str (map #(option-line "  " "machine_liveness" (edn-literal %)) liveness))
         (when (contains? machine :state-domain)
           (option-line "  " "machine_state_domain" (state-domain-text machine invariant-states)))
         (when (contains? machine :terminal)
           (option-line "  " "machine_terminal" (edn-literal (:terminal machine))))
         (apply str (map #(option-line "  " "domain_type"
                                       (edn-literal {:id % :schema (schema-of spec %)}))
                         (other-types spec)))
         (apply str (map (fn [[law-id law]]
                           (option-line "  " "law" (edn-literal (assoc law :id law-id))))
                         (sort-by key (:laws spec))))
         (apply str (map #(rpc-block spec state (val %)) (sort-by key transitions)))
         "}\n")))

(defn render
  "Proto source declaring `spec` (normalized, one machine `machine-id`).
   `invariant-states` is what :invariant-states would enumerate."
  [spec machine-id invariant-states]
  (let [type-ids (sort (keys (:types spec)))
        blocks (str/join "\n" (concat (map #(enum-block spec %) (filter #(enum-type? spec %) type-ids))
                                      (map #(message-block spec %) (filter #(map-type? spec %) type-ids))
                                      [(service-block spec machine-id invariant-states)]))]
    (str "// Generated from the hive-domain example by\n"
         "// hive-domain.proto-behaviour-fixtures/render. Edit the example, not this.\n"
         "syntax = \"proto3\";\n\n"
         "package " (namespace machine-id) ";\n\n"
         (when (str/includes? blocks "(buf.validate.field)")
           "import \"buf/validate/validate.proto\";\n")
         "import \"hive/domain/v1/options.proto\";\n\n"
         blocks)))
