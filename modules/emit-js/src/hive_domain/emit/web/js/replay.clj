(ns hive-domain.emit.web.js.replay
  "What a generated JavaScript core has to answer, as rows of JavaScript text,
   from the plan it was written from and the cases
   `hive-domain.case-export/export-cases` answers. The resource
   hive_domain/emit/web/js/replay.mjs states what a row means and runs it.

   The rows are the exported names, what is frozen, every exported case, steps
   from outside the check scope, steps with -0 for 0, each invariant on its own,
   steps out of the state type, the limits of every field, for every record each
   kind of value outside its type, and every record of a case to and from the
   names of the server's JSON."
  (:require [clojure.string :as str]
            [hive-domain.emit.web.js.source :as source]
            [hive-domain.emit.web.names :as names]
            [hive-domain.emit.web.plan :as plan]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- number-text [x]
  (cond
    (not (double? x)) (str x)
    (Double/isNaN x) "NaN"
    (Double/isInfinite x) (if (pos? x) "Infinity" "-Infinity")
    :else (str x)))

(def ^:private host-values
  "The values no EDN value stands for, by the keyword a row names them with."
  {::undefined "undefined" ::date "new Date(0)" ::js-map "new Map()"})

(declare value-text)

(defn- map-text [x]
  (if (contains? x ::inherits)
    (str "Object.create(" (value-text (::inherits x)) ")")
    (str "{" (str/join "," (map (fn [[k v]] (str "[" (names/string-literal k) "]:" (value-text v))) x)) "}")))

(defn value-text
  "The JavaScript text of `x`: a keyword of `host-values` is that value, any other
   is its name as JSON carries it, the key of a map is a string, and `{::inherits
   x}` is an object with nothing of its own whose prototype is x."
  [x]
  (cond
    (nil? x) "null"
    (keyword? x) (get host-values x (source/id-text x))
    (string? x) (names/string-literal x)
    (number? x) (number-text x)
    (map? x) (map-text x)
    (sequential? x) (str "[" (str/join "," (map value-text x)) "]")
    :else (str x)))

(defn- row [target args expected]
  (value-text [target args expected]))

(defn object
  "The model value `value` of `record` as an object with string keys, a field
   named by `key-of`: `:name` in the module, `source/wire-name` in JSON."
  [key-of {:keys [fields]} value]
  (into (array-map) (map (fn [{:keys [key] :as field}] [(key-of field) (get value key)])) fields))

;; --- cases -------------------------------------------------------------------

(defn- expected-answer
  "The step answer a case states. A case refused with no name is a guard with no
   refusal table."
  [state-record {:keys [outcome next refusal]}]
  (if (= :ok outcome)
    {"outcome" "ok" "next" (object :name state-record next)}
    {"outcome" "refused" "refusal" (or refusal plan/unnamed-refusal)}))

(defn- case-rows [state-record t {:keys [transition state input] :as exported}]
  (let [answer (expected-answer state-record exported)
        args [(object :name state-record state) (object :name (:input-record t) input)]]
    [(row "step" (into [transition] args) answer)
     (row (:name t) args answer)
     (row (:refusal-name t) args (get answer "refusal"))
     (row (:enabled-name t) args (= "ok" (get answer "outcome")))]))

(defn- negative-zeros [value]
  (update-vals value #(if (= 0 %) -0.0 %)))

(defn- negative-zero-rows
  "The double -0 is taken for 0, and no next state holds it: some steps of
   `cases`, those of the transition `t`, asked with -0 for every 0."
  [state-record t cases]
  (->> cases
       (filter #(and (= :ok (:outcome %)) (some #{0} (mapcat vals [(:state %) (:input %)]))))
       (take 20)
       (mapcat #(case-rows state-record t (-> % (update :state negative-zeros)
                                              (update :input negative-zeros))))))

(defn- invariants-row
  "Each invariant answers for itself what the model answers for it."
  [{:keys [state-record invariants]} {:keys [state holds]}]
  (row (mapv :name invariants) [(object :name state-record state)] holds))

(defn- exit-rows
  "The step out of the state type is answered as an invalid next state, by the
   transition and by `step`."
  [state-record {:keys [id name input-record]} {:keys [state input field]}]
  (let [args [(object :name state-record state) (object :name input-record input)]]
    (for [[target all-args] [[name args] ["step" (into [id] args)]]]
      (row target all-args {"outcome" "invalid" "part" "next"
                            "problem" {"problem" "out-of-type" "field" (:name field)}}))))

(defn- case-values
  "`[record value]` of every state and input of `cases`, each once."
  [state-record by-id cases]
  (distinct (mapcat (fn [{:keys [transition state input next]}]
                      (cond-> [[state-record state]
                               [(:input-record (by-id transition)) input]]
                        next (conj [state-record next])))
                    cases)))

(defn- value-rows
  "A value of `record` is accepted, and crosses to JSON and back unchanged."
  [[record value]]
  (let [here (object :name record value)
        wire (object source/wire-name record value)
        json (str "json." (source/json-key record))]
    [(row (:validate-name record) [here] nil)
     (row (str json ".to") [here] wire)
     (row (str json ".from") [wire] {"outcome" "ok" "value" here})]))

;; --- values of a type and outside it -----------------------------------------

(defn- limits
  "The values of `field` at its limits: both bounds, or every member."
  [{:keys [kind min max members]}]
  (case kind :int [min max] :bool [false true] :enum members))

(defn- fraction
  "A number between two integers, near the value of `min` to `max` closest to 0:
   past 2^52 a double holds no fraction."
  [min max]
  (+ 0.5 (clojure.core/max min (clojure.core/min 0 max))))

(defn- outside
  "Values outside the type of `field`, of each kind."
  [{:keys [kind min max members]}]
  (case kind
    :int (into [(dec' min) (inc' max) 9007199254740992 -9007199254740992 1.0E300
                ##NaN ##Inf ##-Inf (str min) true nil ::undefined [min]]
               (remove #(== % (Math/rint %)))
               [(fraction min max)])
    :bool [nil ::undefined 0 1 "true" "false"]
    :enum [(str/join "-" (cons "not" (map name members))) "" nil ::undefined 0
           [(first members)] (str (first members))]))

(defn base-value
  "A value of `record`: every field at its first limit."
  [{:keys [fields]}]
  (into {} (map (juxt :key (comp first limits))) fields))

(defn- unknown-name [key-of fields]
  (first (remove (set (map key-of fields)) (map #(str "unknown" %) (range)))))

(defn violations
  "Every kind of value outside the type of `record`, as `[value problem]`: not
   an object, each field missing, every field inherited, one field more, each
   field outside its type."
  [key-of {:keys [fields] :as record}]
  (let [base (object key-of record (base-value record))
        extras [{(unknown-name key-of fields) 0} {"__proto__" 0}]]
    (concat
     (map #(vector % {"problem" "not-a-map"})
          [nil ::undefined [] "state" 0 true ##NaN ::date ::js-map])
     (for [field fields]
       [(dissoc base (key-of field)) {"problem" "missing-field" "field" (key-of field)}])
     (for [field (take 1 fields)]
       [{::inherits base} {"problem" "missing-field" "field" (key-of field)}])
     (for [extra extras :when (not-any? (set (map key-of fields)) (keys extra))]
       [(merge base extra) {"problem" "unknown-fields" "extra" extra}])
     (for [field fields
           value (outside field)]
       [(assoc base (key-of field) value) {"problem" "out-of-type" "field" (key-of field)}]))))

(defn- record-rows [{:keys [fields validate-name] :as record}]
  (let [base (base-value record)
        from (str "json." (source/json-key record) ".from")]
    (concat
     (value-rows [record base])
     (mapcat value-rows (for [{:keys [key] :as field} fields
                              value (limits field)]
                          [record (assoc base key value)]))
     (for [[value problem] (violations :name record)]
       (row validate-name [value] problem))
     (for [[value problem] (violations source/wire-name record)]
       (row from [value] {"outcome" "invalid" "problem" problem})))))

(defn- invalid-rows
  "The transition and `step` answer the problem of a state or an input outside
   its type, the state first, and the guard does not hold there, not even beside
   a good one."
  [state-record {:keys [id name enabled-name input-record]}]
  (let [state (object :name state-record (base-value state-record))
        input (object :name input-record (base-value input-record))
        states (violations :name state-record)
        inputs (violations :name input-record)]
    (concat
     (for [[part args problem]
           (concat (for [[value problem] states]
                     ["state" [value nil] problem])
                   (for [[value problem] inputs]
                     ["input" [state value] problem])
                   [["state" [nil input] {"problem" "not-a-map"}]])
           [target all-args] [[name args] ["step" (into [id] args)]]]
       (row target all-args {"outcome" "invalid" "part" part "problem" problem}))
     (for [args (concat (map (fn [[value]] [value input]) states)
                        (map (fn [[value]] [state value]) inputs))]
       (row enabled-name args false)))))

(defn- machine-rows [{:keys [initial state-record] :as plan}]
  (let [state (object :name state-record initial)]
    (concat
     [(row nil nil (source/exported-names plan))
      (row "initial" nil state)
      (row "initial" "frozen" true)
      (row "json" "frozen" true)]
     (for [id ["no-such/transition" "" "toString" nil ::undefined 0]]
       (row "step" [id state {}]
            {"outcome" "invalid" "part" "transition"
             "problem" {"problem" "unknown-transition"}})))))

(defn rows
  "Every row the module of `plan` has to answer for the cases of `export` and for
   `evidence`, what `hive-domain.emit.web.evidence/evidence` answers, as text."
  [{:keys [state-record records transitions] :as plan} export {:keys [invariants exits] :as evidence}]
  (let [by-id (into {} (map (juxt :id identity)) transitions)
        cases (concat (:cases export) (:cases evidence))]
    (concat (machine-rows plan)
            (mapcat #(case-rows state-record (by-id (:transition %)) %) cases)
            (mapcat (fn [[id cases]] (negative-zero-rows state-record (by-id id) cases))
                    (group-by :transition cases))
            (mapcat value-rows (case-values state-record by-id cases))
            (map #(invariants-row plan %) invariants)
            (mapcat #(exit-rows state-record (by-id (:transition %)) %) exits)
            (mapcat record-rows records)
            (mapcat #(invalid-rows state-record %) transitions))))

(defn rows-module
  "The module that exports `row-texts`."
  [row-texts]
  (str "export default [\n" (str/join ",\n" row-texts) "\n];\n"))
