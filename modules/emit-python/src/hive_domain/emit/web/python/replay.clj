(ns hive-domain.emit.web.python.replay
  "What a generated Python core has to answer, as rows of JSON data, from the
   plan it was written from, the cases `hive-domain.case-export/export-cases`
   answers and what `hive-domain.emit.web.evidence` adds. The resource
   hive_domain/emit/web/python/replay.py states what a row and a value mean, and
   runs them.

   The rows are `__all__`, the members of every enum, that no record can be
   written to and that equal ones are one key of a dict, every exported case, steps
   from outside the check scope, each invariant on its own, steps out of the state
   type, the limits of every field, for every record each kind of value outside
   its type, which of two problems is answered, and every record of a case to and
   from its wire dict."
  (:require [clojure.string :as str]
            [hive-domain.emit.web.python.form :as form]
            [hive-domain.emit.web.python.source :as source]
            [hive-domain.emit.web.python.spelling :as spelling]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- ask [question] {"ask" question})

;; --- cases -------------------------------------------------------------------

(defn- case-rows [state-record t {:keys [transition state input outcome] :as exported}]
  (let [answer (form/answer state-record exported)
        args [(form/record state-record state) (form/record (:input-record t) input)]]
    [["step" (into [(form/wire-text transition)] args) answer]
     [(:name t) args answer]
     [(:refusal-name t) args (form/refusal exported)]
     [(:enabled-name t) args (= :ok outcome)]]))

(defn- invariants-row
  "Each invariant answers for itself what the model answers for it."
  [{:keys [state-record invariants]} {:keys [state holds]}]
  [(mapv :name invariants) [(form/record state-record state)] holds])

(defn- exit-rows
  "The step out of the state type is answered as an invalid next state, by the
   transition and by `step`."
  [state-record {:keys [id name input-record]} {:keys [state input field]}]
  (let [args [(form/record state-record state) (form/record input-record input)]
        answer (form/invalid "next" (form/of-field "out-of-type" (:key field)))]
    [[name args answer]
     ["step" (into [(form/wire-text id)] args) answer]]))

(defn- case-values
  "`[record value]` of every state and input of `cases`, each once."
  [state-record by-id cases]
  (distinct (mapcat (fn [{:keys [transition state input next]}]
                      (cond-> [[state-record state]
                               [(:input-record (by-id transition)) input]]
                        next (conj [state-record next])))
                    cases)))

(defn- value-rows
  "A value of `record` is accepted, and crosses the wire and back unchanged."
  [[{:keys [type-name validate-name] :as record} value]]
  (let [here (form/record record value)
        wire (form/wire record value)]
    [[validate-name [here] nil]
     [(str type-name ".to_wire") [here] wire]
     [(str type-name ".from_wire") [wire] here]]))

;; --- values of a type and outside it -----------------------------------------

(defn- limits
  "The values of `field` at its limits: both bounds, or every member."
  [{:keys [kind min max members]}]
  (case kind :int [min max] :bool [false true] :enum members))

(defn- base-value
  "A value of `record`: every field at its first limit."
  [{:keys [fields]}]
  (into {} (map (juxt :key (comp first limits))) fields))

(defn- outside
  "Values outside the type of `field` on a record and on the wire, of each kind.
   Python holds True == 1 == 1.0, so the limits of an int are tried as a float
   and as a bool, and those of a bool as an int."
  [{:keys [kind min max]}]
  (case kind
    :int [(dec' min) (inc' max) 9007199254740992 -9007199254740992
          (form/float-text (str min)) (form/float-text (str max))
          (form/float-text "0.5") (form/float-text "nan")
          (form/float-text "inf") (form/float-text "-inf")
          (str min) true false nil [min] (form/derived min)]
    :bool [nil 0 1 (form/float-text "1") "true" "True" []]
    :enum [nil 0 "" [] {"$dict" []}]))

(defn- outside-attribute
  "Beside `outside`, the text of a member is no member."
  [{:keys [kind members] :as field}]
  (cond-> (outside field)
    (= :enum kind) (conj (form/wire-text (first members)))))

(defn- outside-entry
  "Beside `outside`, a member itself is no text, and the text has one spelling."
  [{:keys [kind enum-id members] :as field}]
  (cond-> (outside field)
    (= :enum kind) (conj (form/named (source/member-path enum-id (first members)))
                         (str (first members))
                         (str/join "-" (cons "not" (map form/wire-text members))))))

(defn- tails
  "`fields` without its first none, one, two .. fields."
  [fields]
  (take-while seq (iterate rest fields)))

(defn- record-violations
  "Every kind of value `validate` refuses for `record`, as `[value problem]`. Of
   several fields outside their types the first is answered."
  [{:keys [fields] :as record}]
  (let [base (base-value record)]
    (concat
     (map #(vector % (form/problem "not-a-record"))
          [nil [] "state" 0 (form/wire record base) (form/problem "not-a-map")
           (form/derived (form/record record base))])
     (for [{:keys [key] :as field} fields
           value (outside-attribute field)]
       [(form/record record (assoc base key value)) (form/of-field "out-of-type" key)])
     (for [[{:keys [key]} :as tail] (tails fields)]
       [(form/record record (into base (map #(vector (:key %) nil)) tail))
        (form/of-field "out-of-type" key)]))))

(defn- unknown-name [fields]
  (first (remove (set (map (comp form/wire-text :key) fields)) (map #(str "unknown-" %) (range)))))

(defn- order-violations
  "Wire dicts with several problems: a missing field, the first one, is answered
   before an unknown one, and that before a value outside its type."
  [{:keys [fields] :as record}]
  (let [entries (get (form/wire record (base-value record)) "$dict")
        extra [(unknown-name fields) 0]]
    (concat
     (for [[{:keys [key]} :as tail] (tails fields)]
       [(form/dict (conj (vec (take (- (count fields) (count tail)) entries)) extra))
        (form/of-field "missing-field" key)])
     (for [[{:keys [key]} :as tail] (tails fields)
           :let [missing (set (map (comp form/wire-text :key) tail))]]
       [(form/dict (map (fn [[k v]] [k (when-not (missing k) v)]) entries))
        (form/of-field "out-of-type" key)])
     [[(form/dict (conj (mapv (fn [[k _]] [k nil]) entries) extra))
       (form/problem "unknown-fields" "extra" {"$tuple" [(first extra)]})]])))

(defn- wire-violations
  "Every kind of value `from_wire` refuses for `record`, as `[value problem]`."
  [{:keys [fields] :as record}]
  (let [base (base-value record)
        entries (get (form/wire record base) "$dict")]
    (concat
     (map #(vector % (form/problem "not-a-map"))
          [nil [] "state" 0 true (form/record record base)])
     (for [{:keys [key]} fields]
       [(form/dict (remove (comp #{(form/wire-text key)} first) entries))
        (form/of-field "missing-field" key)])
     (for [extra [[(unknown-name fields)] [0 nil]]]
       [(form/dict (concat entries (map #(vector % 0) extra)))
        (form/problem "unknown-fields" "extra" {"$tuple" extra})])
     (for [{:keys [key] :as field} fields
           value (outside-entry field)]
       [(form/dict (map (fn [[k v]] [k (if (= k (form/wire-text key)) value v)]) entries))
        (form/of-field "out-of-type" key)])
     (order-violations record))))

(defn- record-rows [{:keys [type-name validate-name fields] :as record}]
  (let [base (base-value record)]
    (concat
     (mapcat value-rows
             (cons [record base]
                   (for [{:keys [key] :as field} fields
                         value (limits field)]
                     [record (assoc base key value)])))
     (for [[value problem] (record-violations record)]
       [validate-name [value] problem])
     (for [[value problem] (wire-violations record)]
       [(str type-name ".from_wire") [value] problem]))))

(defn- invalid-rows
  "The transition and `step` answer the problem of a state or an input outside
   its type, the state first, and the guard does not hold there, not even beside
   a good one."
  [state-record {:keys [id name enabled-name input-record]}]
  (let [state (form/record state-record (base-value state-record))
        input (form/record input-record (base-value input-record))
        states (record-violations state-record)
        inputs (record-violations input-record)]
    (concat
     (for [[part args problem]
           (concat (for [[value problem] states]
                     ["state" [value nil] problem])
                   (for [[value problem] inputs]
                     ["input" [state value] problem]))
           [target all-args] [[name args] ["step" (into [(form/wire-text id)] args)]]]
       [target all-args (form/invalid part problem)])
     (for [args (concat (map (fn [[value]] [value input]) states)
                        (map (fn [[value]] [state value]) inputs))]
       [enabled-name args false]))))

;; --- the classes -------------------------------------------------------------

(defn- object-rows
  "An object no name writes to, equal to its like alone and one key with it."
  [object]
  [[(ask "writable") [object] []]
   [(ask "distinct") [object object] 1]
   [(ask "equal") [object object] true]
   [(ask "equal") [object 0] false]])

(defn- enum-row [enum-name members]
  [(ask "members") [(form/named enum-name)]
   (mapv (juxt spelling/constant form/wire-text) members)])

(defn- class-rows [{:keys [records enums refusals state-record initial]}]
  (let [problem (form/problem "not-a-map")
        refusal (:refusal (first refusals))]
    (concat
     [(enum-row "Refusal" (map :refusal refusals))]
     (for [{:keys [enum-name members]} enums]
       (enum-row enum-name (map :member members)))
     (mapcat object-rows
             (concat (map #(form/record % (base-value %)) records)
                     [problem
                      (form/invalid "state" problem)
                      (form/call "Ok" {"next" (form/record state-record initial)})]
                     (when refusal
                       [(form/call "Refused"
                                   {"refusal" (form/named (source/refusal-path refusal))})]))))))

(defn- machine-rows [{:keys [initial state-record] :as plan}]
  (let [state (form/record state-record initial)]
    (concat
     [["__all__" nil (vec (source/exported-names plan))]
      ["INITIAL" nil state]]
     (for [id ["no-such/transition" "" nil 0 []]]
       ["step" [id state nil]
        (form/invalid "transition" (form/problem "unknown-transition"))]))))

(defn rows
  "Every row the module of `plan` has to answer for the cases of `export` and for
   `evidence`, what `hive-domain.emit.web.evidence/evidence` answers."
  [{:keys [state-record records transitions] :as plan} export {:keys [invariants exits] :as evidence}]
  (let [by-id (into {} (map (juxt :id identity)) transitions)
        cases (concat (:cases export) (:cases evidence))]
    (concat (machine-rows plan)
            (class-rows plan)
            (mapcat #(case-rows state-record (by-id (:transition %)) %) cases)
            (mapcat value-rows (case-values state-record by-id cases))
            (map #(invariants-row plan %) invariants)
            (mapcat #(exit-rows state-record (by-id (:transition %)) %) exits)
            (mapcat record-rows records)
            (mapcat #(invalid-rows state-record %) transitions))))
