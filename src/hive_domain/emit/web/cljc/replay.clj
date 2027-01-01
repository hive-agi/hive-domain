(ns hive-domain.emit.web.cljc.replay
  "What a loaded CLJC core has to answer, as rows `{:what text :expected value
   :actual thunk}`, from the plan it was written from and the cases
   `hive-domain.case-export/export-cases` answers.

   CORE is a function from the name of a generated value to that value. The rows
   are every exported case, steps from outside the check scope, each invariant on
   its own, steps out of the state type, the limits of every field, and for every
   record each kind of value outside its type."
  (:require [hive-domain.emit.web.plan :as plan]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- row [what expected actual]
  {:what what :expected expected :actual actual})

(defn- asked
  "The row that the core's `fn-name` answers `expected` for `args`."
  [core fn-name args expected]
  (row (pr-str (cons (symbol fn-name) args)) expected #(apply (core fn-name) args)))

;; --- cases -------------------------------------------------------------------

(defn- expected-answer
  "The step answer a case states. A case refused with no name is a guard with no
   refusal table."
  [{:keys [outcome next refusal]}]
  (if (= :ok outcome)
    {:outcome :ok :next next}
    {:outcome :refused :refusal (or refusal plan/unnamed-refusal)}))

(defn- case-rows [core state-record t {:keys [transition state input] :as exported}]
  (let [answer (expected-answer exported)
        args [state input]]
    [(asked core "step" [transition state input] answer)
     (asked core (:name t) args answer)
     (asked core (:refusal-name t) args (:refusal answer))
     (asked core (:enabled-name t) args (= :ok (:outcome answer)))
     (asked core (:validate-name state-record) [state] nil)
     (asked core (:validate-name (:input-record t)) [input] nil)]))

(defn- invariant-rows
  "Each invariant answers for itself what the model answers for it."
  [core invariants {:keys [state holds]}]
  (map #(asked core (:name %1) [state] %2) invariants holds))

(defn- exit-rows
  "The step out of the state type is answered as an invalid next state, by the
   transition and by `step`."
  [core {:keys [id name]} {:keys [state input field]}]
  (for [[fn-name args] [[name [state input]] ["step" [id state input]]]]
    (asked core fn-name args
           {:outcome :invalid :part :next
            :problem {:problem :out-of-type :field (:key field)}})))

;; --- values of a type and outside it -----------------------------------------

(defn- limits
  "The values of `field` at its limits: both bounds, or every member."
  [{:keys [kind min max members]}]
  (case kind :int [min max] :bool [false true] :enum members))

(defn- non-member [members]
  (first (remove (set members) (map #(keyword (str "not-a-member-" %)) (range)))))

(defn- outside
  "Values outside the type of `field`, one of each kind."
  [{:keys [kind min max members]}]
  (case kind
    :int [(dec' min) (inc' max) (+ min 0.5) ##NaN ##Inf (str min) nil]
    :bool [nil 0 "true" :true]
    :enum [(non-member members) (name (first members)) nil]))

(defn base-value
  "A value of `record`: every field at its first limit."
  [{:keys [fields]}]
  (into {} (map (juxt :key (comp first limits))) fields))

(defn- unknown-key [fields]
  (first (remove (set (map :key fields)) (map #(keyword (str "unknown-" %)) (range)))))

(defn violations
  "Every kind of value outside the type of `record`, as `[value problem]`: not a
   map, each field missing, one field more, each field outside its type."
  [{:keys [fields] :as record}]
  (let [base (base-value record)
        extra {(unknown-key fields) 0}]
    (concat
     (map #(vector % {:problem :not-a-map}) [nil [] "state" 0])
     (map (fn [{:keys [key]}] [(dissoc base key) {:problem :missing-field :field key}]) fields)
     [[(merge base extra) {:problem :unknown-fields :extra extra}]]
     (for [{:keys [key] :as field} fields
           value (outside field)]
       [(assoc base key value) {:problem :out-of-type :field key}]))))

(defn- record-rows [core {:keys [fields validate-name] :as record}]
  (let [base (base-value record)]
    (concat
     [(asked core validate-name [base] nil)]
     (for [{:keys [key] :as field} fields
           value (limits field)]
       (asked core validate-name [(assoc base key value)] nil))
     (for [[value problem] (violations record)]
       (asked core validate-name [value] problem)))))

(defn- invalid-rows
  "The transition `t` and `step` answer the problem of a state or an input
   outside its type, the state first, and the guard does not hold there."
  [core state-record {:keys [id name enabled-name input-record]}]
  (for [[part args problem]
        (concat (for [[state problem] (violations state-record)]
                  [:state [state (base-value input-record)] problem])
                (for [[input problem] (violations input-record)]
                  [:input [(base-value state-record) input] problem]))
        :let [invalid {:outcome :invalid :part part :problem problem}]
        [fn-name all-args answer] [[name args invalid]
                                   ["step" (cons id args) invalid]
                                   [enabled-name args false]]]
    (asked core fn-name all-args answer)))

(defn- machine-rows [core {:keys [initial state-record]}]
  [(row "initial" initial #(core "initial"))
   (asked core "step" [::unknown initial {}]
          {:outcome :invalid :part :transition :problem {:problem :unknown-transition}})
   (asked core (:validate-name state-record) [initial] nil)])

(defn rows
  "Every row `core` has to answer for `plan`, the cases of `export` and
   `evidence`, what `hive-domain.emit.web.evidence/evidence` answers."
  [core {:keys [state-record records transitions] :as plan} {:keys [cases]} evidence]
  (let [by-id (into {} (map (juxt :id identity)) transitions)]
    (concat (machine-rows core plan)
            (mapcat #(case-rows core state-record (by-id (:transition %)) %)
                    (concat cases (:cases evidence)))
            (mapcat #(invariant-rows core (:invariants plan) %) (:invariants evidence))
            (mapcat #(exit-rows core (by-id (:transition %)) %) (:exits evidence))
            (mapcat #(record-rows core %) records)
            (mapcat #(invalid-rows core state-record %) transitions))))

(defn failure
  "The line that says how the core missed `row`, or nil."
  [{:keys [what expected actual]}]
  (let [answer (try (actual) (catch Throwable e (str "threw " (class e) ": " (ex-message e))))]
    (when-not (= expected answer)
      (str what " answers " (pr-str answer) ", the model answers " (pr-str expected)))))
