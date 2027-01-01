(ns hive-domain.checker.tlc
  "The `:tlc` checker: today's recife model-checking path behind the port.

   `hive-domain.recife-port/check!` is called unchanged, against the artifact
   the request carries, and its ModelCheckResult is translated into a verdict.
   The path is the one `prove` takes: the machine is lowered to recife
   components, AOT-loaded from `class-dir`, and run under TLC by hive-recife.

   What the strength record says: a model check is bounded to the states it
   enumerated, it is the only checker here that answers LIVENESS, and its
   refutation carries a trace. It leaves no certificate, so a `:holds` is a
   statement about the enumeration and about nothing beyond it.

   A refused property is reported `:violated` and the properties the run did
   not reach are `:not-proven`, never `:holds`: TLC stops at the first
   violation. So is a requested id that is no invariant and no liveness law of
   the machine, such as a misspelt one or a step law: TLC is not given it. A run that gave no verdict is `:error`. A checker that cannot
   run at all — recife or hive-recife absent, or no classes directory — is
   `:unavailable`."
  (:require [clojure.java.io :as io]
            [hive-domain.checker :as checker]
            [hive-domain.emit.component-names :as names]
            [hive-domain.model :as model]
            [hive-domain.recife-port :as recife-port]
            [hive-domain.tools :as tools]
            [malli.core :as m]
            [hive-domain.lasso :as lasso])
  (:import [java.io File]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def strength
  "What a `:holds` from this checker means: every state one finite instance
   enumerates, liveness included, a trace on refusal, no certificate."
  {:bounded? true
   :liveness? true
   :trace? true
   :certificate? false
   :fragment (str "one finite instance, every state its declared domains enumerate;"
                  " no claim past that instance, and none of the integers a law quantifies over")})

(defmethod checker/strength :tlc
  [_checker]
  strength)

(defn- missing
  "Why the checker cannot run, or nil when it can."
  [{:keys [check run-model class-dir]}]
  (cond
    (or (nil? check) (nil? run-model))
    "recife and hive-recife are not on the classpath (alias :recife-test)"

    (not (.isDirectory ^File class-dir))
    (str "the classes directory " class-dir " does not exist;"
         " recife AOT-compiles the lowered namespace there")))

(defn- plan-properties
  "The law ids one machine plan lowers to, safety first. Read from the plan
   rather than from the machine: a compile with only the `:recife` facet keeps
   the laws there and drops the machine's `:invariants`/`:liveness` lists."
  [machine machine-id]
  (let [plan (model/plan (get-in machine [:machines machine-id]))]
    (concat (map :id (:invariants plan)) (map :id (:liveness plan)))))

(defn- properties
  "The property ids `request` asks for, else every law of the machine."
  [{:keys [machine machine-id properties]}]
  (or (seq properties) (plan-properties machine machine-id)))

(defn- violated-laws
  "The law ids the run's counterexample names, through the lowering's
   component table: the reported name is munged into a TLA+ identifier, so the
   table is keyed by identifier, as `hive-domain.prove/attribution` keys it. A
   name the table does not hold is not a law. TLC does not name the law an
   endless run refutes: those are the temporal laws that are false on it."
  [{:keys [machine machine-id]} result]
  (let [plan (model/plan (get-in machine [:machines machine-id]))
        table (into {}
                    (map (fn [[component law]] [(names/identifier component) law]))
                    (:component->law (names/table (names/plan-law-ids plan))))
        named (get-in result [:details :trace-info :violation :name])]
    (into (set (lasso/refuted-laws (:liveness plan) (get-in result [:details :counterexample])))
          (keep (fn [n] (when-let [law (get table (names/identifier (name n)))] law)))
          (when named [named]))))

(defn- detail
  [{:keys [details]}]
  (str "refuted"
       (when-let [kind (get-in details [:counterexample :violation-type])]
         (str " (" (name kind) ")"))
       (when-let [n (get-in details [:counterexample :length])]
         (str " after " n " state(s)"))))

(defn- rows
  "One result per requested property. `violated` are the laws the trace names:
   a run that refuted something answered nothing about the rest, also when what
   it refuted is no law (a deadlock). An id the plan does not lower is a law TLC
   was not given: no run says anything about it."
  [{:keys [machine machine-id] :as request} violated result]
  (let [refuted? (= :fail (:status result))
        refusal (when refuted? (detail result))
        given (set (plan-properties machine machine-id))]
    (mapv (fn [id]
            (cond
              (contains? violated id) (checker/result id :violated refusal)
              (not (contains? given id)) (checker/result id :not-proven
                                                         "no such law in the plan of the machine")
              refuted? (checker/result id :not-proven
                                       "not reached: TLC stops at the first violation")
              :else (checker/result id :holds)))
          (properties request))))

(defn- refuse
  "The verdict of a run whose ModelCheckResult gave no verdict."
  [result]
  (checker/failure :tlc strength :error
                   (str "no verdict: "
                        (name (or (get-in result [:details :reason]) :unknown)))))

(defn- resolved
  "`ports` with the two recife functions filled in when the request carries
   neither. Resolved at call time, so this namespace loads on any classpath."
  [ports]
  (let [found (delay (tools/resolve-ports {:check 'hive-recife.core/check!
                                           :run-model 'recife.core/run-model}))]
    {:check (or (:check ports) (:check @found))
     :run-model (or (:run-model ports) (:run-model @found))
     :class-dir (:class-dir ports)}))

(defmethod checker/check-machine-with :tlc
  [request]
  (let [{:keys [machine machine-id class-dir]} request]
    (cond
      (nil? machine-id)
      (checker/failure :tlc strength :error "a :tlc request names one :machine-id")

      (not (contains? (:machines machine) machine-id))
      (checker/failure :tlc strength :error (str "no machine " (pr-str machine-id)))

      (nil? (model/plan (get-in machine [:machines machine-id])))
      (checker/failure :tlc strength :error
                       (str "machine " (pr-str machine-id) " carries no recife plan;"
                            " compile with the :recife facet"))

      :else
      (let [ports (resolved (assoc (:ports request) :class-dir (io/file (or class-dir "classes"))))]
        (if-let [reason (missing ports)]
          (checker/unavailable :tlc strength reason)
          (let [result (recife-port/check! ports machine machine-id)]
            (case (:status result)
              :ok (checker/answer :tlc strength (rows request #{} result)
                                  (str (get-in result [:details :distinct-states])
                                       " distinct state(s) enumerated"))
              :fail (let [violated (violated-laws request result)]
                      (checker/answer :tlc strength (rows request violated result)
                                      (detail result)))
              (refuse result))))))))

(m/=> missing [:=> [:cat :map] [:maybe :string]])
(m/=> properties [:=> [:cat :map] [:sequential :keyword]])
(m/=> violated-laws [:=> [:cat :map :map] [:set :keyword]])
(m/=> rows [:=> [:cat :map [:set :keyword] [:maybe :map]] [:vector checker/Result]])
