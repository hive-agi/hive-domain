(ns hive-domain.emit.web.python-gate-test
  "Wrong Python cores that keep every exported case: the gate has to ask each
   invariant on its own, a step out of the state type, what is frozen, and what
   the classes hold.

   A test that runs the text is skipped, with one `SKIP:` line, when there is no
   python3 on PATH."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.case-export :as case-export]
            [hive-domain.emit.web.fixtures :as fixtures]
            [hive-domain.emit.web.plan :as plan]
            [hive-domain.emit.web.python :as python]
            [hive-domain.emit.web.python.gate :as gate]
            [hive-domain.emit.web.python.source :as source]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private machines
  {:publish [#(fixtures/lowered (fixtures/publish-spec)) :site/publication
             {:refusals fixtures/publish-refusals}]
   :leap [#(fixtures/lowered (fixtures/leap-spec)) :leap/m {}]
   :walk [#(fixtures/lowered (fixtures/walk-spec)) :walk/m {:refusals fixtures/walk-refusals}]})

(defn- built
  "What the gate is given for the machine `machine-id` of `compiled`."
  [compiled machine-id {:keys [refusals] :as opts}]
  (let [options (assoc opts :module 'demo.core)]
    {:compiled compiled
     :plan (plan/machine-plan compiled machine-id source/target refusals)
     :texts {:python (first (vals (:files (python/render compiled machine-id options))))}
     :options options
     :export (case-export/export-cases compiled machine-id opts)}))

(def ^:private python?
  (delay (try (some? (gate/python!)) (catch clojure.lang.ExceptionInfo _ false))))

(defmacro ^:private with-python [& body]
  `(if @python?
     (do ~@body)
     (println "SKIP: no python3 on PATH, a live Python gate test did not run")))

(defn- verdict
  "The gate's answer for `core`, what `built` answers, with its text put through
   `edit`."
  [core edit]
  (try (gate/check! (update-in core [:texts :python] edit))
       (catch clojure.lang.ExceptionInfo e (ex-data e))))

(defn- machine [machine-name]
  (let [[compile machine-id opts] (machines machine-name)]
    (built (compile) machine-id opts)))

(defn- replacing [right wrong]
  (fn [text]
    (assert (str/includes? text right) (str "the text lacks " right))
    (str/replace-first text right wrong)))

(def ^:private live-is-valid
  "(state.live_is == Verdict.NONE) or (state.live_is == Verdict.VALID)")

(def ^:private nothing-live
  "(not (state.live == 0)) or (state.live_is == Verdict.NONE)")

(defn- swapped [text]
  (-> text
      ((replacing live-is-valid "SWAP_"))
      ((replacing nothing-live live-is-valid))
      ((replacing "SWAP_" nothing-live))))

(defn- one-holds-both [text]
  (-> text
      ((replacing live-is-valid (str "((" live-is-valid ") and (" nothing-live "))")))
      ((replacing (str "return " nothing-live) "return True"))))

(def ^:private evidence-texts
  "`[what machine edit]`, each refused by the evidence beside the exported cases
   alone."
  [["the invariants swapped" :publish swapped]
   ["one invariant holds the rules of both" :publish one-holds-both]
   ["the next state is not checked" :leap
    (replacing "problem = validate_state(after)" "problem = None")]
   ["an invalid next state is called the state" :leap
    (replacing "Invalid(\"next\", problem)" "Invalid(\"state\", problem)")]
   ["a wider slack in the guard" :walk
    (replacing "input.at <= (state.last + 2000)" "input.at <= (state.last + 3999)")]
   ["a wider slack in the invariant" :walk
    (replacing "state.farthest <= (state.last + 2000)" "state.farthest <= (state.last + 3999)")]
   ["places compared by the thousand" :walk
    (replacing "state.last <= input.at" "state.last // 1000 <= input.at // 1000")]
   ["an update capped past the check scope" :walk
    (replacing "last=input.at" "last=min(6000, input.at)")]
   ["an invariant false past the check scope" :walk
    (replacing "state.farthest <= (state.last + 2000)"
               "(state.farthest <= (state.last + 2000) and state.last < 6000)")]])

(def ^:private class-texts
  "`[what machine edit]`, each refused by what the gate asks of the classes."
  [["a record is not frozen" :leap
    (replacing "@dataclass(frozen=True, slots=True, kw_only=True)\nclass State"
               "@dataclass(unsafe_hash=True, slots=True, kw_only=True)\nclass State")]
   ["an answer is not frozen" :leap
    (replacing "@dataclass(frozen=True, slots=True)\nclass Ok"
               "@dataclass(unsafe_hash=True, slots=True)\nclass Ok")]
   ["a record has no hash" :leap
    #(str % "\n\ndef hash(record):\n    raise TypeError(record)\n")]
   ["a record equals what is no record" :leap
    #(str % "\n\nclass NotImplemented:\n    pass\n")]
   ["a record of a derived class is taken for one" :leap
    (replacing "type(value) is not State" "not isinstance(value, State)")]
   ["a value of a class derived from int is taken for an int" :leap
    (replacing "type(value.n) is not int"
               "not isinstance(value.n, int) or isinstance(value.n, bool)")]
   ["an enum has a member more" :publish
    (replacing "    VALID = \"valid\"" "    VALID = \"valid\"\n    STALE = \"stale\"")]
   ["an unknown field is looked for before a missing one" :publish
    (replacing "    for name in names:\n"
               (str "    if any(key not in names for key in data):\n"
                    "        return Problem(\"unknown-fields\", None,"
                    " tuple(key for key in data if key not in names))\n"
                    "    for name in names:\n"))]
   ["the last field is looked at first" :publish
    (fn [text]
      (let [[draft live-is] (map #(str "    if type(value." % ") is not Verdict:\n"
                                       "        return Problem(\"out-of-type\", \"" %2 "\")\n")
                                 ["draft_is" "live_is"] ["draft-is" "live-is"])]
        (-> text
            ((replacing live-is ""))
            ((replacing draft (str live-is draft))))))]])

(deftest a-wrong-text-that-keeps-the-cases-is-refused
  (with-python
    (doseq [[what machine-name edit] (concat evidence-texts class-texts)]
      (testing what
        (is (= [:python/gate-refused :replay]
               ((juxt :reason :step) (verdict (machine machine-name) edit))))))))

(deftest the-gate-says-how-many-steps-out-of-the-type-it-asked
  (with-python
    ;; from 3 by 3, from 4 by 2 and by 3
    (is (= 3 (:exits (verdict (machine :leap) identity))))
    ;; the guards of the publication keep every step inside the type
    (is (= 0 (:exits (verdict (machine :publish) identity))))))

(deftest the-gate-answer-says-when-the-near-cases-reached-the-cap
  (with-python
    (is (false? (:capped? (verdict (machine :leap) identity))))
    (is (true? (:capped? (verdict (machine :walk) identity))))))

(def ^:private safe-max 9007199254740991)

(def ^:private large [:get [:var :state] :n])

(defn- large-spec
  "One step over a field of every safe integer from zero, started at the last."
  [guard update]
  {:domain/id :large/v1
   :domain/version "0.1.0"
   :types {:large/nothing [:map {:closed true}]
           :large/state [:map {:closed true} [:n [:int {:min 0 :max safe-max}]]]}
   :laws {}
   :machines
   {:large/m
    {:state :large/state
     :state-domain [{:n safe-max} {:n (dec safe-max)} {:n 0}]
     :initial {:n safe-max}
     :transitions
     {:large/go {:id :large/go :state :large/state :input :large/nothing :input-domain [{}]
                 :guard guard :updates {:n update}}}}}})

(deftest the-last-safe-integer-is-answered-as-the-model-does
  (with-python
    (doseq [[what spec cases]
            [[:refused (large-spec [:< 0 large safe-max safe-max] 0) 1]
             [:taken (large-spec [:< (dec safe-max) large] [:- safe-max large]) 2]]]
      (testing what
        (is (= {:host :python :cases cases}
               (select-keys (verdict (built (fixtures/lowered spec) :large/m {}) identity)
                            [:host :cases])))))))
