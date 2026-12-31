(ns hive-domain.emit.web.js-gate-test
  "Wrong JavaScript cores that keep every exported case: the gate has to ask each
   invariant on its own, a step out of the state type, and what is frozen.

   A test that runs the text is skipped, with one `SKIP:` line, when node or deno
   is not on PATH."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.emit.web.fixtures :as fixtures]
            [hive-domain.emit.web.js :as js]
            [hive-domain.emit.web.js.gate :as gate]
            [hive-domain.case-export :as case-export]
            [hive-domain.emit.web.js.source :as source]
            [hive-domain.emit.web.plan :as plan]
            [hive-domain.emit.web.names :as names]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private machines
  {:publish [#(fixtures/lowered (fixtures/publish-spec)) :site/publication
             {:refusals fixtures/publish-refusals}]
   :leap [#(fixtures/lowered (fixtures/leap-spec)) :leap/m {}]
   :walk [#(fixtures/lowered (fixtures/walk-spec)) :walk/m {:refusals fixtures/walk-refusals}]})

(defn- built [machine]
  (let [[compile machine-id {:keys [refusals] :as opts}] (machines machine)
        compiled (compile)
        text-of #(first (vals (:files (js/render compiled machine-id
                                                 (assoc opts :module (name machine) :form %)))))]
    {:compiled compiled
     :plan (plan/machine-plan compiled machine-id source/target refusals)
     :texts {:js (text-of :js) :ts (text-of :ts)}
     :export (case-export/export-cases compiled machine-id opts)}))

(def ^:private hosts?
  (delay (try (some? (gate/hosts!)) (catch clojure.lang.ExceptionInfo _ false))))

(defmacro ^:private with-hosts [& body]
  `(if @hosts?
     (do ~@body)
     (println "SKIP: no node or no deno on PATH, a live JavaScript gate test did not run")))

(defn- verdict
  "The gate's answer for `machine` with its JavaScript text put through `edit`."
  [machine edit]
  (let [{:keys [compiled texts plan export]} (built machine)]
    (try (gate/check! (update texts :js edit) compiled plan export)
         (catch clojure.lang.ExceptionInfo e (ex-data e)))))

(defn- replacing [right wrong]
  (fn [text]
    (assert (str/includes? text right) (str "the text lacks " right))
    (str/replace-first text right wrong)))

(def ^:private live-is-valid
  "(eq_(state_.liveIs, \"none\") || eq_(state_.liveIs, \"valid\"))")

(def ^:private nothing-live
  "(!eq_(state_.live, 0) || eq_(state_.liveIs, \"none\"))")

(defn- swapped [text]
  (-> text
      ((replacing live-is-valid "SWAP_"))
      ((replacing nothing-live live-is-valid))
      ((replacing "SWAP_" nothing-live))))

(defn- one-holds-both [text]
  (-> text
      ((replacing live-is-valid (str "(" live-is-valid " && " nothing-live ")")))
      ((replacing (str "return " nothing-live) "return true"))))

(def ^:private wrong-texts
  "`[what machine edit]`."
  [["the invariants swapped" :publish swapped]
   ["one invariant holds the rules of both" :publish one-holds-both]
   ["the next state is not checked" :leap (replacing "if (ofNext_ !== null)" "if (false)")]
   ["an invalid next state is called the state" :leap
    (replacing "part: \"next\", problem: ofNext_" "part: \"state\", problem: ofNext_")]
   ["initial is not frozen" :leap (replacing "initial = Object.freeze(" "initial = (")]
   ["json is not frozen" :leap (replacing "json = Object.freeze(" "json = (")]
   ["an inherited field is taken for a field" :leap
    #(str/replace % "Object.hasOwn(value_, " "Reflect.has(value_, ")]
   ["any object is taken for a map" :leap
    (replacing "Object.prototype.toString.call(value_) === \"[object Object]\""
               "typeof value_ === \"object\" && value_ !== null && !Array.isArray(value_)")]
   ["an unknown field is let through" :leap
    (replacing "if (unknown_ !== null) return unknown_;" "")]
   ["the last field of a type is not asked for" :walk
    (replacing "if (!Object.hasOwn(value_, \"farthest\"))" "if (false)")]
   ["a wider slack in the guard" :walk
    (replacing "input_.at <= (state_.last + 2000)" "input_.at <= (state_.last + 3999)")]
   ["a wider slack in the invariant" :walk
    (replacing "state_.farthest <= (state_.last + 2000)" "state_.farthest <= (state_.last + 3999)")]
   ["places compared by the thousand" :walk
    (replacing "state_.last <= input_.at"
               "Math.trunc(state_.last / 1000) <= Math.trunc(input_.at / 1000)")]
   ["an update capped past the check scope" :walk
    (replacing "last: input_.at + 0" "last: Math.min(6000, input_.at) + 0")]
   ["an invariant false past the check scope" :walk
    (replacing "(state_.farthest <=" "(state_.last < 6000 && state_.farthest <=")]
   ["a next state that keeps -0" :walk (replacing "last: input_.at + 0" "last: input_.at")]])

(deftest a-wrong-text-that-keeps-the-cases-is-refused
  (with-hosts
    (doseq [[what machine edit] wrong-texts]
      (testing what
        (is (= [:js/gate-refused :js :replay]
               ((juxt :reason :form :step) (verdict machine edit))))))))

(deftest the-gate-says-how-many-steps-out-of-the-type-it-asked
  (with-hosts
    ;; from 3 by 3, from 4 by 2 and by 3
    (is (= 3 (:exits (verdict :leap identity))))
    ;; the guards of the publication keep every step inside the type
    (is (= 0 (:exits (verdict :publish identity))))))

(deftest the-gate-answer-says-when-the-near-cases-reached-the-cap
  (with-hosts
    ;; every comparison of these stays inside the check scope
    (is (false? (:capped? (verdict :leap identity))))
    (is (false? (:capped? (verdict :publish identity))))
    ;; the walk's slack of 2000 over a million values needs more than the cap
    (is (true? (:capped? (verdict :walk identity))))))

(defn- typed-spec
  "A machine whose state type is named `state-type` and whose enum `enum-type`."
  [state-type enum-type]
  {:domain/id :typed/v1
   :domain/version "0.1.0"
   :types {enum-type [:enum :on :off]
           :typed/none [:map {:closed true}]
           state-type [:map {:closed true} [:light enum-type]]}
   :laws {}
   :machines
   {:typed/m
    {:state state-type
     :initial {:light :on}
     :transitions
     {:typed/turn {:id :typed/turn :state state-type :input :typed/none :input-domain [{}]
                   :guard true :updates {:light :off}}}}}})

(deftest a-type-name-jsdoc-reads-as-its-own-is-refused-by-name
  (doseq [id [:typed/big-int :typed/function :typed/null :typed/undefined :typed/void]
          [kind spec] [[:enum (typed-spec :typed/state id)] [:state (typed-spec id :typed/light)]]
          form [:js :ts]]
    (testing [kind id form]
      (is (= {:status :unsupported :reason :web/reserved-name :space :types :names [(names/pascal id)]}
             (select-keys (js/render (fixtures/lowered spec) :typed/m {:module "typed" :form form})
                          [:status :reason :space :names :files]))))))

(deftest a-jsdoc-tag-in-a-domain-version-stays-text
  (with-hosts
    (doseq [version ["@typedef {string} State" "0.1.0\n * @typedef {string} State */"]]
      (testing version
        (let [compiled (fixtures/lowered (assoc (typed-spec :typed/state :typed/light)
                                                :domain/version version))
              text-of #(first (vals (:files (js/render compiled :typed/m
                                                       {:module "typed" :form %}))))]
          (is (= :checked
                 (:types (try (gate/check! {:js (text-of :js) :ts (text-of :ts)} compiled
                                           (plan/machine-plan compiled :typed/m source/target nil)
                                           (case-export/export-cases compiled :typed/m {}))
                              (catch clojure.lang.ExceptionInfo e (ex-data e)))))))))))

(def ^:private safe-max 9007199254740991)

(def ^:private large [:get [:var :state] :n])

(defn- large-spec
  "One step over a field of every safe integer from zero, started at the last."
  [guard update]
  {:domain/id :large/v1
   :domain/version "0.1.0"
   :types {:large/none [:map {:closed true}]
           :large/state [:map {:closed true} [:n [:int {:min 0 :max safe-max}]]]}
   :laws {}
   :machines
   {:large/m
    {:state :large/state
     :state-domain [{:n safe-max} {:n (dec safe-max)} {:n 0}]
     :initial {:n safe-max}
     :transitions
     {:large/go {:id :large/go :state :large/state :input :large/none :input-domain [{}]
                 :guard guard :updates {:n update}}}}}})

(deftest a-value-past-the-safe-integers-is-refused-by-name
  (doseq [[guard update] [[true [:* large large]]
                          [[:<= [:* large large] 5] large]
                          [true [:- [:+ large 1] 1]]
                          [[:< large 9223372036854775808N] large]]
          form [:js :ts]]
    (testing [guard update form]
      (is (= {:status :unsupported :reason :web/unsafe-integer}
             (select-keys (js/render (fixtures/lowered (large-spec guard update)) :large/m
                                     {:module "large" :form form})
                          [:status :reason :files]))))))

(deftest the-last-safe-integer-is-answered-as-the-model-does
  (with-hosts
    (let [compiled (fixtures/lowered (large-spec [:< 0 large safe-max safe-max] 0))
          reached (fixtures/lowered (large-spec [:< (dec safe-max) large] [:- safe-max large]))]
      (doseq [[what machine cases] [[:refused compiled 1] [:taken reached 2]]
              :let [text-of #(first (vals (:files (js/render machine :large/m
                                                             {:module "large" :form %}))))]]
        (testing what
          (is (= {:types :checked :cases cases}
                 (select-keys (gate/check! {:js (text-of :js) :ts (text-of :ts)} machine
                                           (plan/machine-plan machine :large/m source/target nil)
                                           (case-export/export-cases machine :large/m {}))
                              [:types :cases]))))))))
