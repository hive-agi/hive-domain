(ns hive-domain.emit.web.elm-gate-test
  "Wrong Elm cores that keep every exported case: the gate has to ask each invariant
   on its own, a step out of the state type, and what the module leaves open.

   A test that runs the text is skipped, with one `SKIP:` line, when elm or node is
   not on PATH."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.emit.web :as web]
            [hive-domain.emit.web.elm :as elm]
            [hive-domain.emit.web.elm.gate :as gate]
            [hive-domain.emit.web.fixtures :as fixtures]
            [hive-domain.emit.web.elm.replay :as replay]
            [hive-domain.emit.web.evidence :as evidence]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private hosts?
  (delay (try (some? (gate/hosts!)) (catch clojure.lang.ExceptionInfo _ false))))

(defmacro ^:private with-hosts [& body]
  `(if @hosts?
     (do ~@body)
     (println "SKIP: no elm or no node on PATH, a live Elm gate test did not run")))

(defn- built [spec machine-id opts]
  (:built (web/build elm/emitter (fixtures/lowered spec) machine-id
                     (assoc opts :module 'Demo.Core))))

(defn- verdict
  "The gate's answer for `core` with its text put through `edit`."
  [core edit]
  (try (gate/check! (update-in core [:texts :elm] edit))
       (catch clojure.lang.ExceptionInfo e (ex-data e))))

(def ^:private machines
  {:publish #(built (fixtures/publish-spec) :site/publication
                    {:refusals fixtures/publish-refusals})
   :leap #(built (fixtures/leap-spec) :leap/m {})
   :walk #(built (fixtures/walk-spec) :walk/m {:refusals fixtures/walk-refusals})})

(defn- replacing [right wrong]
  (fn [text]
    (assert (str/includes? text right) (str "the text lacks " right))
    (str/replace-first text right wrong)))

;; --- wrong texts that answer every exported case -----------------------------

(def ^:private live-is-valid
  "((state.liveIs == VerdictNone) || (state.liveIs == VerdictValid))")

(def ^:private nothing-live
  "((not (state.live == 0)) || (state.liveIs == VerdictNone))")

(defn- swapped [text]
  (-> text
      ((replacing live-is-valid "SWAP_"))
      ((replacing nothing-live live-is-valid))
      ((replacing "SWAP_" nothing-live))))

(defn- one-holds-both [text]
  (-> text
      ((replacing live-is-valid (str "(" live-is-valid " && " nothing-live ")")))
      ((replacing (str "(State state) =\n    " nothing-live) "(State state) =\n    True"))))

(def ^:private checked-next
  "Result.mapError Invalid (validateState { state | n = (state.n + input.by) })")

(def ^:private wrong-texts
  "`[what machine edit]`."
  [["the invariants swapped" :publish swapped]
   ["one invariant holds the rules of both" :publish one-holds-both]
   ["the next state is not checked" :leap
    (replacing checked-next "Ok (State { state | n = (state.n + input.by) })")]
   ["an invalid next state is called the state" :leap
    (replacing checked-next
               "Ok (Result.withDefault state_ (validateState { state | n = (state.n + input.by) }))")]
   ["an invalid next state is a refusal" :leap
    (replacing checked-next (str "Result.mapError (\\_ -> Refused RefusalUnnamed) "
                                 "(validateState { state | n = (state.n + input.by) })"))]
   ["an invalid next state names another field" :leap
    (replacing checked-next (str "Result.mapError (\\_ -> Invalid (OutOfType \"by\")) "
                                 "(validateState { state | n = (state.n + input.by) })"))]
   ;; past the check scope
   ["a wider slack in the guard" :walk
    (replacing "(input.at <= (state.last + 2000))" "(input.at <= (state.last + 3999))")]
   ["a wider slack in the invariant" :walk
    (replacing "(state.farthest <= (state.last + 2000))" "(state.farthest <= (state.last + 3999))")]
   ["places compared by the thousand" :walk
    (replacing "(state.last <= input.at)" "(state.last // 1000 <= input.at // 1000)")]
   ["an update capped" :walk
    (replacing "last = input.at" "last = (min 6000 input.at)")]
   ["an invariant false from 6000 on" :walk
    (replacing "(state.farthest <= (state.last + 2000))"
               "(state.last < 6000 && state.farthest <= (state.last + 2000))")]])

(deftest ^:integration a-wrong-text-that-keeps-the-cases-is-refused
  (with-hosts
    (doseq [[what machine edit] wrong-texts]
      (testing what
        (let [{:keys [lines] :as refusal} (verdict ((machines machine)) edit)]
          (is (= [:elm/gate-refused :replay] ((juxt :reason :step) refusal)) (pr-str lines)))))))

(deftest ^:integration a-module-that-opens-a-checked-record-is-refused
  (with-hosts
    (doseq [[what right wrong lines]
            [["the state" "    , State\n" "    , State(..)\n" ["State" "State(..)"]]
             ["an input" "    , Size\n" "    , Size(..)\n" ["Size" "Size(..)"]]
             ["a helper" "    , step\n" "    , step\n    , within_\n" ["within_"]]]]
      (testing what
        (is (= {:reason :elm/gate-refused :step :exposed :lines lines}
               (select-keys (verdict ((machines :leap)) (replacing right wrong))
                            [:reason :step :lines])))))))

(deftest ^:integration the-gate-says-how-many-steps-out-of-the-type-it-asked
  (with-hosts
    ;; from 3 by 3, from 4 by 2 and by 3
    (is (= 3 (:exits (verdict ((machines :leap)) identity))))
    ;; the guards of the publication keep every step inside the type
    (is (= 0 (:exits (verdict ((machines :publish)) identity))))))

(deftest ^:integration the-gate-answer-says-when-the-near-cases-reached-the-cap
  (with-hosts
    (is (false? (:capped? (verdict ((machines :leap)) identity))))
    (is (true? (:capped? (verdict ((machines :walk)) identity))))))

(deftest ^:integration the-gate-says-how-many-cases-it-drew
  (with-hosts
    (let [{:keys [compiled plan export] :as core} ((machines :walk))
          {:keys [cases drawn]} (verdict core identity)]
      (is (= 9 cases))
      (is (= (count (:cases (evidence/evidence compiled plan export))) drawn))
      (is (< cases drawn)))))

(deftest a-case-outside-the-check-scope-is-a-row-like-an-exported-one
  (let [{:keys [plan export]} ((machines :leap))
        drawn {:transition :leap/jump :state {:n 1} :input {:by 3} :outcome :ok :next {:n 4}}
        refused {:transition :leap/jump :state {:n 5} :input {:by 3} :outcome :refused :refusal nil}
        row (fn [args answer refusal]
              ["transition leap/jump" args
               {"take" answer "step" answer "refusal" refusal "enabled" (nil? refusal)}])
        rows (fn [evidence] (frequencies (replay/rows plan export evidence)))
        added (merge-with - (rows {:cases [drawn refused]}) (rows nil))]
    (is (= {(row [{"by" 3} {"n" 1}] {"ok" {"n" 4}} nil) 1
            (row [{"by" 3} {"n" 5}] {"refused" "hive-domain.emit.web/unnamed"}
                 "hive-domain.emit.web/unnamed") 1}
           (into {} (filter (comp pos? val)) added)))))

;; --- integers ----------------------------------------------------------------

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
                          [[:< large 9223372036854775808N] large]]]
    (testing [guard update]
      (is (= {:status :unsupported :reason :web/unsafe-integer}
             (select-keys (elm/render (fixtures/lowered (large-spec guard update)) :large/m
                                      {:module 'Large})
                          [:status :reason :files]))))))

(deftest ^:integration the-last-safe-integer-is-answered-as-the-model-does
  (with-hosts
    (doseq [[what spec cases] [[:refused (large-spec [:< 0 large safe-max safe-max] 0) 1]
                               [:taken (large-spec [:< (dec safe-max) large] [:- safe-max large]) 2]]]
      (testing what
        (is (= {:host :elm :cases cases}
               (select-keys (verdict (built spec :large/m {}) identity) [:host :cases])))))))
