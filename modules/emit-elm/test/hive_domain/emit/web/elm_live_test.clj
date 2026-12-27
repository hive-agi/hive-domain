(ns hive-domain.emit.web.elm-live-test
  "The Elm core emitter against a real elm and node: every machine passes its gate,
   and the gate turns red.

   Skipped, with one `SKIP:` line each, when `elm` or `node` is not on PATH: a
   machine without them proves nothing either way."
  (:require [clojure.java.io :as io]
            [clojure.java.shell :as shell]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing use-fixtures]]
            [hive-domain.case-export :as case-export]
            [hive-domain.emit.go-fixtures :as go-fixtures]
            [hive-domain.emit.web :as web]
            [hive-domain.emit.web.elm :as elm]
            [hive-domain.emit.web.elm.gate :as gate]
            [hive-domain.emit.web.elm.source :as source]
            [hive-domain.emit.web.fixtures :as fixtures]
            [hive-domain.emit.web.host :as host]
            [hive-domain.emit.web.names :as names]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- answers? [program]
  (try (zero? (:exit (shell/sh (host/program! :elm/core program) "--version")))
       (catch clojure.lang.ExceptionInfo _absent false)))

(def ^:private elm?
  (delay (and (answers? "elm") (answers? "node"))))

(defmacro ^:private with-elm
  "Run `body` when there are an elm and a node to run the generated text."
  [& body]
  `(if @elm?
     (do ~@body)
     (println "SKIP: no elm or no node on PATH, a live Elm emitter test did not run")))

;; --- machines ----------------------------------------------------------------

(defn- s [k] [:get [:var :state] k])

(defn- i [k] [:get [:var :input] k])

(defn- transition [state input inputs]
  (fn [id guard updates]
    [id {:id id :state state :input input :input-domain inputs :guard guard :updates updates}]))

(defn- odd-spec
  "Every operator, negative bounds, a product that answers -0, fields called like
   the two parameters of the text, and no named refusal."
  []
  (let [signed (transition :odd/state :odd/pair (for [n [-1 0 1] b [true false]] {:input n :step b}))
        bare (transition :odd/state :odd/none [{}])]
    {:domain/id :odd/v1
     :domain/version "0.1.0 -} {- of a comment"
     :types {:odd/kind [:enum :none :true :last-read]
             :odd/none [:map {:closed true}]
             :odd/pair [:map {:closed true} [:input [:int {:min -1 :max 1}]] [:step :boolean]]
             :odd/state [:map {:closed true}
                         [:state :odd/kind] [:input [:int {:min -2 :max 2}]] [:initial :boolean]]}
     :laws {:odd/small {:kind :invariant :params {:state :odd/state}
                        :assert [:and [:<= -2 (s :input)] [:> 3 (s :input)] [:>= 2 (s :input)]]}}
     :machines
     {:odd/m
      {:state :odd/state
       :initial {:state :none :input -2 :initial false}
       :invariants [:odd/small]
       :transitions
       (into {}
             [(signed :odd/clamp [:= (s :initial) (i :step)]
                      {:input [:max -2 [:min 2 [:- (s :input) (i :input)]] -1]})
              (signed :odd/times [:or [:not= (s :state) :last-read] (i :step)]
                      {:input [:* (s :input) (i :input)] :initial [:not (i :step)]})
              (bare :odd/turn [:in (s :state) #{:none :true}]
                    {:state [:if [:= (s :state) :none] :true :last-read]})
              (bare :odd/flip [:implies (s :initial) [:< (s :input) 0]]
                    {:input [:- (s :input)] :initial true})])}}}))

(def ^:private basics
  "What every Elm module can read of Basics and the default imports, without the
   operators."
  {:values ["abs" "acos" "always" "asin" "atan" "atan2" "ceiling" "clamp" "compare" "cos"
            "degrees" "e" "floor" "fromPolar" "identity" "isInfinite" "isNaN" "logBase" "max"
            "min" "modBy" "negate" "never" "not" "pi" "radians" "remainderBy" "round" "sin"
            "sqrt" "tan" "toFloat" "toPolar" "truncate" "turns" "xor"]
   :types ["Bool" "Char" "Cmd" "EQ" "Err" "False" "Float" "GT" "Int" "Just" "LT" "List" "Maybe"
           "Never" "Nothing" "Ok" "Order" "Program" "Result" "String" "Sub" "True"]})

(defn- free
  "The names of `basics` that `space` of the target leaves to a machine."
  [space]
  (remove (get-in source/target [:reserved space]) (get basics space)))

(defn- basics-spec
  "A transition for every free value name, its input types called by the free type
   names in turn, over a state type called `main`."
  []
  {:domain/id :basics/v1
   :domain/version "0.1.0"
   :types (into {:basics/main [:map {:closed true} [:e [:int {:min 0 :max 1}]]]}
                (map (fn [type-name] [(keyword "basics" type-name)
                                      [:map {:closed true} [:pi [:int {:min 0 :max 1}]]]]))
                (free :types))
   :laws {}
   :machines
   {:basics/m
    {:state :basics/main
     :initial {:e 0}
     :transitions
     (into {}
           (map (fn [value-name type-name]
                  ((transition :basics/main (keyword "basics" type-name) [{:pi 0} {:pi 1}])
                   (keyword "basics" value-name) [:= (s :e) (i :pi)] {:e [:- 1 (s :e)]}))
                (free :values) (cycle (free :types))))}}})

(defn- bare-spec
  "A machine of one transition `[guard updates]` that reads no input, over the
   `fields` of its state, with the one law `law` when it is given."
  [fields initial [guard updates] & [law]]
  {:domain/id :bare/v1
   :domain/version "0.1.0"
   :types {:bare/lone [:enum :only]
           :bare/none [:map {:closed true}]
           :bare/state (into [:map {:closed true}] fields)}
   :laws (when law {:bare/law {:kind :invariant :params {:state :bare/state} :assert law}})
   :machines
   {:bare/m (cond-> {:state :bare/state
                     :initial initial
                     :transitions (into {} [((transition :bare/state :bare/none [{}])
                                             :bare/go guard updates)])}
              law (assoc :invariants [:bare/law]))}})

(def ^:private bare-machines
  "The smallest machines, each a case Elm could have no text for."
  {:a-state-without-a-field [[] {} [true {}] true]
   :an-enum-of-one-member [[[:kind :bare/lone]] {:kind :only} [[:= (s :kind) :only] {:kind :only}]]
   :a-guard-that-never-holds [[[:n [:int {:min 0 :max 0}]]] {:n 0} [false {}]]
   :fields-called-like-functions [[[:max [:int {:min 0 :max 3}]] [:not :boolean] [:step :boolean]]
                                  {:max 0 :not false :step true}
                                  [[:not (s :not)] {:max [:min 3 [:+ (s :max) 1]] :not (s :step)}]]
   :negative-literals [[[:n [:int {:min -5 :max 5}]]] {:n -5}
                       [[:>= [:- (s :n) -5] 0] {:n [:max -5 [:- [:- (s :n)] -1 1]]}]]})

(def ^:private machines
  "`{name [compile machine-id refusals]}`."
  {:counter [go-fixtures/counter :counter/m go-fixtures/counter-refusals]
   :horizon [#(fixtures/lowered (fixtures/horizon-spec)) :horizon/follower
             go-fixtures/horizon-refusals]
   :publish [#(fixtures/lowered (fixtures/publish-spec)) :site/publication
             fixtures/publish-refusals]
   :odd [#(fixtures/lowered (odd-spec)) :odd/m nil]
   :basics [#(fixtures/lowered (basics-spec)) :basics/m nil]
   :unguarded [#(fixtures/lowered
                 (update-in (odd-spec) [:machines :odd/m :transitions]
                            (fn [transitions]
                              {:odd/turn (assoc (:odd/turn transitions) :guard true)})))
               :odd/m nil]})

(defn- module-of [machine]
  (symbol (str "Demo." (names/pascal machine))))

(defn- options [machine]
  {:module (module-of machine) :refusals (get-in machines [machine 2])})

(defn- text-of [machine]
  (let [[compile machine-id] (machines machine)]
    (first (vals (:files (elm/render (compile) machine-id (options machine)))))))

(defn- exported [machine]
  (let [[compile machine-id refusals] (machines machine)]
    (case-export/export-cases (compile) machine-id {:refusals refusals})))

(defn- checked
  "The gate's refusal of `text` as the core of `machine`, or nil."
  [machine text]
  (let [[compile machine-id] (machines machine)
        {:keys [built]} (web/build elm/emitter (compile) machine-id (options machine))]
    (try (gate/check! (assoc-in built [:texts :elm] text))
         nil
         (catch clojure.lang.ExceptionInfo e (ex-data e)))))

;; --- effects -----------------------------------------------------------------

(defn- with-temp-dir [f]
  (let [dir (.toFile (java.nio.file.Files/createTempDirectory
                      "hive-domain-elm-test"
                      (make-array java.nio.file.attribute.FileAttribute 0)))]
    (try (f dir)
         (finally (run! #(io/delete-file % true) (reverse (file-seq dir)))))))

(defn- files-in [dir]
  (into [] (comp (filter #(.isFile %)) (map #(str (.relativize (.toPath dir) (.toPath %)))))
        (file-seq dir)))

(defn- gate-directories
  "What the gates of this test have in its root now."
  []
  (set (.list (io/file host/*root*))))

(defn- in-its-own-root
  "Run the test `f` with a root of its own, so a gate running beside it is not
   taken for a directory it left behind."
  [f]
  (with-temp-dir #(binding [host/*root* (str %)] (f))))

(use-fixtures :each in-its-own-root)

;; --- the gate, green ---------------------------------------------------------

(deftest ^:integration every-machine-passes-its-gate-and-is-written
  (with-elm
    (doseq [[machine [compile machine-id]] machines]
      (testing machine
        (with-temp-dir
          (fn [dir]
            (let [before (gate-directories)
                  cases (count (:cases (exported machine)))
                  {:keys [status gate export-header files written] :as answer}
                  (elm/emit! (compile) machine-id (options machine) dir)]
              (is (= :emitted status) (pr-str (select-keys answer [:reason :step :names :lines])))
              (is (= {:host :elm :cases cases} (select-keys gate [:host :cases])))
              (is (str/starts-with? (str (:version gate)) "0.19."))
              (is (str/starts-with? (str (:node gate)) "v"))
              (is (< 0 cases (:checks gate 0)))
              (is (true? (:exhaustive? export-header)))
              (is (nil? files))
              (is (= [(str "Demo/" (names/pascal machine) ".elm")] (files-in dir)))
              (is (= (text-of machine) (slurp (first written))))
              (is (= before (gate-directories))))))))))

(deftest ^:integration the-smallest-machines-pass-the-gate
  (with-elm
    (doseq [[what arguments] bare-machines]
      (testing what
        (let [{:keys [built]} (web/build elm/emitter (fixtures/lowered (apply bare-spec arguments))
                                         :bare/m {:module 'Bare})
              answer (try (gate/check! built) (catch clojure.lang.ExceptionInfo e (ex-data e)))]
          (is (= :elm (:host answer)) (pr-str (:lines answer))))))))

;; --- the gate, red -----------------------------------------------------------

(def ^:private wrong-counters
  "`[right wrong]` texts of the counter, each one fault that Elm compiles."
  [;; a guard, its refusal, an update, the initial state, an invariant
   ["(state.count < 2)" "(state.count <= 2)"]
   ["if not (0 < input.step) then" "if False then"]
   ["Just RefusalAtLimit" "Just RefusalClosed"]
   ["(state.count + input.step)" "state.count"]
   ["count = 0 }" "count = 1 }"]
   ["(state.count <= 2)" "(state.count < 2)"]
   ["input_ state_ == Nothing" "input_ state_ /= Nothing"]
   ["Err (Refused refusal_)" "Err (Invalid (OutOfType \"count\"))"]
   ;; the limits of a type
   ["within_ 0 2" "within_ 0 3"]
   ["within_ 0 2" "within_ 1 2"]
   [" && floor (toFloat n_) == n_" ""]
   ["Err (OutOfType \"count\")" "Err (OutOfType \"status\")"]
   ;; the model's own names
   ["\"open\"\n" "\"opened\"\n"]
   ["\"open\" ->" "\"opened\" ->"]
   ["\"counter/closed\"" "\"counter/shut\""]
   ;; the dispatch of step
   ["close input_ state_\n" "bump input_ state_\n"]])

(deftest ^:integration a-wrong-text-turns-the-gate-red
  (with-elm
    (let [text (text-of :counter)
          before (gate-directories)]
      (is (nil? (checked :counter text)))
      (doseq [[right wrong] wrong-counters]
        (testing (pr-str right wrong)
          (is (str/includes? text right))
          (let [refusal (checked :counter (str/replace-first text right wrong))]
            (is (= [:elm/gate-refused :replay] ((juxt :reason :step) refusal))
                (pr-str (:lines refusal)))
            (is (pos? (:failures refusal 0)))
            (is (seq (:lines refusal))))))
      (is (= before (gate-directories))))))

(deftest ^:integration two-tables-wrong-alike-turn-the-gate-red
  (with-elm
    (let [swapped (-> (text-of :counter)
                      (str/replace "\"open\"" "\"held\"")
                      (str/replace "\"closed\"" "\"open\"")
                      (str/replace "\"held\"" "\"closed\""))
          {:keys [step lines]} (checked :counter swapped)]
      (is (= :replay step))
      (is (some #(str/starts-with? % "to-string Status of \"open\" answers \"closed\"") lines)))))

(deftest ^:integration a-module-that-does-not-compile-or-does-not-end-is-refused
  (with-elm
    (doseq [[step right wrong said]
            [[:compile "Ok (State fields_)" "Ok fields_" "TYPE MISMATCH"]
             [:compile "    , closeRefusal\n" "" "closeRefusal"]
             [:compile "Counter exposing" "Contador exposing" "Contador"]
             [:compile "initial =\n" "initial =\n    Debug.log \"\" <|\n" "Debug"]
             [:compile "{-| A counter/status." "import Html\n\n{-| A counter/status." "Html"]
             ;; a recursion that is no loop ends the program without an answer
             [:answer "bumpRefusal input_ state_ == Nothing" "not (bumpEnabled input_ state_)"
              "Maximum call stack"]]]
      (testing (pr-str wrong)
        (let [text (text-of :counter)
              refusal (checked :counter (str/replace-first text right wrong))]
          (is (str/includes? text right))
          (is (= [:elm/gate-refused step] ((juxt :reason :step) refusal)))
          (is (some #(str/includes? % said) (:lines refusal)) (pr-str (:lines refusal))))))))

(deftest ^:integration a-next-state-outside-the-type-is-answered-as-invalid
  (with-elm
    (let [unlimited (update-in (go-fixtures/counter-spec)
                               [:machines :counter/m :transitions :counter/bump :guard]
                               (fn [[head open _limit step]] [head open step]))]
      (with-temp-dir
        (fn [dir]
          (let [refusal (elm/emit! (fixtures/lowered unlimited) :counter/m {:module 'Counter} dir)]
            (is (= [:unsupported :elm/gate-refused :replay]
                   ((juxt :status :reason :step) refusal)))
            (is (some #(str/includes? % "\"take\":{\"invalid\":{\"out-of-type\":\"count\"}}")
                      (:lines refusal)))
            (is (= [] (files-in dir)))))))))
