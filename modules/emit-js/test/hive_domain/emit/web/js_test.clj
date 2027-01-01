(ns hive-domain.emit.web.js-test
  "The JavaScript core emitter: its golden text in both forms, that node and deno
   replay every machine, and that its gate turns red.

   A test that runs the text is skipped, with one `SKIP:` line, when node or deno
   is not on PATH: a machine without them proves nothing either way."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [are deftest is testing use-fixtures]]
            [clojure.walk :as walk]
            [hive-domain.case-export :as case-export]
            [hive-domain.emit.go-fixtures :as go-fixtures]
            [hive-domain.emit.web.fixtures :as fixtures]
            [hive-domain.emit.web.host :as host]
            [hive-domain.emit.web.js :as js]
            [hive-domain.emit.web.js.gate :as gate]
            [hive-domain.emit.web.js.source :as source]
            [hive-domain.emit.web.plan :as plan]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; --- machines ----------------------------------------------------------------

(def ^:private awkward-names
  "The two roots an expression reads, and two names of the host."
  {:gate/play :gate/load :gate/advance :gate/object
   :gate/pause :gate/state* :gate/finish :gate/input})

(defn- awkward
  "The gate fixture with its transitions renamed. `:gate/state` is its state type
   as well, so a transition of that name is written after the renaming."
  [form]
  (walk/postwalk #(get awkward-names % %) form))

(defn- awkward-spec []
  (update-in (awkward (fixtures/gate-spec)) [:machines :gate/m :transitions]
             #(-> %
                  (assoc :gate/state (assoc (:gate/state* %) :id :gate/state))
                  (dissoc :gate/state*))))

(def ^:private awkward-refusals
  (let [table (awkward fixtures/gate-refusals)]
    (-> table (assoc :gate/state (:gate/state* table)) (dissoc :gate/state*))))

(defn- signed-spec
  "A product, a negation and a field with no update, each of which JavaScript can
   answer -0 for."
  []
  (let [n [:get [:var :state] :n]
        small [:int {:min -2 :max 2}]
        transition (fn [id input inputs updates]
                     [id {:id id :state :signed/state :input input :input-domain inputs
                          :guard [:<= n 2] :updates updates}])]
    {:domain/id :signed/v1
     :domain/version "0.1.0"
     :types {:signed/state [:map {:closed true} [:n small] [:last-n small]]
             :signed/nothing [:map {:closed true}]
             :signed/factor [:map {:closed true} [:by [:int {:min -1 :max 1}]]]}
     :laws {}
     :machines
     {:signed/m
      {:state :signed/state
       :initial {:n 2 :last-n 0}
       :transitions
       (into {}
             [(transition :signed/scale :signed/factor (mapv #(hash-map :by %) [-1 0 1])
                          {:n [:* n [:get [:var :input] :by]] :last-n n})
              (transition :signed/flip :signed/nothing [{}] {:n [:- n]})])}}}))

(defn- open-spec
  "Guards that never refuse, a membership, a boolean update, an enum chosen by a
   condition, literals alone in a comparison, and names a comment or an object
   literal could trip on."
  []
  (let [s (fn [k] [:get [:var :state] k])
        transition (fn [id updates]
                     [id {:id id :state :open/state :input :open/none
                          :input-domain [{}] :guard true :updates updates}])]
    {:domain/id :open/v1
     :domain/version "0.1.0 */ of a comment"
     :types {:open/kind [:enum :none :class :last-read]
             :open/none [:map {:closed true}]
             :open/state [:map {:closed true}
                          [:default :open/kind] [:constructor :boolean] [:__proto__ :boolean]]}
     :laws {:open/known {:kind :invariant :params {:state :open/state}
                         :assert [:and [:in (s :default) #{:none :class :last-read}] [:= 1 1]]}}
     :machines
     {:open/m
      {:state :open/state
       :initial {:default :none :constructor false :__proto__ true}
       :invariants [:open/known]
       :transitions
       (into {}
             [(transition :open/turn
                          {:default [:if [:in (s :default) #{:none :last-read}] :class :last-read]})
              (transition :open/swap
                          {:constructor (s :__proto__)
                           :__proto__ [:or [:not (s :constructor)] [:< 2 1]]})])}}}))

(defn- inherited-spec
  "Enum fields every object inherits a member of: TypeScript reads a literal of
   such a field as a string where `Object.freeze` infers its type. One member
   holds U+2028, which ends a line in a regular expression and in no string."
  []
  {:domain/id :inherited/v1
   :domain/version "0.1.0"
   :types {:inherited/hue [:enum :red :green (keyword (str "a" (char 0x2028) "b"))]
           :inherited/none [:map {:closed true}]
           :inherited/state [:map {:closed true}
                             [:constructor :inherited/hue] [:to-string :inherited/hue]]}
   :laws {}
   :machines
   {:inherited/m
    {:state :inherited/state
     :initial {:constructor :red :to-string :green}
     :transitions
     {:inherited/turn {:id :inherited/turn :state :inherited/state :input :inherited/none
                       :input-domain [{}] :guard true
                       :updates {:constructor :green}}}}}})

(def ^:private machines
  "`{name [compile machine-id refusals cases]}`."
  {:counter [go-fixtures/counter :counter/m go-fixtures/counter-refusals 18]
   :horizon [#(fixtures/lowered (fixtures/horizon-spec)) :horizon/follower
             go-fixtures/horizon-refusals 1024]
   :publish [#(fixtures/lowered (fixtures/publish-spec)) :site/publication
             fixtures/publish-refusals 120]
   :gate [#(fixtures/lowered (fixtures/gate-spec)) :gate/m fixtures/gate-refusals 42]
   :awkward [#(fixtures/lowered (awkward-spec)) :gate/m awkward-refusals 42]
   :signed [#(fixtures/lowered (signed-spec)) :signed/m nil 36]
   :open [#(fixtures/lowered (open-spec)) :open/m nil 24]
   :inherited [#(fixtures/lowered (inherited-spec)) :inherited/m nil 2]})

(defn- options [machine form]
  {:module (name machine) :form form :refusals (get-in machines [machine 2])})

(defn- rendered [machine form]
  (let [[compile machine-id] (machines machine)]
    (js/render (compile) machine-id (options machine form))))

(defn- text-of [machine form]
  (first (vals (:files (rendered machine form)))))

(defn- texts-of [machine]
  {:js (text-of machine :js) :ts (text-of machine :ts)})

(defn- planned [machine]
  (let [[compile machine-id refusals] (machines machine)]
    (plan/machine-plan (compile) machine-id source/target refusals)))

(defn- exported [machine]
  (let [[compile machine-id refusals] (machines machine)]
    (case-export/export-cases (compile) machine-id {:refusals refusals})))

;; --- effects -----------------------------------------------------------------

(defn- with-temp-dir [f]
  (let [dir (.toFile (java.nio.file.Files/createTempDirectory
                      "hive-domain-js-test" (make-array java.nio.file.attribute.FileAttribute 0)))]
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

(defn- refusal-of [f]
  (try (f) nil (catch clojure.lang.ExceptionInfo e (ex-data e))))

(def ^:private hosts?
  (delay (nil? (refusal-of gate/hosts!))))

(defmacro ^:private with-hosts
  "Run `body` when there are a node and a deno to run the generated text."
  [& body]
  `(if @hosts?
     (do ~@body)
     (println "SKIP: no node or no deno on PATH, a live JavaScript emitter test did not run")))

(def ^:private bun?
  (delay (some? (host/program-path "bun"))))

(defmacro ^:private with-bun
  "Run `body` when there is a bun beside node and deno."
  [& body]
  `(if (and @hosts? @bun?)
     (do ~@body)
     (println "SKIP: no bun on PATH, a live JavaScript emitter test did not run")))

(defn- checked
  "The gate's refusal of `texts` as the core of `machine`, or nil."
  [machine texts]
  (let [compiled ((first (machines machine)))]
    (refusal-of #(gate/check! texts compiled (planned machine) (exported machine)))))

(defn- broken
  "The gate's refusal of `machine` with `right` once replaced in one form."
  [machine form right wrong]
  (let [texts (texts-of machine)]
    (assert (str/includes? (texts form) right) (str "the text lacks " right))
    (checked machine (update texts form str/replace-first right wrong))))

;; --- text --------------------------------------------------------------------

(deftest the-text-is-the-golden-one
  (doseq [machine [:counter :horizon]
          form [:js :ts]]
    (testing [machine form]
      (let [{:keys [status emitter files]} (rendered machine form)
            path (str (name machine) "." (name form))]
        (is (= [:rendered :js/core] [status emitter]))
        (is (= [path] (keys files)))
        (is (= (slurp (io/resource (str "hive_domain/golden/web/js/" path))) (get files path)))
        (is (= files (:files (rendered machine form))))))))

(deftest the-module-imports-and-evaluates-nothing
  (doseq [machine (keys machines)
          [form text] (texts-of machine)]
    (testing [machine form]
      (is (nil? (re-find #"(?m)^\s*import\b|\bimport\(|\brequire\(|\beval\(|\bFunction\(" text))))))

;; --- the gate, green ---------------------------------------------------------

(deftest every-machine-passes-its-gate-and-is-written
  (with-hosts
    (doseq [[machine [compile machine-id _ cases]] machines]
      (testing machine
        (with-temp-dir
          (fn [dir]
            (let [before (gate-directories)
                  {:keys [status gate export-header written files] :as answer}
                  (js/emit! (compile) machine-id (options machine :js) dir)]
              (is (= :emitted status) (pr-str (select-keys answer [:reason :form :step :lines])))
              (is (= {:types :checked :cases cases} (select-keys gate [:types :cases])))
              (is (str/starts-with? (str (get-in gate [:hosts :js])) "node "))
              (is (str/starts-with? (str (get-in gate [:hosts :ts])) "deno "))
              (is (str/starts-with? (str (get-in gate [:hosts :bun])) (if @bun? "bun " ":absent")))
              (is (< (* 4 cases) (:checks gate 0)))
              (is (true? (:exhaustive? export-header)))
              (is (nil? files))
              (is (= 1 (count written)))
              (is (= (text-of machine :js) (some-> (first written) slurp)))
              (is (= before (gate-directories))))))))))

(deftest the-form-asked-for-is-written-under-its-module-path
  (with-hosts
    (with-temp-dir
      (fn [dir]
        (js/emit! (go-fixtures/counter) :counter/m
                  (assoc (options :counter :ts) :module "generated/counter") dir)
        (is (= ["generated/counter.ts"] (files-in dir)))
        (is (= (text-of :counter :ts) (slurp (io/file dir "generated/counter.ts"))))))))

;; --- the gate, red -----------------------------------------------------------

(deftest a-wrong-text-turns-the-gate-red
  (with-hosts
    (is (nil? (checked :counter (texts-of :counter))))
    (are [form right wrong] (let [before (gate-directories)
                                  refusal (broken :counter form right wrong)]
                              (and (= [:js/gate-refused form :replay]
                                      ((juxt :reason :form :step) refusal))
                                   (pos? (:failures refusal))
                                   (seq (:lines refusal))
                                   (= before (gate-directories))))
      ;; a guard, in each form, its refusal, an update, the initial state
      :js "(state_.count < 2)" "(state_.count <= 2)"
      :ts "(state_.count < 2)" "(state_.count <= 2)"
      :js "!(0 < input_.step)" "false"
      :js "return \"counter/at-limit\"" "return \"counter/closed\""
      :js "(state_.count + input_.step) + 0" "state_.count"
      :js "count: 0 })" "count: 1 })"
      ;; an invariant
      :js "return (state_.count <= 2)" "return (state_.count < 2)"
      ;; the limits of a type
      :js "isInt_(value_[\"count\"], 0, 2)" "isInt_(value_[\"count\"], 0, 3)"
      :js "isInt_(value_[\"count\"], 0, 2)" "isInt_(value_[\"count\"], 1, 2)"
      :js "Number.isInteger(value_)" "true"
      :js " || value_[\"status\"] === \"closed\"" ""
      :js "if (!Object.hasOwn(value_, \"count\"))" "if (false)"
      :js "case \"status\": case \"count\": continue;" "default: continue;"
      :js "extra_.length > 0" "false"
      ;; a guard asked of a value outside its type
      :js "return validateState(state_) === null && " "return "
      :ts "return validateState(state_) === null && " "return "
      :js "validateBumpInput(input_) === null && closeRefusal" "closeRefusal"
      :ts "validateBumpInput(input_) === null && closeRefusal" "closeRefusal"
      ;; the dispatch of step
      :js "return close(state_, input_)" "return bump(state_, input_)"
      :js "problem: { problem: \"unknown-transition\" }" "problem: null"
      ;; the names of JSON
      :js "\"status\": value_.status" "\"state\": value_.status"
      :js "count: record_[\"count\"]" "count: 0"
      ;; an argument that is written to, and a name too many
      :js "= nextOf_(from_, input_)" "= Object.assign(from_, nextOf_(from_, input_))"
      :js "function isInt_" "export function isInt_")))

(deftest a-negative-zero-never-leaves-a-step
  (with-hosts
    (doseq [right ["(state_.n * input_.by) + 0" "(- state_.n) + 0"]]
      (testing right
        (let [refusal (broken :signed :js right (subs right 0 (- (count right) 4)))]
          (is (= [:js/gate-refused :replay] ((juxt :reason :step) refusal)))
          (is (some #(str/includes? % "n: -0") (:lines refusal))))))))

(deftest a-text-that-is-wrong-on-bun-alone-is-refused
  (with-bun
    (are [machine form right wrong] (let [refused #(broken machine form right wrong)]
                                      (and (= [:js/gate-refused form :bun :replay]
                                              ((juxt :reason :form :host :step) (refused)))
                                           ;; node, deno and the types see nothing wrong
                                           (binding [host/*programs* {"bun" "absent"}]
                                             (nil? (refused)))))
      :counter :js "(state_.count < 2)" "(\"Bun\" in globalThis || state_.count < 2)"
      :counter :ts "(state_.count < 2)" "(\"Bun\" in globalThis || state_.count < 2)"
      :signed :js "(- state_.n) + 0" "(- state_.n) + (\"Bun\" in globalThis ? -0 : 0)")))

(deftest the-answer-says-whether-there-was-a-bun
  (with-hosts
    (with-temp-dir
      (fn [dir]
        (binding [host/*programs* {"bun" "absent"}]
          (is (= :absent (get-in (js/emit! (go-fixtures/counter) :counter/m
                                           (options :counter :js) dir)
                                 [:gate :hosts :bun]))))))))

(deftest a-module-that-does-not-load-or-does-not-answer-is-refused
  (with-hosts
    (are [step form suffix] (let [refusal (checked :counter
                                                   (update (texts-of :counter) form str suffix))]
                              (and (= [:js/gate-refused form step]
                                      ((juxt :reason :form :step) refusal))
                                   (vector? (:lines refusal))))
      :load :js "const broken_ = (;\n"
      :load :js "missing_();\n"
      :load :ts "const broken_: = 1;\n"
      :answer :js "process.exit(0);\n"
      :answer :js "console.log(\"replayed 1 node 0\"); process.exit(0);\n")))

(deftest a-wrong-type-turns-the-gate-red
  (with-hosts
    (are [form right wrong] (let [refusal (broken :counter form right wrong)]
                              (and (= [:js/gate-refused :types] ((juxt :reason :step) refusal))
                                   (some #(str/includes? % "[ERROR]") (:lines refusal))
                                   (some #(str/includes? % (str "core." (name form)))
                                         (:lines refusal))))
      ;; a field, a refusal and a member the text uses and the types lack
      :ts "readonly count: number" "readonly count: string"
      :js "readonly count: number" "readonly count: string"
      :ts "\"counter/at-limit\" |" ""
      :js "\"counter/at-limit\" |" ""
      :ts "Status = \"open\" | \"closed\"" "Status = \"open\""
      :js "@typedef {\"open\" | \"closed\"}" "@typedef {\"open\"}")))

(deftest a-module-that-never-ends-is-a-timeout
  (with-hosts
    (binding [host/*timeout-ms* 3000]
      (let [before (gate-directories)]
        (is (= {:reason :js/gate-timeout :form :js :timeout-ms 3000}
               (select-keys (checked :counter
                                     (update (texts-of :counter) :js str "while (true) {}\n"))
                            [:reason :form :timeout-ms])))
        (is (= before (gate-directories)))))))

(deftest gates-at-once-do-not-disturb-each-other
  (with-hosts
    (let [verdict (juxt :reason :form :step :failures :lines)
          guard #(broken :counter :js "(state_.count < 2)" "(state_.count <= 2)")
          zero #(broken :signed :js "(- state_.n) + 0" "(- state_.n)")
          right #(checked :counter (texts-of :counter))
          alone (mapv (comp verdict #(%)) [guard zero right])
          together (mapv #(future (verdict (%))) [guard zero right guard zero right])]
      (is (= [:js/gate-refused :js/gate-refused nil] (mapv first alone)))
      (is (= (into alone alone) (mapv deref together)))
      (is (= #{} (gate-directories))))))

(deftest a-missing-host-is-a-refusal
  (with-temp-dir
    (fn [dir]
      (let [program (doto (io/file dir "program") (spit "") (.setExecutable true))
            emitted #(js/emit! (go-fixtures/counter) :counter/m (options :counter :js) dir)]
        (doseq [absent [(io/file dir "absent") dir]
                [missing node deno] [["node" absent program] ["deno" program absent]]]
          (testing [missing (str absent)]
            (binding [host/*programs* {"node" (str node) "deno" (str deno)}]
              (is (= {:status :unsupported :reason :js/gate-unavailable :program missing}
                     (select-keys (emitted) [:status :reason :program])))
              (is (= ["program"] (files-in dir))))))))))

(deftest a-next-state-outside-the-type-is-answered-as-invalid
  (with-hosts
    (let [unlimited (update-in (go-fixtures/counter-spec)
                               [:machines :counter/m :transitions :counter/bump :guard]
                               (fn [[head open _limit step]] [head open step]))]
      (with-temp-dir
        (fn [dir]
          (let [refusal (js/emit! (fixtures/lowered unlimited) :counter/m
                                  {:module "counter" :form :js} dir)]
            (is (= [:unsupported :js/gate-refused :replay]
                   ((juxt :status :reason :step) refusal)))
            (is (some #(str/includes? % (str "answers { outcome: 'invalid', part: 'next', "
                                             "problem: { problem: 'out-of-type', field: 'count' } }"))
                      (:lines refusal)))
            (is (= [] (files-in dir)))))))))

;; --- refusals ----------------------------------------------------------------

(defn- counter-renamed [id]
  (fixtures/lowered
   (update-in (go-fixtures/counter-spec) [:machines :counter/m :transitions]
              #(-> % (assoc id (assoc (:counter/close %) :id id)) (dissoc :counter/close)))))

(deftest a-name-the-module-uses-is-refused
  (doseq [word ["step" "json" "then" "delete"]]
    (testing word
      (is (= {:status :unsupported :reason :web/reserved-name :space :values :names [word]}
             (select-keys (js/render (counter-renamed (keyword "counter" word)) :counter/m
                                     {:module "counter" :form :js})
                          [:status :reason :space :names :files]))))))

(deftest a-request-outside-the-slice-is-refused-as-data
  (are [reason machine-id options]
       (let [answer (js/render (go-fixtures/counter) machine-id options)]
         (and (= [:unsupported reason] ((juxt :status :reason) answer))
              (not (contains? answer :files))))
    :js/invalid-module :counter/m {:form :js}
    :js/invalid-module :counter/m {:form :js :module "../counter"}
    :js/invalid-module :counter/m {:form :js :module "/counter"}
    :js/invalid-module :counter/m {:form :js :module 'counter}
    :js/unknown-form :counter/m {:module "counter"}
    :js/unknown-form :counter/m {:module "counter" :form :jsx}
    :js/export-not-exhaustive :counter/m {:module "counter" :form :js :limit 1}
    :web/unknown-machine :counter/nope {:module "counter" :form :js}
    :web/refusal-arity-mismatch :counter/m {:module "counter" :form :js
                                            :refusals {:counter/bump [:a/b]}}))
