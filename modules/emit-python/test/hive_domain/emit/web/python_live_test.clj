(ns hive-domain.emit.web.python-live-test
  "The Python core emitter against a real Python: every machine passes its gate,
   and the gate turns red. The annotations are never checked here.

   Skipped, with one `SKIP:` line each, when `python3` on PATH is absent or older
   than 3.10: a machine without it proves nothing either way."
  (:require [clojure.java.io :as io]
            [clojure.java.shell :as shell]
            [clojure.set :as set]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing use-fixtures]]
            [hive-domain.case-export :as case-export]
            [hive-domain.emit.go-fixtures :as go-fixtures]
            [hive-domain.emit.web.fixtures :as fixtures]
            [hive-domain.emit.web.names :as names]
            [hive-domain.emit.web.plan :as plan]
            [hive-domain.emit.web.python :as python]
            [hive-domain.emit.web.python.gate :as gate]
            [hive-domain.emit.web.python.source :as source]
            [jsonista.core :as json]
            [hive-domain.emit.web.host :as host]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private python?
  (delay (try (zero? (:exit (shell/sh "python3" "-I" "-c"
                                      "import sys; sys.exit(sys.version_info < (3, 10))")))
              (catch java.io.IOException _absent false))))

(defmacro ^:private with-python
  "Run `body` when there is a Python that can run the generated text."
  [& body]
  `(if @python?
     (do ~@body)
     (println "SKIP: no python3 of 3.10 or later on PATH, a live Python emitter test did not run")))

;; --- machines ----------------------------------------------------------------

(defn- s [k] [:get [:var :state] k])

(defn- i [k] [:get [:var :input] k])

(defn- odd-spec
  "Names Python gives a meaning of its own: builtins, soft keywords, `self` and
   the two parameters of the generated text."
  []
  (let [transition (fn [id input inputs guard updates]
                     [id {:id id :state :odd/self :input input :input-domain inputs
                          :guard guard :updates updates}])
        nothing (fn [id guard updates] (transition id :odd/print [{}] guard updates))]
    {:domain/id :odd/v1
     :domain/version "0.1.0"
     :types {:odd/type [:enum :none :true :name :value]
             :odd/print [:map {:closed true}]
             :odd/list [:map {:closed true} [:max [:int {:min -1 :max 1}]] [:match :boolean]]
             :odd/self [:map {:closed true}
                        [:self :odd/type] [:type [:int {:min -2 :max 2}]] [:case :boolean]]}
     :laws {}
     :machines
     {:odd/m
      {:state :odd/self
       :initial {:self :none :type -2 :case false}
       :transitions
       (into {}
             [(transition :odd/input :odd/list (for [n [-1 0 1] b [true false]] {:max n :match b})
                          [:= (s :case) (i :match)]
                          {:type [:max -2 [:min 2 [:- (s :type) (i :max)]]]})
              (transition :odd/state :odd/list (for [n [-1 0 1]] {:max n :match true})
                          [:not= (s :self) :name]
                          {:type [:* (s :type) (i :max)] :case [:not (i :match)]})
              (nothing :odd/match [:in (s :self) #{:none :true}]
                       {:self [:if [:= (s :self) :none] :true :name]})
              (nothing :odd/next [:not (s :case)] {:type [:- (s :type)] :case true})])}}}))

(def ^:private machines
  "`{name [compile machine-id refusals]}`."
  {:counter [go-fixtures/counter :counter/m go-fixtures/counter-refusals]
   :horizon [#(fixtures/lowered (fixtures/horizon-spec)) :horizon/follower
             go-fixtures/horizon-refusals]
   :publish [#(fixtures/lowered (fixtures/publish-spec)) :site/publication
             fixtures/publish-refusals]
   :gate [#(fixtures/lowered (fixtures/gate-spec)) :gate/m fixtures/gate-refusals]
   :odd [#(fixtures/lowered (odd-spec)) :odd/m nil]})

(defn- options [machine]
  {:module (symbol (str "demo." (name machine))) :refusals (get-in machines [machine 2])})

(defn- text-of [machine]
  (let [[compile machine-id] (machines machine)]
    (first (vals (:files (python/render (compile) machine-id (options machine)))))))

(defn- exported [machine]
  (let [[compile machine-id refusals] (machines machine)]
    (case-export/export-cases (compile) machine-id {:refusals refusals})))

(defn- checked
  "The gate's refusal of `text` as the core of `machine`, or nil."
  [machine text]
  (let [[compile machine-id refusals] (machines machine)
        compiled (compile)]
    (try (gate/check! {:compiled compiled
                       :plan (plan/machine-plan compiled machine-id source/target refusals)
                       :export (exported machine)
                       :texts {:python text}})
         nil
         (catch clojure.lang.ExceptionInfo e (ex-data e)))))

;; --- effects -----------------------------------------------------------------

(defn- with-temp-dir [f]
  (let [dir (.toFile (java.nio.file.Files/createTempDirectory
                      "hive-domain-python-test"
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
  (with-python
    (doseq [[machine [compile machine-id]] machines]
      (testing machine
        (with-temp-dir
          (fn [dir]
            (let [before (gate-directories)
                  cases (count (:cases (exported machine)))
                  {:keys [status gate export-header files written] :as answer}
                  (python/emit! (compile) machine-id (options machine) dir)]
              (is (= :emitted status) (pr-str (select-keys answer [:reason :step :lines])))
              (is (= {:host :python :cases cases} (select-keys gate [:host :cases])))
              (is (str/starts-with? (str (:version gate)) "3."))
              (is (< (* 4 cases) (:checks gate 0)))
              (is (true? (:exhaustive? export-header)))
              (is (nil? files))
              (is (= 1 (count written)))
              (is (= [(str "demo/" (name machine) ".py")] (files-in dir)))
              (is (= (text-of machine) (slurp (first written))))
              (is (= before (gate-directories))))))))))

(deftest ^:integration every-name-the-text-takes-from-elsewhere-is-reserved
  (with-python
    (doseq [machine (keys machines)]
      (testing machine
        (let [reader (str (io/file (io/resource "hive_domain/emit/web/python_names.py")))
              {:keys [out]} (shell/sh "python3" "-I" reader :in (text-of machine))
              {:keys [builtins imported]} (json/read-value out json/keyword-keys-object-mapper)
              {:keys [values types]} (:reserved source/target)]
          (is (seq builtins))
          (is (= #{} (set/difference (set builtins) values)))
          (is (= #{} (set/difference (set imported) values types))))))))

;; --- the gate, red -----------------------------------------------------------

(def ^:private wrong-counters
  "`[right wrong]` texts of the counter, each one fault."
  [;; a guard, its refusal, an update, the initial state, an invariant
   ["(state.count < 2)" "(state.count <= 2)"]
   ["not (0 < input.step)" "False"]
   ["return Refusal.AT_LIMIT" "return Refusal.CLOSED"]
   ["state.count + input.step" "state.count"]
   ["count=0)" "count=1)"]
   ["return state.count <= 2" "return state.count < 2"]
   ;; the limits of a type
   ["not 0 <= value.count <= 2" "not 0 <= value.count <= 3"]
   ["not 0 <= value.count <= 2" "not 1 <= value.count <= 2"]
   ["type(value.count) is not int or" "not isinstance(value.count, int) or"]
   ["type(value.count) is not int or" ""]
   ["type(value.status) is not Status" "False"]
   ["type(value) is not State" "value is None"]
   ;; a guard asked of a value outside its type
   ["        validate_state(state) is None\n" "        True\n"]
   ["and validate_bump_input(input) is None\n" "\n"]
   ;; the names of the wire
   ["OPEN = \"open\"" "OPEN = \"opened\""]
   ["{\"status\": self" "{\"state\": self"]
   ["if name not in data" "if False"]
   ["None, extra) if extra else data" "None, extra) if False else data"]
   ["member.value == text" "member.name == text"]
   ;; the dispatch of step, and what the module exports
   ["\"counter/close\": close" "\"counter/close\": bump"]
   ["Invalid(\"transition\", Problem(\"unknown-transition\"))" "None"]
   ["    \"bump\",\n" ""]
   ;; an argument that is written to
   ["count=entries[\"count\"]" "count=entries.pop(\"count\")"]])

(deftest ^:integration a-wrong-text-turns-the-gate-red
  (with-python
    (let [text (text-of :counter)
          before (gate-directories)]
      (is (nil? (checked :counter text)))
      (doseq [[right wrong] wrong-counters]
        (testing (pr-str right wrong)
          (is (str/includes? text right))
          (let [refusal (checked :counter (str/replace-first text right wrong))]
            (is (= [:python/gate-refused :replay] ((juxt :reason :step) refusal)))
            (is (pos? (:failures refusal 0)))
            (is (seq (:lines refusal))))))
      (is (= before (gate-directories))))))

(deftest ^:integration a-bool-is-no-int-and-an-int-is-no-bool
  (with-python
    (doseq [[machine right wrong value]
            [[:counter "type(value.count) is not int or" "not isinstance(value.count, int) or" "true"]
             [:odd "type(value.case) is not bool" "value.case not in (False, True)" "0"]]]
      (testing right
        (let [{:keys [step lines]} (checked machine (str/replace-first (text-of machine) right wrong))]
          (is (= :replay step))
          (is (some #(and (str/starts-with? % "validate_") (str/includes? % value)) lines)))))))

(deftest ^:integration a-module-that-does-not-load-or-does-not-answer-is-refused
  (with-python
    (doseq [[step suffix] [[:load "broken = (\n"]
                           [:load "missing()\n"]
                           [:load "raise SystemExit(0)\n"]
                           ;; a warning of the compiler
                           [:load "WARNED = \"\\d\"\n"]
                           [:answer "import os\nos._exit(0)\n"]
                           [:answer (str "import os\nprint('{\"replayed\": 1, \"version\": \"0\"}', flush=True)\n"
                                         "os._exit(0)\n")]
                           [:answer "print('noise')\n"]]]
      (testing suffix
        (let [refusal (checked :counter (str (text-of :counter) suffix))]
          (is (= [:python/gate-refused step] ((juxt :reason :step) refusal)))
          (is (vector? (:lines refusal))))))))

(deftest ^:integration a-next-state-outside-the-type-is-answered-as-invalid
  (with-python
    (let [unlimited (update-in (go-fixtures/counter-spec)
                               [:machines :counter/m :transitions :counter/bump :guard]
                               (fn [[head open _limit step]] [head open step]))]
      (with-temp-dir
        (fn [dir]
          (let [refusal (python/emit! (fixtures/lowered unlimited) :counter/m
                                      {:module 'demo.counter} dir)]
            (is (= [:unsupported :python/gate-refused :replay]
                   ((juxt :status :reason :step) refusal)))
            (is (some #(str/includes? % (str "answers Invalid(part='next', "
                                             "problem=Problem(problem='out-of-type', field='count'"))
                      (:lines refusal)))
            (is (= [] (files-in dir)))))))))
