(ns hive-domain.emit.web.cljc-test
  "The CLJC core emitter: its golden text, what the text answers when loaded, and
   that its gate turns red. The text is run on the JVM only."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [are deftest is testing]]
            [clojure.walk :as walk]
            [hive-domain.case-export :as case-export]
            [hive-domain.emit.go-fixtures :as go-fixtures]
            [hive-domain.emit.web.cljc :as cljc]
            [hive-domain.emit.web.cljc.gate :as gate]
            [hive-domain.emit.web.cljc.source :as source]
            [hive-domain.emit.web.fixtures :as fixtures]
            [hive-domain.emit.web.plan :as plan]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; --- machines ----------------------------------------------------------------

(def ^:private awkward-names
  "Two clojure.core names, and the two roots an expression reads."
  {:gate/play :gate/load :gate/advance :gate/next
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

(def ^:private machines
  "`{name [compile machine-id refusals cases]}`."
  {:counter [go-fixtures/counter :counter/m go-fixtures/counter-refusals 18]
   :horizon [#(fixtures/lowered (fixtures/horizon-spec)) :horizon/follower
             go-fixtures/horizon-refusals 1024]
   :publish [#(fixtures/lowered (fixtures/publish-spec)) :site/publication
             fixtures/publish-refusals 120]
   :gate [#(fixtures/lowered (fixtures/gate-spec)) :gate/m fixtures/gate-refusals 42]
   :awkward [#(fixtures/lowered (awkward-spec)) :gate/m awkward-refusals 42]
   :leap [#(fixtures/lowered (fixtures/leap-spec)) :leap/m nil 12]
   :walk [#(fixtures/lowered (fixtures/walk-spec)) :walk/m fixtures/walk-refusals 9]})

(defn- options [machine]
  {:namespace (symbol (str "hive-domain.golden.web.cljc." (name machine)))
   :refusals (get-in machines [machine 2])})

(defn- rendered [machine]
  (let [[compile machine-id] (machines machine)]
    (cljc/render (compile) machine-id (options machine))))

(defn- text-of [machine]
  (first (vals (:files (rendered machine)))))

(defn- planned [machine]
  (let [[compile machine-id refusals] (machines machine)]
    (plan/machine-plan (compile) machine-id source/target refusals)))

(defn- exported [machine]
  (let [[compile machine-id refusals] (machines machine)]
    (case-export/export-cases (compile) machine-id {:refusals refusals})))

;; --- effects -----------------------------------------------------------------

(defn- with-temp-dir [f]
  (let [dir (.toFile (java.nio.file.Files/createTempDirectory
                      "hive-domain-cljc" (make-array java.nio.file.attribute.FileAttribute 0)))]
    (try (f dir)
         (finally (run! #(io/delete-file % true) (reverse (file-seq dir)))))))

(defn- files-in [dir]
  (into [] (comp (filter #(.isFile %)) (map #(str (.relativize (.toPath dir) (.toPath %)))))
        (file-seq dir)))

(defn- loaded-namespaces []
  [(set (map ns-name (all-ns))) (loaded-libs)])

(defn- refusal-of [f]
  (try (f) nil (catch clojure.lang.ExceptionInfo e (ex-data e))))

(defn- checked
  "The gate's refusal of `text` as the core of `machine`, or nil."
  [machine text]
  (let [[compile] (machines machine)]
    (refusal-of #(gate/check! text (compile) (planned machine) (exported machine)))))

;; --- text --------------------------------------------------------------------

(deftest the-text-is-the-golden-one
  (doseq [machine [:counter :horizon]]
    (testing machine
      (let [{:keys [status emitter files]} (rendered machine)
            path (str "hive_domain/golden/web/cljc/" (name machine) ".cljc")]
        (is (= [:rendered :cljc/core] [status emitter]))
        (is (= [path] (keys files)))
        (is (= (slurp (io/file "test" path)) (get files path)))
        (is (= files (:files (rendered machine))))))))

(deftest the-namespace-requires-nothing
  (are [machine clauses] (= clauses (drop 3 (read-string (text-of machine))))
    :counter []
    :horizon []
    :publish []
    :gate []
    :awkward '[(:refer-clojure :exclude [load next])]))

;; --- the gate, green ---------------------------------------------------------

(deftest a-transition-without-a-guard-is-never-enabled
  (let [path [:machines :counter/m :transitions :counter/close]
        spec (go-fixtures/counter-spec)
        emitted (fn [spec]
                  (with-temp-dir
                    #(let [answer (cljc/emit! (fixtures/lowered spec) :counter/m
                                              {:namespace 'demo.counter} %)
                           text (slurp (first (:written answer)))]
                       [(:status answer) (:gate answer)
                        (subs text (str/index-of text "(def initial"))])))
        without (emitted (update-in spec path dissoc :guard))]
    (is (= :emitted (first without)))
    (is (= without (emitted (assoc-in spec (conj path :guard) false))))))

(deftest every-machine-passes-its-gate-and-is-written
  (doseq [[machine [compile machine-id _ cases]] machines]
    (testing machine
      (with-temp-dir
        (fn [dir]
          (let [before (loaded-namespaces)
                {:keys [status gate export-header written files]}
                (cljc/emit! (compile) machine-id (options machine) dir)]
            (is (= :emitted status))
            (is (= {:host :jvm :cases cases} (select-keys gate [:host :cases])))
            (is (< (* 6 cases) (:checks gate)))
            (is (true? (:exhaustive? export-header)))
            (is (nil? files))
            (is (= 1 (count written)))
            (is (= (text-of machine) (slurp (first written))))
            (is (= before (loaded-namespaces)))))))))

(deftest a-caller-reads-answers-as-data
  (gate/with-core (text-of :awkward)
    (fn [core]
      (let [step (core "step")
            state (core "initial")
            playing {:phase :playing :at 0}]
        (is (= {:phase :paused :at 0} state))
        (is (= {:outcome :ok :next playing} (step :gate/load state {})))
        (is (= {:outcome :ok :next {:phase :playing :at 2}} (step :gate/next playing {:by 2})))
        (is (= {:outcome :refused :refusal :gate/not-playing} (step :gate/state state {})))
        (is (= {:outcome :refused :refusal :gate/not-at-the-end} (step :gate/input playing {})))
        (is (= {:outcome :invalid :part :transition :problem {:problem :unknown-transition}}
               (step :gate/nope state {})))
        (is (= {:outcome :invalid :part :input
                :problem {:problem :unknown-fields :extra {:by 1}}}
               (step :gate/load state {:by 1})))
        (is (= {:outcome :invalid :part :state :problem {:problem :missing-field :field :at}}
               (step :gate/load {:phase :paused} {})))))))

(deftest no-guard-holds-for-a-value-outside-its-type
  (gate/with-core (text-of :counter)
    (fn [core]
      (doseq [enabled ["bump-enabled" "close-enabled"]]
        (testing enabled
          (are [answer state input] (= answer ((core enabled) state input))
            true {:status :open :count 0} {:step 1}
            false nil {:step 1}
            false {:status :open :count 0} nil
            false nil nil
            false {} {}
            false {:status :open} {:step 1}
            false {:status :open :count -1} {:step 1}
            false {:status :open :count 0 :owner "a"} {:step 1}
            false {:status :open :count 0} {:step 2}))))))

(deftest a-next-state-outside-the-type-is-answered-as-invalid
  (let [unlimited (update-in (go-fixtures/counter-spec)
                             [:machines :counter/m :transitions :counter/bump :guard]
                             (fn [[head open _limit step]] [head open step]))
        options {:namespace 'demo.counter}
        compiled (fixtures/lowered unlimited)]
    (gate/with-core (first (vals (:files (cljc/render compiled :counter/m options))))
      (fn [core]
        (is (= {:outcome :invalid :part :next :problem {:problem :out-of-type :field :count}}
               ((core "step") :counter/bump {:status :open :count 2} {:step 1})))))
    (testing "the model takes no such step, so the gate is red and nothing is written"
      (with-temp-dir
        (fn [dir]
          (let [before (loaded-namespaces)
                refusal (cljc/emit! compiled :counter/m options dir)]
            (is (= [:unsupported :cljc/gate-refused :replay]
                   ((juxt :status :reason :step) refusal)))
            (is (pos? (:failures refusal)))
            (is (= [] (files-in dir)))
            (is (= before (loaded-namespaces)))))))))

;; --- states a consumer stores ------------------------------------------------

(deftest the-initial-state-has-exactly-the-fields-of-the-state-type
  (are [machine fields] (= fields (gate/with-core (text-of machine) #(set (keys (% "initial")))))
    :counter #{:status :count}
    :horizon #{:watermark}
    :publish #{:draft :draft-is :live :live-is}
    :gate #{:phase :at}))

(defn- reachable
  "Every state the core reaches: the initial one and each state its own `step`
   answers for a case."
  [core cases]
  (into #{(core "initial")}
        (keep (fn [{:keys [transition state input]}]
                (:next ((core "step") transition state input))))
        cases))

(deftest a-reachable-state-survives-printing-and-reading
  (doseq [machine (keys machines)
          :let [{:keys [cases]} (exported machine)]]
    (testing machine
      (gate/with-core (text-of machine)
        (fn [core]
          (let [states (reachable core cases)
                stored (map (comp edn/read-string pr-str) states)]
            (is (= (set (map :state cases)) states))
            (is (= (seq states) stored))
            (is (every? nil? (map (core "validate-state") stored)))))))))

(deftest a-state-of-another-version-is-refused-by-name
  (gate/with-core (text-of :counter)
    (fn [core]
      (are [problem state] (= problem ((core "validate-state") state))
        nil {:status :open :count 0}
        {:problem :missing-field :field :count} {:status :open}
        {:problem :missing-field :field :status} {}
        {:problem :unknown-fields :extra {:owner "a"}} {:status :open :count 0 :owner "a"}
        {:problem :missing-field :field :count} {:status :open :owner "a"}
        {:problem :out-of-type :field :count} {:status :open :count 3}
        {:problem :not-a-map} nil))))

;; --- the gate, red -----------------------------------------------------------

(deftest a-wrong-text-turns-the-gate-red
  (is (nil? (checked :counter (text-of :counter))))
  (are [right wrong] (let [text (text-of :counter)
                           before (loaded-namespaces)
                           refusal (checked :counter (str/replace-first text right wrong))]
                       (and (str/includes? text right)
                            (= [:cljc/gate-refused :replay] ((juxt :reason :step) refusal))
                            (seq (:lines refusal))
                            (= before (loaded-namespaces))))
    ;; a guard, its refusal, an update, the initial state
    "(< (:count state*) 2)" "(<= (:count state*) 2)"
    "(< 0 (:step input*))" "true"
    ":counter/at-limit\n" ":counter/closed\n"
    "(+ (:count state*) (:step input*))" "(:count state*)"
    ":count 0}" ":count 1}"
    ;; an invariant
    "(<= (:count state*) 2))" "(< (:count state*) 2))"
    ;; the limits of a type
    "(<= 0 (:count value*) 2)" "(<= 0 (:count value*) 3)"
    "(<= 0 (:count value*) 2)" "(<= 1 (:count value*) 2)"
    "(integer? (:count value*))" "(number? (:count value*))"
    "#{:open :closed}" "#{:open}"
    "(not (contains? value* :count))" "false"
    "(not= {} (dissoc value* :status :count))" "false"
    ;; a guard asked of a value outside its type
    "(and (nil? (validate-state state*))" "(and true"
    "(nil? (validate-bump-input input*))" "true"
    ;; the dispatch of step
    ":counter/close (close state* input*)" ":counter/close (bump state* input*)"
    "{:problem :unknown-transition}" "nil"))

(defn- replacing [right wrong]
  (fn [text]
    (assert (str/includes? text right) (str "the text lacks " right))
    (str/replace-first text right wrong)))

(def ^:private live-is-valid
  "(or (= (:live-is state*) :none) (= (:live-is state*) :valid))")

(def ^:private nothing-live
  "(or (not (= (:live state*) 0)) (= (:live-is state*) :none))")

(defn- swapped [text]
  (-> text
      ((replacing live-is-valid "swap*"))
      ((replacing nothing-live live-is-valid))
      ((replacing "swap*" nothing-live))))

(defn- one-holds-both [text]
  (-> text
      ((replacing live-is-valid (str "(and " live-is-valid " " nothing-live ")")))
      ((replacing (str "  " nothing-live ")") "  true)"))))

(deftest a-wrong-text-that-keeps-the-cases-is-refused
  (doseq [[what machine edit]
          [["the invariants swapped" :publish swapped]
           ["one invariant holds the rules of both" :publish one-holds-both]
           ["the next state is not checked" :leap
            (replacing "(if (validate-state next*)" "(if nil")]
           ["an invalid next state is called the state" :leap
            (replacing ":part :next" ":part :state")]
           ["a wider slack in the guard" :walk
            (replacing "(<= (:at input*) (+ (:last state*) 2000))"
                       "(<= (:at input*) (+ (:last state*) 3999))")]
           ["a wider slack in the invariant" :walk
            (replacing "(<= (:farthest state*) (+ (:last state*) 2000))"
                       "(<= (:farthest state*) (+ (:last state*) 3999))")]
           ["places compared by the thousand" :walk
            (replacing "(<= (:last state*) (:at input*))"
                       "(<= (quot (:last state*) 1000) (quot (:at input*) 1000))")]
           ["an update capped past the check scope" :walk
            (replacing ":last (:at input*)" ":last (min 6000 (:at input*))")]
           ["a type of whole thousands" :walk
            (replacing "(integer? (:last value*))"
                       "(integer? (:last value*)) (contains? #{0 1 999 -1} (rem (:last value*) 1000))")]
           ["an invariant false past the check scope" :walk
            (replacing "(<= (:farthest state*) (+ (:last state*) 2000))"
                       "(and (< (:last state*) 6000) (<= (:farthest state*) (+ (:last state*) 2000)))")]]]
    (testing what
      (is (= [:cljc/gate-refused :replay]
             ((juxt :reason :step) (checked machine (edit (text-of machine)))))))))

(deftest the-gate-says-how-many-steps-out-of-the-type-it-asked
  (are [machine exits] (= exits (:exits (gate/check! (text-of machine)
                                                     ((first (machines machine)))
                                                     (planned machine) (exported machine))))
    ;; from 3 by 3, from 4 by 2 and by 3
    :leap 3
    ;; the guards of the publication keep every step inside the type
    :publish 0))

(deftest the-gate-answer-says-when-the-near-cases-reached-the-cap
  (are [machine capped?] (= capped? (:capped? (gate/check! (text-of machine)
                                                          ((first (machines machine)))
                                                          (planned machine) (exported machine))))
    ;; a check scope that every comparison stays inside
    :leap false
    :publish false
    ;; the walk's slack of 2000 over a million values needs more than the cap
    :walk true))

(deftest a-text-that-does-not-load-is-refused
  (are [machine right wrong] (let [text (text-of machine)
                                   before (loaded-namespaces)
                                   refusal (checked machine (str/replace-first text right wrong))]
                               (and (str/includes? text right)
                                    (= [:cljc/gate-refused :load] ((juxt :reason :step) refusal))
                                    (seq (:lines refusal))
                                    (= before (loaded-namespaces))))
    :counter "(def initial" "(def initial ("
    :counter "(:count state*)" "(:count missing*)"
    ;; the warning that a clojure.core name is replaced
    :awkward "[load next]" "[load]"))

;; --- refusals ----------------------------------------------------------------

(defn- counter-renamed [id]
  (fixtures/lowered
   (update-in (go-fixtures/counter-spec) [:machines :counter/m :transitions]
              #(-> % (assoc id (assoc (:counter/close %) :id id)) (dissoc :counter/close)))))

(deftest a-name-the-text-uses-is-refused
  (doseq [word ["step" "dissoc" "assoc" "cond"]]
    (testing word
      (is (= {:status :unsupported :reason :web/reserved-name :space :values :names [word]}
             (select-keys (cljc/render (counter-renamed (keyword "counter" word)) :counter/m
                                       {:namespace 'demo.counter})
                          [:status :reason :space :names :files]))))))

(deftest every-symbol-of-the-text-is-declared-or-reserved
  (doseq [machine (keys machines)
          :let [[_ & forms] (read-string (str "[" (text-of machine) "]"))
                declared (set (map (comp str second) forms))
                read-names (into #{} (comp (filter symbol?) (map str)
                                           (remove #(str/ends-with? % "*")))
                                 (tree-seq coll? seq forms))
                operators #{"+" "-" "*" "=" "<" "<=" ">" ">=" "not="}
                predicates #{"map?" "contains?" "integer?" "boolean?" "nil?"}]]
    (testing machine
      (is (= #{} (into #{} (remove (some-fn declared operators predicates
                                            (get-in source/target [:reserved :values])))
                       read-names))))))

(deftest a-request-outside-the-slice-is-refused-as-data
  (are [reason machine-id options]
       (let [answer (cljc/render (go-fixtures/counter) machine-id options)]
         (and (= [:unsupported reason] ((juxt :status :reason) answer))
              (not (contains? answer :files))))
    :cljc/invalid-namespace :counter/m {}
    :cljc/invalid-namespace :counter/m {:namespace "demo.counter"}
    :cljc/invalid-namespace :counter/m {:namespace 'counter}
    :cljc/invalid-namespace :counter/m {:namespace 'demo/counter}
    :cljc/export-not-exhaustive :counter/m {:namespace 'demo.counter :limit 1}
    :web/unknown-machine :counter/nope {:namespace 'demo.counter}
    :web/refusal-arity-mismatch :counter/m {:namespace 'demo.counter
                                            :refusals {:counter/bump [:a/b]}}))
