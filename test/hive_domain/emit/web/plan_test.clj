(ns hive-domain.emit.web.plan-test
  "The plan three emitters consume: its whole shape as data, its meaning
   against every exported case, and every refusal by name."
  (:require [clojure.set :as set]
            [clojure.test :refer [are deftest is testing]]
            [hive-domain.case-export :as case-export]
            [hive-domain.emit.go-fixtures :as go-fixtures]
            [hive-domain.emit.web.fixtures :as fixtures]
            [hive-domain.emit.web.names :as names]
            [hive-domain.emit.web.plan :as plan]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- counter-plan [target]
  (plan/machine-plan (go-fixtures/counter) :counter/m target go-fixtures/counter-refusals))

(deftest the-counter-plan
  (let [status {:key :status :name "status" :kind :enum :enum-id :counter/status
                :enum-name "Status" :members [:open :closed]}
        tally {:key :count :name "count" :kind :int :min 0 :max 2}
        state {:type-id :counter/state :type-name "State" :validate-name "validateState"
               :fields [status tally]}
        input {:type-id :counter/bump-input :type-name "BumpInput"
               :validate-name "validateBumpInput"
               :fields [{:key :step :name "step" :kind :int :min 0 :max 1}]}]
    (is (= {:machine :counter/m
            :state-record state
            :records [input state]
            :enums [{:enum-id :counter/status :enum-name "Status"
                     :members [{:member :open :constructor "StatusOpen"}
                               {:member :closed :constructor "StatusClosed"}]}]
            :initial {:status :open :count 0}
            :refusals [{:refusal :counter/closed :constructor "RefusalClosed"}
                       {:refusal :counter/at-limit :constructor "RefusalAtLimit"}
                       {:refusal :counter/positive-step :constructor "RefusalPositiveStep"}
                       {:refusal plan/unnamed-refusal :constructor "RefusalUnnamed"}]
            :transitions
            [{:id :counter/bump :name "bump" :refusal-name "bumpRefusal"
              :enabled-name "bumpEnabled" :input-record input
              :checks [{:refusal :counter/closed :text "(state.status = StatusOpen)"}
                       {:refusal :counter/at-limit :text "(state.count < 2)"}
                       {:refusal :counter/positive-step :text "(0 < input.step)"}]
              :updates [{:field tally :text "(state.count + input.step)" :lo 0 :hi 3}]}
             {:id :counter/close :name "close" :refusal-name "closeRefusal"
              :enabled-name "closeEnabled" :input-record input
              :checks [{:refusal plan/unnamed-refusal :text "(state.status = StatusOpen)"}]
              :updates [{:field status :text "StatusClosed"}]}]
            :invariants [{:id :counter/never-over-two :name "invariantNeverOverTwo"
                          :text "(state.count <= 2)"}]}
           (counter-plan fixtures/text-target)))))

(defn- horizon-plan [target]
  (plan/machine-plan (fixtures/lowered (fixtures/horizon-spec)) :horizon/follower
                     target go-fixtures/horizon-refusals))

(deftest the-horizon-plan
  (let [top 9007199254740991
        wide (fn [k field-name] {:key k :name field-name :kind :int :min 0 :max top})
        state {:type-id :horizon/state :type-name "State" :validate-name "validateState"
               :fields [(wide :watermark "watermark")]}
        input {:type-id :horizon/pass :type-name "Pass" :validate-name "validatePass"
               :fields [(wide :settled "settled") (wide :fence "fence")
                        (wide :last-read "lastRead")
                        {:key :exhausted :name "exhausted" :kind :bool}
                        {:key :budget-spent :name "budgetSpent" :kind :bool}]}
        capped "min(input.settled, input.fence)"]
    (is (= {:machine :horizon/follower
            :state-record state
            :records [input state]
            :enums []
            :initial {:watermark 0}
            :refusals [{:refusal :horizon/pass-still-reading
                        :constructor "RefusalPassStillReading"}
                       {:refusal :horizon/last-read-behind-watermark
                        :constructor "RefusalLastReadBehindWatermark"}]
            :transitions
            [{:id :horizon/save :name "save" :refusal-name "saveRefusal"
              :enabled-name "saveEnabled" :input-record input
              :checks [{:refusal :horizon/pass-still-reading
                        :text "(input.exhausted or input.budgetSpent)"}
                       {:refusal :horizon/last-read-behind-watermark
                        :text "(state.watermark <= input.lastRead)"}]
              :updates [{:field (wide :watermark "watermark")
                         :text (str "max(state.watermark, (if input.exhausted then " capped
                                    " else min(" capped ", input.lastRead)))")
                         :lo 0 :hi top}]}]
            :invariants []}
           (horizon-plan fixtures/text-target)))
    (testing "the int64 fields of the Go fixture are refused"
      (is (= :web/unsafe-int-range
             (try (plan/machine-plan (go-fixtures/horizon) :horizon/follower
                                     fixtures/text-target nil)
                  (catch clojure.lang.ExceptionInfo e (:reason (ex-data e)))))))))

(defn- publish-plan [target]
  (plan/machine-plan (fixtures/lowered (fixtures/publish-spec)) :site/publication
                     target fixtures/publish-refusals))

(deftest the-publish-plan
  (let [revision (fn [k] {:key k :name (name k) :kind :int :min 0 :max 3})
        verdict (fn [k field-name] {:key k :name field-name :kind :enum :enum-id :site/verdict
                                    :enum-name "Verdict" :members [:none :valid :invalid]})
        state {:type-id :site/state :type-name "State" :validate-name "validateState"
               :fields [(revision :draft) (verdict :draft-is "draftIs")
                        (revision :live) (verdict :live-is "liveIs")]}
        input {:type-id :site/seen :type-name "Seen" :validate-name "validateSeen"
               :fields [(revision :seen)]}
        fresh "(input.seen = state.draft)"]
    (is (= {:machine :site/publication
            :state-record state
            :records [input state]
            :enums [{:enum-id :site/verdict :enum-name "Verdict"
                     :members [{:member :none :constructor "VerdictNone"}
                               {:member :valid :constructor "VerdictValid"}
                               {:member :invalid :constructor "VerdictInvalid"}]}]
            :initial {:draft 0 :draft-is :none :live 0 :live-is :none}
            :refusals [{:refusal :site/stale :constructor "RefusalStale"}
                       {:refusal :site/not-valid :constructor "RefusalNotValid"}
                       {:refusal :site/already-live :constructor "RefusalAlreadyLive"}
                       {:refusal plan/unnamed-refusal :constructor "RefusalUnnamed"}
                       {:refusal :site/out-of-revisions :constructor "RefusalOutOfRevisions"}]
            :transitions
            [{:id :site/publish :name "publish" :refusal-name "publishRefusal"
              :enabled-name "publishEnabled" :input-record input
              :checks [{:refusal :site/stale :text fresh}
                       {:refusal :site/not-valid :text "(state.draftIs = VerdictValid)"}
                       {:refusal :site/already-live :text "(state.live < state.draft)"}]
              :updates [{:field (revision :live) :text "state.draft" :lo 0 :hi 3}
                        {:field (verdict :live-is "liveIs") :text "state.draftIs"}]}
             {:id :site/refuse-stale :name "refuseStale" :refusal-name "refuseStaleRefusal"
              :enabled-name "refuseStaleEnabled" :input-record input
              :checks [{:refusal plan/unnamed-refusal :text (str "(not " fresh ")")}]
              :updates []}
             {:id :site/save-valid :name "saveValid" :refusal-name "saveValidRefusal"
              :enabled-name "saveValidEnabled" :input-record input
              :checks [{:refusal :site/stale :text fresh}
                       {:refusal :site/out-of-revisions :text "(state.draft < 3)"}]
              :updates [{:field (revision :draft) :text "(state.draft + 1)" :lo 1 :hi 4}
                        {:field (verdict :draft-is "draftIs") :text "VerdictValid"}]}]
            :invariants
            [{:id :site/live-is-never-invalid :name "invariantLiveIsNeverInvalid"
              :text "((state.liveIs = VerdictNone) or (state.liveIs = VerdictValid))"}
             {:id :site/nothing-live-before-publish :name "invariantNothingLiveBeforePublish"
              :text "((not (state.live = 0)) or (state.liveIs = VerdictNone))"}]}
           (publish-plan fixtures/text-target)))))

(defn- gate-plan [target]
  (plan/machine-plan (fixtures/lowered (fixtures/gate-spec)) :gate/m
                     target fixtures/gate-refusals))

(deftest a-refusal-and-an-empty-input-may-be-shared-by-transitions
  (let [{:keys [records refusals transitions initial]} (gate-plan fixtures/text-target)
        nothing {:type-id :gate/nothing :type-name "Nothing" :validate-name "validateNothing"
                 :fields []}]
    (testing "a refusal of three transitions is listed once and is no collision"
      (is (= [{:refusal :gate/not-playing :constructor "RefusalNotPlaying"}
              {:refusal :gate/past-the-end :constructor "RefusalPastTheEnd"}
              {:refusal :gate/not-at-the-end :constructor "RefusalNotAtTheEnd"}
              {:refusal :gate/not-paused :constructor "RefusalNotPaused"}]
             refusals))
      (is (= [:gate/advance :gate/finish :gate/pause]
             (for [{:keys [id checks]} transitions
                   :when (some #{:gate/not-playing} (map :refusal checks))]
               id))))
    (testing "a record with no field is listed once and is the input of each"
      (is (= [:gate/nothing :gate/state :gate/tick] (map :type-id records)))
      (is (= nothing (first records)))
      (is (= {:gate/finish nothing :gate/pause nothing :gate/play nothing}
             (into {} (comp (filter #(= :gate/nothing (get-in % [:input-record :type-id])))
                            (map (juxt :id :input-record)))
                   transitions))))
    (is (= {:phase :paused :at 0} initial))))

(defn- outcome
  "What a core written from `transition` answers for one case."
  [{:keys [checks updates]} {:keys [state input]}]
  (let [env {:state state :input input}
        refused (first (remove #((:text %) env) checks))]
    (if refused
      {:outcome :refused
       :refusal (when-not (= plan/unnamed-refusal (:refusal refused)) (:refusal refused))}
      {:outcome :ok
       :next (into state (map (fn [{:keys [field text]}] [(:key field) (text env)])) updates)})))

(deftest a-plan-answers-every-exported-case
  (doseq [[compiled machine-id refusals planned cases-count]
          [[(go-fixtures/counter) :counter/m go-fixtures/counter-refusals counter-plan 18]
           [(fixtures/lowered (fixtures/horizon-spec)) :horizon/follower
            go-fixtures/horizon-refusals horizon-plan 1024]
           [(fixtures/lowered (fixtures/publish-spec)) :site/publication
            fixtures/publish-refusals publish-plan 120]
           [(fixtures/lowered (fixtures/gate-spec)) :gate/m
            fixtures/gate-refusals gate-plan 42]]]
    (testing machine-id
      (let [{:keys [transitions invariants]} (planned fixtures/reading-target)
            by-id (into {} (map (juxt :id identity)) transitions)
            {:keys [header cases state-validity]}
            (case-export/export-cases compiled machine-id {:refusals refusals})]
        (is (:exhaustive? header))
        (is (= cases-count (count cases)))
        (is (= #{:ok :refused} (set (map :outcome cases))))
        (is (= (map #(select-keys % [:outcome :refusal :next]) cases)
               (map #(outcome (by-id (:transition %)) %) cases)))
        (is (= (map :valid? state-validity)
               (map (fn [{:keys [state]}] (every? #((:text %) {:state state}) invariants))
                    state-validity)))))))

(deftest only-value-names-and-texts-differ-between-targets
  (let [kebab (publish-plan (assoc fixtures/text-target :value-name names/kebab))
        camel (publish-plan fixtures/text-target)]
    (is (= ["save-valid" "save-valid-refusal" "save-valid-enabled"]
           ((juxt :name :refusal-name :enabled-name) (last (:transitions kebab)))))
    (is (= "validate-state" (get-in kebab [:state-record :validate-name])))
    (is (= "invariant-live-is-never-invalid" (get-in kebab [:invariants 0 :name])))
    (is (= (map (juxt :type-name :fields) (:records camel))
           (map (juxt :type-name :fields) (:records kebab))))
    (is (= (select-keys camel [:enums :refusals :initial])
           (select-keys kebab [:enums :refusals :initial])))))

;; --- refusals ----------------------------------------------------------------

(def ^:private bump [:machines :counter/m :transitions :counter/bump])

(defn- refusal-of
  "The `ex-data` of the counter plan with its compiled spec changed by `change`,
   or nil when a plan is answered."
  ([change] (refusal-of change {}))
  ([change {:keys [machine target refusals]
            :or {machine :counter/m target fixtures/text-target
                 refusals go-fixtures/counter-refusals}}]
   (try (plan/machine-plan (change (go-fixtures/counter)) machine target refusals)
        nil
        (catch clojure.lang.ExceptionInfo e (ex-data e)))))

(defn- with-type [id form]
  #(assoc-in % [:domain :types id :schema] form))

(defn- with-initial [initial]
  #(assoc-in % [:machines :counter/m :hive-test.stateful :initial] initial))

(defn- renamed
  "The compiled counter with the transition `:counter/close` under `id`."
  [id]
  (fn [compiled]
    (update-in compiled [:machines :counter/m :transitions]
               #(-> % (assoc id (assoc (:counter/close %) :id id)) (dissoc :counter/close)))))

(deftest a-machine-outside-the-slice-is-refused-by-name
  (is (nil? (refusal-of identity)))
  (are [reason change options] (= [reason :unsupported :web/core]
                                  ((juxt :reason :status :emitter) (refusal-of change options)))
    :web/unknown-machine identity {:machine :counter/nope}
    :web/transition-state-differs #(assoc-in % (conj bump :state) :counter/bump-input) {}
    :web/unknown-update-field #(assoc-in % (conj bump :updates) {:nope 1}) {}
    :web/refusals-of-unknown-transition identity {:refusals {:counter/nope [:a/b]}}
    :web/malformed-refusals identity {:refusals {:counter/bump [:plain :a/b :a/c]}}
    :web/malformed-refusals identity {:refusals {:counter/bump :a/b}}
    :web/refusal-arity-mismatch identity {:refusals {:counter/bump [:a/b]}}
    :web/refusal-arity-mismatch identity {:refusals {:counter/bump []}}
    :web/duplicate-refusal identity {:refusals {:counter/bump [:a/b :a/b :a/c]}}
    :web/missing-initial #(update-in % [:machines :counter/m] dissoc
                                     :initial :hive-test.stateful :recife) {}
    :web/initial-outside-the-state-type (with-initial {:status :open :count 3}) {}
    :web/initial-outside-the-state-type (with-initial {:status :nope :count 0}) {}
    :web/initial-outside-the-state-type (with-initial {:status :open}) {})
  (testing "a refusal inside an expression says where"
    (is (= {:reason :web/division-not-in-the-slice :transition :counter/bump :part :update
            :field :count}
           (select-keys (refusal-of #(assoc-in % (conj bump :updates :count) [:quot 1 2]))
                        [:reason :transition :part :field])))
    (is (= {:reason :web/division-not-in-the-slice :transition :counter/bump :part :guard
            :refusal :counter/at-limit}
           (select-keys (refusal-of #(assoc-in % (conj bump :guard 2) [:= [:mod 1 2] 0]))
                        [:reason :transition :part :refusal])))
    (is (= {:reason :web/type-mismatch :part :invariant :law :counter/never-over-two}
           (select-keys (refusal-of #(assoc-in % [:laws :counter/never-over-two :expression] 1))
                        [:reason :part :law])))))

(deftest a-guard-may-be-empty-or-true
  (let [checks (fn [guard refusals]
                 (-> (go-fixtures/counter)
                     (assoc-in (conj bump :guard) guard)
                     (plan/machine-plan :counter/m fixtures/text-target refusals)
                     (get-in [:transitions 0 :checks])))]
    (is (= [] (checks true nil)))
    (is (= [] (checks [:and] {:counter/bump []})))
    (is (= [{:refusal :a/b :text "true"}] (checks true {:counter/bump [:a/b]})))))

(defn- names-refused [change options]
  (select-keys (refusal-of change options) [:reason :space :names]))

(defn- collision [space collided]
  {:reason :web/identifier-collision :space space :names collided})

(deftest two-declarations-with-one-spelling-are-refused-for-every-target
  (doseq [value-name [names/camel names/kebab]
          :let [target (assoc fixtures/text-target :value-name value-name)]]
    (are [space collided change options]
         (= (collision space collided) (names-refused change (assoc options :target target)))
      :values ["bump" "bumpEnabled" "bumpRefusal"] (renamed :other/bump) {}
      :values ["bumpRefusal"] (renamed :counter/bump-refusal) {}
      :values ["bumpRefusal"] (renamed :counter/bumpRefusal) {}
      :values ["validateState"] (renamed :counter/validate-state) {}
      :values ["invariantNeverOverTwo"] (renamed :counter/invariant-never-over-two) {}
      :values ["initial"] (renamed :counter/initial) {}
      :types ["StatusHalfOpen"]
      (with-type :counter/status [:enum :open :closed :half-open :halfOpen]) {}
      :types ["RefusalX"] identity {:refusals {:counter/bump [:a/x :b/x :a/y]}}
      :types ["RefusalUnnamed"] identity {:refusals {:counter/bump [:a/unnamed :a/x :a/y]}}))
  (testing "a type named like a type of the file, or like a constructor"
    (let [moved (fn [id]
                  (fn [compiled]
                    (reduce #(assoc-in %1 [:machines :counter/m :transitions %2 :input] id)
                            (assoc-in compiled [:domain :types id]
                                      (get-in compiled [:domain :types :counter/bump-input]))
                            [:counter/bump :counter/close])))]
      (are [collided id] (= (collision :types collided) (names-refused (moved id) {}))
        ["Step"] :counter/step
        ["Refusal"] :counter/refusal
        ["State"] :other/state
        ["Status"] :other/status
        ["StatusOpen"] :counter/status-open))))

(defn- with-field
  "The compiled counter whose input has the further field `k`."
  [k]
  #(update-in % [:domain :types :counter/bump-input :schema] conj [k :boolean]))

(def ^:private targets
  "`:elm` stands for the languages with a module of their own: it reserves names of
   every space, as the target of modules/emit-elm does."
  {:typescript (assoc fixtures/text-target :reserved names/typescript-reserved)
   :elm (assoc fixtures/text-target
               :reserved {:values #{"case" "input" "max" "of" "port" "state" "type"}
                          :types #{"Bool" "Result" "String"}
                          :fields #{"case" "of" "port" "type"}})
   :cljc (assoc fixtures/text-target :reserved names/cljc-reserved :value-name names/kebab)})

(defn- reserved-name [space word]
  {:reason :web/reserved-name :space space :names [word]})

(defn- refused-for
  "The targets that refuse the counter changed by `change` for the reserved
   `word` of `space`; a target with any other refusal is answered with it."
  [change space word]
  (set (for [[id target] targets
             :let [refusal (names-refused change {:target target})]
             :when (seq refusal)]
         (if (= (reserved-name space word) refusal) id [id refusal]))))

(deftest a-word-a-target-reserves-is-refused-for-that-target-only
  (is (= #{} (refused-for identity nil nil)))
  (testing "a transition"
    (are [word refused] (= refused (refused-for (renamed (keyword "counter" word)) :values word))
      "delete" #{:typescript}
      "await" #{:typescript}
      "port" #{:elm}
      "state" #{:elm}
      "input" #{:elm}
      "recur" #{:cljc}
      "assoc" #{:cljc}
      "case" #{:typescript :elm :cljc}
      "max" #{:elm :cljc}
      "open" #{}))
  (testing "a field"
    (are [word refused] (= refused (refused-for (with-field (keyword word)) :fields word))
      "type" #{:elm}
      "of" #{:elm}
      "delete" #{}
      "max" #{}
      "state" #{}))
  (testing "a type"
    (let [status-as (fn [id]
                      (fn [compiled]
                        (-> compiled
                            (assoc-in [:domain :types id]
                                      (get-in compiled [:domain :types :counter/status]))
                            (assoc-in [:domain :types :counter/state :schema 2 1] id))))]
      (are [id word refused] (= refused (refused-for (status-as id) :types word))
        :counter/result "Result" #{:elm}
        :counter/bool "Bool" #{:elm}
        :counter/record "Record" #{:typescript}
        :counter/string "String" #{:typescript :elm}
        :counter/verdict "Verdict" #{}))))

(deftest every-reserved-word-is-refused
  (doseq [[id {:keys [reserved] :as target}] targets
          [space change] [[:values #(renamed (keyword "counter" %))]
                          [:fields #(with-field (keyword %))]]
          word (get reserved space)]
    (testing [id space word]
      (is (= (reserved-name space word) (names-refused (change word) {:target target}))))))

(def ^:private tested-reasons
  "Every reason a test of this directory asserts."
  #{:web/unknown-machine :web/transition-state-differs :web/unknown-update-field
    :web/refusals-of-unknown-transition :web/malformed-refusals :web/refusal-arity-mismatch
    :web/duplicate-refusal :web/missing-initial :web/initial-outside-the-state-type
    :web/identifier-collision :web/reserved-name
    :web/unbounded-int :web/unsafe-int-range :web/empty-int-range :web/optional-field
    :web/inline-enum :web/reference-to-non-enum :web/enum-members-not-keywords
    :web/unsupported-field-type :web/field-key-not-a-keyword :web/open-record
    :web/record-with-a-sum :web/state-or-input-not-a-record :web/field-name-collision
    :web/unsafe-integer :web/division-not-in-the-slice :web/unsupported-operator
    :web/unsupported-literal :web/unsupported-read :web/unknown-field :web/type-mismatch
    :web/not-an-enum-member :web/untyped-enum-literal
    :web/membership-outside-a-literal-set :web/expression-inside-a-literal-set})

(deftest a-reason-added-to-the-lowering-needs-a-test
  (let [written (into #{}
                      (mapcat #(map (comp keyword second)
                                    (re-seq #":(web/[a-z][a-z-]*)"
                                            (slurp (str "src/hive_domain/emit/web/" % ".clj")))))
                      ["names" "types" "expr" "plan"])]
    (is (= #{:web/core} (set/difference written tested-reasons)))
    (is (= #{} (set/difference tested-reasons written)))))
