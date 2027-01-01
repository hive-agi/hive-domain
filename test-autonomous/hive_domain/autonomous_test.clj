(ns hive-domain.autonomous-test
  "Every call here crosses the bridge's in-process wire channel, so an agent's
   JSON-shaped arguments are decoded as they are in production."
  (:require [autonomous.bridge.client :as client]
            [autonomous.bridge.local :as local]
            [autonomous.bridge.session :as session]
            [autonomous.core :as autonomous]
            [autonomous.decorator :as decorator]
            [autonomous.domain.answer :as answer]
            [autonomous.runtime.registry :as registry]
            [autonomous.specified-machine.contract :as contract]
            [autonomous.spi :as spi]
            [autonomous.specified-machine :as specified-machine]
            [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing use-fixtures]]
            [hive-domain.autonomous :as agentic]
            [hive-domain.autonomous.input :as input]
            [hive-domain.autonomous.machine :as machine]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.examples.bazaar :as bazaar]
            [hive-domain.examples.todo :as todo]
            [hive-domain.transition :as transition]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:dynamic *runtime* "The live runtime of the running test." nil)

(use-fixtures :each (fn [t]
                      (binding [*runtime* (registry/make-runtime)]
                        (registry/with-instance *runtime* t))))

;; -----------------------------------------------------------------------------
;; Fixtures
;; -----------------------------------------------------------------------------

(def list-spec
  "The three-state flow the public MachinePort contract describes."
  {:domain/id :todo/v1
   :domain/version "0.1.0"
   :types {:todo/state {:schema [:map {:closed true} [:status [:enum :empty :open :done]]]}
           :todo/add-input {:schema [:map {:closed true} [:title [:enum :ok :blank]]]}
           :todo/no-input {:schema [:map {:closed true}]}}
   :machines {:todo/list
              {:state :todo/state
               :initial {:status :empty}
               :state-domain [{:status :empty} {:status :open} {:status :done}]
               :terminal [:= [:get [:var :state] :status] :done]
               :commands {} :invariants [] :liveness []
               :transitions
               {:todo/add {:id :todo/add :state :todo/state :input :todo/add-input
                           :input-domain [{:title :ok} {:title :blank}]
                           :guard [:and [:= [:get [:var :state] :status] :empty]
                                   [:= [:get [:var :input] :title] :ok]]
                           :updates {:status :open}}
                :todo/finish {:id :todo/finish :state :todo/state :input :todo/no-input
                              :input-domain [{}]
                              :guard [:= [:get [:var :state] :status] :open]
                              :updates {:status :done}}}}}
   :laws {}
   :operations {}})

(defn area [shape] (if (contains? shape :side)
                     (* (:side shape) (:side shape))
                     (* (:width shape) (:height shape))))
(defn scale-square [square factor] (update square :side * factor))
(defn scale-rectangle [rectangle factor]
  (-> rectangle (update :width * factor) (update :height * factor)))
(defn double-it [n] (* 2 n))
(defn wrong-type [_] "three")
(defn wrong-value [n] n)

(def shapes
  "Operations of every signature shape: many methods, many arguments, an
   argument that is no object, and handlers that break their declaration."
  {:domain/id :shape/v1
   :domain/version "1.2.0"
   :types {:shape/square {:schema [:map {:closed true} [:side [:int {:min 0 :max 1000}]]]}
           :shape/rectangle {:schema [:map {:closed true}
                                      [:width [:int {:min 0 :max 1000}]]
                                      [:height [:int {:min 0 :max 1000}]]]}
           :shape/number {:schema [:int {:min 0 :max 1000000}]}}
   :machines {}
   :laws {:shape/doubled {:kind :relation
                          :params {:input :shape/number :output :shape/number}
                          :assert [:= [:var :output] [:+ [:var :input] [:var :input]]]
                          :targets #{:sample}}}
   :operations
   {:shape/area {:methods [{:signature [:shape/square] :output :shape/number
                            :handler `area :doc "The area of a shape."}
                           {:signature [:shape/rectangle] :output :shape/number :handler `area}]}
    :shape/scale {:doc "Scale a shape."
                  :methods [{:signature [:shape/square :shape/number] :output :shape/square
                             :handler `scale-square}
                            {:signature [:shape/rectangle :shape/number] :output :shape/rectangle
                             :handler `scale-rectangle}]}
    :shape/double {:input :shape/number :output :shape/number
                   :handler `double-it :law :shape/doubled}
    :shape/mistyped {:input :shape/number :output :shape/number :handler `wrong-type}
    :shape/unlawful {:input :shape/number :output :shape/number
                     :handler `wrong-value :law :shape/doubled}
    :shape/planned {:input :shape/number :output :shape/number}}})

(defn- agent-on
  "What an agent with `scopes` can do on `runtime`, over the wire channel."
  ([runtime] (agent-on runtime #{:read :write}))
  ([runtime scopes]
   (let [target {:target/kind :local :target/id "app"}
         ctx (client/context {:channel (local/channel target runtime) :target target})
         actor (session/attach (session/open-session "agent" {:actor "agent" :scopes scopes}) "local")]
     {:tools #(:tools (:ok (client/manifest ctx actor)))
      :call (fn ([tool] (client/call! ctx actor tool {}))
              ([tool args] (client/call! ctx actor tool args)))
      :read #(get-in (client/read-resource ctx actor %) [:ok :value])})))

(defn- live-agent [& more] (apply agent-on *runtime* more))

(defn- registered []
  (select-keys (registry/surface-value) [:app :tools :resources]))

(defn- start-error
  "The ex-data `start!` throws, and whether the registry stayed as it was."
  [opts]
  (let [before (registered)
        data (try (agentic/start! opts) nil
                  (catch clojure.lang.ExceptionInfo e (ex-data e)))]
    {:error (:error data) :data (:data data) :untouched? (= before (registered))}))

;; -----------------------------------------------------------------------------
;; Machines
;; -----------------------------------------------------------------------------

(defn- fresh-port []
  (let [state (atom {:status :empty})
        writes (atom 0)
        compiled (domain/compile-domain list-spec)]
    (add-watch state :writes (fn [_ _ before after] (when (not= before after) (swap! writes inc))))
    {:state state
     :writes writes
     :port (machine/port compiled :todo/list
                         {:transitions (machine/lower compiled :todo/list nil)
                          :store (agentic/atom-store state)
                          :reason (fn [id _state input]
                                    (cond (= :blank (:title input)) :todo/blank
                                          (= :todo/finish id) :todo/not-open))})}))

(deftest the-derived-port-satisfies-the-public-contract
  (contract/run-contract! fresh-port))

(deftest the-library-under-test-is-a-released-one
  (doseq [path ["autonomous/specified_machine.cljc" "autonomous/specified_machine/contract.clj"]]
    (is (= "jar" (some-> (io/resource path) .getProtocol)) path)))

(deftest one-call-makes-a-machine-operable
  (let [started (agentic/start! {:domain (todo/spec)})
        {:keys [call tools read]} (live-agent)]
    (testing "every transition is a tool, and the state has its own"
      (is (= 16 (count (:tools started))))
      (is (= (:tools started) (sort (map :name (tools)))))
      (is (= "todo" (get-in (registered) [:app :name]))))
    (testing "an enabled transition moves the state"
      (is (= 1 (get-in (call "todo_list-state") [:ok :state :next])))
      (is (= [:todo/add-1] (get-in (call "todo_list-state") [:ok :enabled])))
      (is (= :open (get-in (call "todo_add-1") [:ok :after :slot-1])))
      (is (= :open (:slot-1 @(get-in started [:state :todo/list])))))
    (testing "a disabled one says what is missing and what is possible"
      (let [{:keys [type message data]} (:error (call "todo_add-1"))]
        (is (= :hive-domain/guard-refused type))
        (is (= [[:= [:get [:var :state] :next] 1]] (:unmet data)))
        (is (= [:todo/add-2 :todo/complete-1 :todo/remove-open-1] (:enabled data)))
        (is (re-find #"enabled now: :todo/add-2" message))))
    (testing "evidence is not invented"
      (is (= :missing (:currency (read "machine://todo/list/evidence")))))))

(def till
  "The till of doc/tutorial.md, written by hand: no version, no operations, no
   commands and no liveness."
  {:domain/id :till/v1
   :types {:till/state [:map {:closed true}
                        [:to-pay [:int {:min -20 :max 20}]]
                        [:coupons [:int {:min 0 :max 1}]]]
           :till/nothing [:map {:closed true}]}
   :laws {:till/never-below-zero {:kind :invariant
                                  :params {:state :till/state}
                                  :assert [:>= [:get [:var :state] :to-pay] 0]}}
   :machines {:till/till
              {:state :till/state
               :initial {:to-pay 7 :coupons 1}
               :invariants [:till/never-below-zero]
               :terminal [:= [:get [:var :state] :coupons] 0]
               :transitions
               {:till/use-coupon {:id :till/use-coupon :state :till/state :input :till/nothing
                                  :input-domain [{}]
                                  :guard [:> [:get [:var :state] :coupons] 0]
                                  :updates {:to-pay [:max 0 [:- [:get [:var :state] :to-pay] 10]]
                                            :coupons [:- [:get [:var :state] :coupons] 1]}}}}}})

(deftest a-spec-written-by-hand-starts
  (testing "the till of the tutorial"
    (is (= ["till_till-state" "till_use-coupon"] (:tools (agentic/start! {:domain till}))))
    (is (= {:name "till" :description "Operate domain :till/v1." :version "0.1.0"} (:app (registered))))
    (is (= {:to-pay 0 :coupons 0} (get-in ((:call (live-agent)) "till_use-coupon") [:ok :after]))))
  (testing "without each key a spec may leave out"
    (doseq [[spec path] [[list-spec [:domain/version]] [list-spec [:laws]] [list-spec [:operations]]
                         [list-spec [:machines :todo/list :commands]]
                         [list-spec [:machines :todo/list :invariants]]
                         [list-spec [:machines :todo/list :liveness]]
                         [list-spec [:machines :todo/list :state-domain]]
                         [shapes [:domain/version]] [shapes [:machines]]]
            :let [without (if (next path) (update-in spec (pop path) dissoc (peek path)) (dissoc spec (peek path)))
                  offered #(let [started (agentic/start! {:domain %})]
                             (agentic/stop! started)
                             (:tools started))]]
      (testing path
        (is (not= spec without))
        (is (= (offered spec) (offered without)))))))

(deftest a-read-only-agent-sees-the-state-and-changes-nothing
  (agentic/start! {:domain (todo/spec)})
  (let [{:keys [call tools]} (live-agent #{:read})]
    (is (= ["todo_list-state"] (map :name (tools))))
    (is (answer/refused? (call "todo_add-1")))
    (is (= [:todo/add-1] (get-in (call "todo_list-state") [:ok :enabled])))))

(deftest what-an-agent-can-do-is-exactly-what-the-model-allows
  ;; Exhaustive over the finite domain: every declared state, every transition.
  (let [state (atom nil)
        compiled (domain/compile-domain (todo/spec))
        {:keys [transitions state-domain]} (get-in compiled [:machines :todo/list])
        _ (agentic/start! {:domain (todo/spec) :state {:todo/list state}})
        {:keys [call]} (live-agent)
        disagreements (for [before state-domain
                            [id declaration] transitions
                            :let [_ (reset! state before)
                                  expected (transition/step declaration before {})
                                  answered (call (str "todo_" (name id)))]
                            :when (not= [(or expected before) (some? expected)]
                                        [@state (answer/ok? answered)])]
                        {:before before :transition id :expected expected :answered answered})]
    (is (= 420 (* (count state-domain) (count transitions))))
    (is (empty? disagreements))))

(deftest the-state-may-live-inside-the-application-s-own-atom
  (let [db (atom {:user "ada" :todo {:list {:status :empty}}})
        started (agentic/start! {:domain list-spec
                                 :state {:todo/list (agentic/atom-store db [:todo :list])}})
        {:keys [call]} (live-agent)]
    (is (= {:status :open} (get-in (call "todo_add" {:title "ok"}) [:ok :after])))
    (is (= {:user "ada" :todo {:list {:status :open}}} @db))
    (is (= #{:todo/list} (set (keys (:state started)))))
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"a vector of keys" (agentic/atom-store db :todo)))))

(deftest concurrent-agents-take-a-transition-once
  (let [state (atom {:status :empty})
        _ (agentic/start! {:domain list-spec :state {:todo/list state}})
        answers (->> (range 16)
                     (mapv (fn [_] (future ((:call (live-agent)) "todo_add" {:title "ok"}))))
                     (mapv deref))]
    (is (= 1 (count (filter answer/ok? answers))))
    (is (= {:status :open} @state))))

(deftest a-refusal-names-each-kind-of-obstacle
  (let [state (atom {:status :empty})
        _ (agentic/start! {:domain list-spec :state {:todo/list state}})
        {:keys [call]} (live-agent)
        type-of #(get-in % [:error :type])]
    (is (= :invalid-args (type-of (call "todo_add" {:title "other"}))))
    (is (= [[:= [:get [:var :input] :title] :ok]]
           (get-in (call "todo_add" {:title "blank"}) [:error :data :unmet]))
        "only the conjunct that fails is named")
    (reset! state {:status :lost})
    (let [refused (call "todo_finish")]
      (is (= :hive-domain/undeclared-state (type-of refused)))
      (is (= [] (get-in refused [:error :data :enabled]))))
    (is (= {:status :lost} @state))))

(deftest a-conjunct-inside-a-conjunct-is-named-on-its-own
  (let [empty-list [:= [:get [:var :state] :status] :empty]
        titled [:= [:get [:var :input] :title] :ok]]
    (agentic/start! {:domain (assoc-in list-spec [:machines :todo/list :transitions :todo/add :guard]
                                       [:and empty-list [:and titled empty-list]])})
    (is (= [titled] (get-in ((:call (live-agent)) "todo_add" {:title "blank"}) [:error :data :unmet])))))

(deftest a-guard-that-is-not-true-never-lets-an-agent-through
  (doseq [guard [false nil [:literal nil]]]
    (testing (pr-str guard)
      (let [state (atom {:status :open})]
        (agentic/start! {:domain (update-in list-spec [:machines :todo/list] merge
                                            {:terminal [:not= [:get [:var :state] :status] :empty]
                                             :transitions (assoc-in (get-in list-spec [:machines :todo/list :transitions])
                                                                    [:todo/finish :guard] guard)})
                         :state {:todo/list state}})
        (let [{:keys [type data]} (:error ((:call (live-agent)) "todo_finish"))]
          (is (= :hive-domain/guard-refused type))
          (is (= [guard] (:unmet data)))
          (is (= [] (:enabled data)))
          (is (= {:status :open} @state)))))))

(deftest a-declared-guard-and-a-missing-one-read-differently
  (testing "a declared nil or false guard is read as written"
    (doseq [[guard description refusal]
            [[nil #"allowed when nil" #"its guard needs nil"]
             [false #"allowed when false" #"its guard needs false"]]]
      (testing (pr-str guard)
        (agentic/start! {:domain (update-in list-spec [:machines :todo/list] merge
                                            {:terminal [:not= [:get [:var :state] :status] :empty]
                                             :transitions (update (get-in list-spec [:machines :todo/list :transitions])
                                                                  :todo/finish assoc :guard guard)})
                         :state {:todo/list (atom {:status :open})}})
        (let [{:keys [call tools]} (live-agent)
              {:keys [type message data]} (:error (call "todo_finish"))]
          (is (re-find description (:description (first (filter #(= "todo_finish" (:name %)) (tools))))))
          (is (= :hive-domain/guard-refused type))
          (is (re-find refusal message))
          (is (= [] (:enabled data)))))))
  (testing "no declared guard at all: the schema forbids it, so the port below start! is read directly"
    ;; TransitionDef requires :guard, so a DomainSpec cannot declare a transition
    ;; without one, and start! refuses such a spec before any guard is read. The
    ;; port still has to say so when a declaration carries no guard.
    (let [compiled (domain/compile-domain list-spec)
          declaration (dissoc (get-in compiled [:machines :todo/list :transitions :todo/finish]) :guard)
          spec (assoc-in compiled [:machines :todo/list :transitions :todo/finish] declaration)
          port (machine/port spec :todo/list
                            {:transitions (machine/lower spec :todo/list nil)
                             :store (agentic/atom-store (atom {:status :open}))})
          description (get-in (specified-machine/-description port) [:operations :todo/finish :description])
          {:keys [type message data]} (:error (specified-machine/-model-step port :todo/finish {:status :open} {}))]
      (is (re-find #"never allowed, because it declares no guard" description))
      (is (= :hive-domain/guard-refused type))
      (is (re-find #"it declares no guard, so it is never enabled" message))
      (is (= [] (:enabled data))))))

(def picks
  "Machine :pick/m reads `:xs` at `:i`. State `{:xs [0] :i 1 :v 1}` is declared
   and has nothing there; no declared step reaches it from `:initial`, so the
   domain compiles."
  {:domain/id :pick/v1
   :domain/version "0.1.0"
   :types {:pick/state {:schema [:map {:closed true}
                                 [:xs [:vector {:min 1 :max 2} [:int {:min 0 :max 1}]]]
                                 [:i [:int {:min 0 :max 1}]]
                                 [:v [:int {:min 0 :max 1}]]]}
           :pick/no-input {:schema [:map {:closed true}]}}
   :machines {:pick/m
              {:state :pick/state
               :initial {:xs [0] :i 0 :v 1}
               :state-domain [{:xs [0] :i 0 :v 1} {:xs [0] :i 0 :v 0} {:xs [0] :i 1 :v 1}]
               :terminal [:= [:get [:var :state] :v] 0]
               :commands {} :invariants [] :liveness []
               :transitions
               {:pick/take {:id :pick/take :state :pick/state :input :pick/no-input
                            :input-domain [{}]
                            :guard [:= [:get [:var :state] :v] 1]
                            :updates {:v [:nth [:get [:var :state] :xs] [:get [:var :state] :i]]}}}}}
   :laws {}
   :operations {}})

(deftest an-update-without-a-value-never-reaches-the-state
  (let [stuck {:xs [0] :i 1 :v 1}
        state (atom stuck)
        _ (agentic/start! {:domain picks :state {:pick/m state}})
        {:keys [call]} (live-agent)
        {:keys [type message data]} (:error (call "pick_take"))]
    (is (= :hive-domain/update-faulted type))
    (is (= [:v] (keys (:faults data))))
    (is (re-find #"no value to its update of :v" message))
    (is (= stuck @state))
    (reset! state {:xs [0] :i 0 :v 1})
    (is (= {:xs [0] :i 0 :v 0} (get-in (call "pick_take") [:ok :after])))))

(deftest a-guard-that-reads-what-is-not-there-says-so
  (let [guard [:= [:nth [:get [:var :state] :xs] [:get [:var :state] :i]] 0]
        spec (assoc-in picks [:machines :pick/m :transitions :pick/take]
                       {:id :pick/take :state :pick/state :input :pick/no-input
                        :input-domain [{}] :guard [:and guard [:= [:get [:var :state] :v] 1]]
                        :updates {:v 0}})
        _ (agentic/start! {:domain spec :state {:pick/m (atom {:xs [0] :i 1 :v 1})}})
        {:keys [type message data]} (:error ((:call (live-agent)) "pick_take"))]
    (is (= :hive-domain/guard-refused type))
    (is (= [guard] (:unmet data) (map :conjunct (:faults data))))
    (is (re-find #"gives no value to" message))))

(deftest a-conjunct-the-guard-never-reached-is-not-asked
  (let [n [:get [:var :state] :n]
        spec {:domain/id :count/v1
              :domain/version "0.1.0"
              :types {:count/state {:schema [:map {:closed true} [:n [:maybe [:int {:min 0 :max 1}]]]]}
                      :count/no-input {:schema [:map {:closed true}]}}
              :machines {:count/m
                         {:state :count/state
                          :initial {:n 0}
                          :state-domain [{:n nil} {:n 0} {:n 1}]
                          :terminal [:= n 1]
                          :commands {} :invariants [] :liveness []
                          :transitions
                          {:count/up {:id :count/up :state :count/state :input :count/no-input
                                      :input-domain [{}]
                                      :guard [:and [:not= n nil] [:< n 1]]
                                      :updates {:n [:+ n 1]}}}}}
              :laws {}
              :operations {}}
        state (atom {:n nil})
        _ (agentic/start! {:domain spec :state {:count/m state}})
        {:keys [call]} (live-agent)
        {:keys [type data]} (:error (call "count_up"))]
    (is (= :hive-domain/guard-refused type))
    (is (= [[:not= n nil]] (:unmet data)) "`[:< nil 1]` throws, and the guard stops before it")
    (is (not (contains? data :faults)))
    (reset! state {:n 1})
    (is (= [[:< n 1]] (get-in (call "count_up") [:error :data :unmet])))
    (reset! state {:n 0})
    (is (= {:n 1} (get-in (call "count_up") [:ok :after])))))

(deftest an-input-outside-the-declared-values-is-refused-with-the-declared-ones
  (let [narrow (assoc-in list-spec [:machines :todo/list :transitions :todo/add :input-domain]
                         [{:title :ok}])
        _ (agentic/start! {:domain narrow})
        {:keys [call tools]} (live-agent)
        schema (:input-schema (first (filter #(= "todo_add" (:name %)) (tools))))]
    (is (= [{:title "ok"}] (map #(update % :title name) (:examples schema))))
    (let [{:keys [type data]} (:error (call "todo_add" {:title "blank"}))]
      (is (= :hive-domain/undeclared-input type))
      (is (= [{:title :ok}] (:accepts data))))))

(deftest an-input-that-is-no-object-travels-under-input
  (let [spec (-> list-spec
                 (assoc-in [:types :todo/add-input :schema] [:enum :ok :blank])
                 (assoc-in [:machines :todo/list :transitions :todo/add :input-domain] [:ok :blank])
                 (assoc-in [:machines :todo/list :transitions :todo/add :guard]
                           [:and [:= [:get [:var :state] :status] :empty] [:= [:var :input] :ok]]))
        _ (agentic/start! {:domain spec})
        {:keys [call]} (live-agent)]
    (is (= :hive-domain/guard-refused (get-in (call "todo_add" {:input "blank"}) [:error :type])))
    (is (= {:status :open} (get-in (call "todo_add" {:input "ok"}) [:ok :after])))))

(deftest an-agent-cannot-say-who-it-is
  ;; The open type lets every extra key through validation, so what refuses here
  ;; is the protocol, and for a string key the declared inputs.
  (let [state (atom {:status :empty})
        _ (agentic/start! {:domain (assoc-in list-spec [:types :todo/add-input :schema]
                                             [:map [:title [:enum :ok :blank]]])
                           :state {:todo/list state}})
        {:keys [call]} (live-agent)
        type-with #(get-in (call "todo_add" (merge {:title "ok"} %)) [:error :type])]
    (is (= :specified-machine/forged-actor (type-with {:actor {:principal "admin"}})))
    (is (= :specified-machine/forged-actor (type-with {:machine/actor "admin"})))
    (is (= :hive-domain/undeclared-input (type-with {"machine/actor" "admin"})))
    (is (= {:status :empty} @state))
    (is (answer/ok? (call "todo_add" {:title "ok"})))))

(deftest a-transition-that-asks-the-agent-who-it-is-is-refused-at-the-start
  (let [asking (fn [schema & inputs]
                 (-> list-spec
                     (assoc-in [:types :todo/add-input :schema] schema)
                     (assoc-in [:machines :todo/list :transitions :todo/add :input-domain] (vec inputs))))
        title [:title [:enum :ok]]
        named [:map {:closed true} title [:actor [:enum :ada]]]
        refused {:error :hive-domain/reserved-input :data {:transitions [:todo/add]} :untouched? true}]
    (doseq [[why spec]
            {"a field" (asking named {:title :ok :actor :ada})
             "an optional field" (asking [:map {:closed true} title [:actor {:optional true} [:enum :ada]]]
                                         {:title :ok} {:title :ok :actor :ada})
             "one of several shapes" (asking [:or [:map {:closed true} title] named]
                                             {:title :ok} {:title :ok :actor :ada})
             "only a declared value of an open map" (asking [:map title]
                                                            {:title :ok} {:title :ok :actor :ada})}]
      (testing why
        (is (= refused (start-error {:domain spec})))
        (let [started (agentic/start! {:domain spec :transitions [:todo/finish]})]
          (is (= ["todo_finish" "todo_list-state"] (:tools started))
              "the others can be offered without it")
          (agentic/stop! started))))))

(deftest a-transition-is-never-called-read-only
  (doseq [change [{:read-only? true}
                  {:read-only? true :scopes [:write]}
                  {:read-only? true :description "Add." :annotations {:readOnlyHint false}}]]
    (testing change
      (let [thrown (try (agentic/start! {:domain list-spec :tools {:todo/add change}}) nil
                        (catch clojure.lang.ExceptionInfo e e))]
        (is (= {:error :hive-domain/invalid-options :data {:read-only [:todo/add]}} (ex-data thrown)))
        (is (= ":tools calls [:todo/add] read-only, but a transition writes" (some-> thrown ex-message)))
        (is (empty? (:tools (registered)))))))
  (testing "saying that it writes is no contradiction"
    (is (= ["todo_add" "todo_finish" "todo_list-state"]
           (:tools (agentic/start! {:domain list-spec :tools {:todo/add {:read-only? false}}}))))))

(deftest evidence-speaks-only-when-it-is-current-and-honest
  (let [spec (todo/spec)
        bundle (evidence/bundle (domain/compile-domain spec) {})
        law (first (keys (:laws bundle)))
        read-with (fn [b]
                    (agentic/start! {:domain spec :bundle b})
                    ((:read (live-agent)) "machine://todo/list/evidence"))]
    (let [current (read-with bundle)]
      (is (= :current (:currency current)))
      (is (= (:spec-hash bundle) (:digest current)))
      (is (= :unproven (get-in current [:assurance :todo/add-1 :reached]))))
    (is (= :current (:currency (read-with (constantly bundle)))) "a function is asked at read time")
    (doseq [[why dishonest] {"another spec" (assoc bundle :spec-hash "0")
                             "a claim without its certificate" (assoc-in bundle [:laws law :status] :proven)
                             "a declaration the spec does not have"
                             (assoc-in bundle [:laws :todo/forged] {:status :unproven :kind :invariant})
                             "a declaration of another kind"
                             (assoc-in bundle [:laws law :kind] :invariant)
                             "an expectation the domain does not declare"
                             (let [[id _] (first (get-in bundle [:machines :todo/list :invariants]))]
                               (assoc-in bundle [:machines :todo/list :invariants id :expected]
                                         {:reason "known"}))}]
      (testing why
        (let [answered (read-with dishonest)]
          (is (= :stale (:currency answered)))
          (is (nil? (:assurance answered))))))))

;; -----------------------------------------------------------------------------
;; Operations
;; -----------------------------------------------------------------------------

(deftest an-operation-takes-its-one-object-as-it-is
  (is (= [] (:tools (agentic/start! {:domain bazaar/spec})))
      "a machine without declared transitions offers nothing, and one commands the operation")
  (let [started (agentic/start! {:domain bazaar/spec :operations [:bazaar/apply-payment]})
        {:keys [call]} (live-agent)
        parcela {:bazaar.parcela/due-cents 100 :bazaar.parcela/paid-cents 0
                 :bazaar.parcela/status "pendente"}]
    (is (= ["bazaar_apply-payment"] (:tools started)))
    (is (= {:bazaar.parcela/due-cents 100 :bazaar.parcela/paid-cents 40
            :bazaar.parcela/status :parcialmente-pago}
           (:ok (call "bazaar_apply-payment" {:bazaar.payment/parcela parcela
                                              :bazaar.payment/amount-cents 40}))))
    (is (= :invalid-args
           (get-in (call "bazaar_apply-payment" {:bazaar.payment/parcela parcela
                                                 :bazaar.payment/amount-cents 0})
                   [:error :type])))))

(deftest operations-dispatch-on-the-types-of-all-their-arguments
  (agentic/start! {:domain shapes})
  (let [{:keys [call tools]} (live-agent)]
    (testing "an operation without a handler is no tool"
      (is (= ["shape_area" "shape_double" "shape_mistyped" "shape_scale" "shape_unlawful"]
             (sort (map :name (tools))))))
    (is (= 9 (:ok (call "shape_area" {:input {:side 3}}))))
    (is (= 6 (:ok (call "shape_area" {:input {:width 2 :height 3}}))))
    (is (= {:side 6} (:ok (call "shape_scale" {:arg0 {:side 3} :arg1 2}))))
    (is (= {:width 4 :height 6} (:ok (call "shape_scale" {:arg0 {:width 2 :height 3} :arg1 2}))))
    (is (= :invalid-args (get-in (call "shape_scale" {:arg0 {:side 3}}) [:error :type])))
    (is (= 14 (:ok (call "shape_double" {:input 7}))))))

(deftest arguments-no-method-takes-together-are-refused
  ;; Each argument is one some method accepts, so only dispatch can tell.
  (let [spec (assoc-in shapes [:operations :shape/scale :methods 1 :signature]
                       [:shape/rectangle :shape/square])]
    (agentic/start! {:domain spec :operations [:shape/scale]})
    (is (= :hive-domain/no-method
           (get-in ((:call (live-agent)) "shape_scale" {:arg0 {:side 3} :arg1 {:side 2}})
                   [:error :type])))))

(defn pay [{:keys [actor cents]}] (if (= "admin" actor) cents 0))
(defn pay-times [factor order] (* factor (pay order)))

(deftest an-operation-that-asks-the-agent-who-it-is-is-refused-at-the-start
  (let [cents [:cents [:int {:min 0 :max 1000}]]
        order [:map {:closed true} [:actor :string] cents]
        method (fn [signature handler] {:signature signature :output :shape/number :handler handler})
        one {:input :shape/order :output :shape/number :handler `pay}
        paying (fn [input operation]
                 (-> shapes
                     (update :types merge {:shape/order {:schema input}
                                           :shape/who {:schema [:map {:closed true} [:actor :string]]}
                                           :shape/who-open {:schema [:map [:actor :string]]}
                                           :shape/who-ref {:schema [:ref :shape/who]}})
                     (assoc-in [:operations :shape/pay] operation)))
        refused {:error :hive-domain/reserved-input :data {:operations [:shape/pay]} :untouched? true}]
    (doseq [[why spec]
            {"a field" (paying order one)
             "an optional field" (paying [:map {:closed true} [:actor {:optional true} :string] cents] one)
             "the qualified name" (paying [:map {:closed true} [:machine/actor :string] cents] one)
             "a string key" (paying [:map {:closed true} ["actor" :string] cents] one)
             "one of several shapes" (paying [:or [:map {:closed true} cents] order] one)
             "the second of two arguments" (paying order {:methods [(method [:shape/number :shape/order] `pay-times)]})
             "the second of two methods" (paying order {:methods [(method [:shape/square] `area)
                                                                  (method [:shape/order] `pay)]})
             "a ref in :or" (paying [:or [:ref :shape/who] :shape/square] one)
             "a ref in :and" (paying [:and [:ref :shape/who-open] [:map cents]] one)
             "a ref in :maybe" (paying [:maybe [:ref :shape/who]] one)
             "a ref in :orn" (paying [:orn [:who [:ref :shape/who]] [:square :shape/square]] one)
             "a type that is a ref, in :or" (paying [:or :shape/who-ref :shape/square] one)}]
      (testing why
        (is (= refused (start-error {:domain spec})))
        (is (= refused (start-error {:domain spec :operations [:shape/pay]})))
        (let [started (agentic/start! {:domain spec :operations [:shape/area]})]
          (is (= ["shape_area"] (:tools started)) "the others can be offered without it")
          (agentic/stop! started))))
    (doseq [[why input]
            {"a field of another name" [:map {:closed true} [:customer :string] cents]
             "a field deeper inside" [:map {:closed true} [:film [:map {:closed true} [:actor :string]]] cents]
             "a field deeper inside, behind a ref" [:map {:closed true} [:film [:ref :shape/who]] cents]}]
      (testing (str why " is the domain's business")
        (is (= ["shape_pay"] (:tools (agentic/start! {:domain (paying input one) :operations [:shape/pay]}))))))))

(deftest the-search-for-the-caller-ends-in-a-type-that-refers-to-itself
  ;; Asked directly: compiling a domain with such a type overflows the stack.
  (doseq [[expected field] {true :actor, false :label}]
    (testing field
      (let [tree (m/schema [:schema {:registry {::tree [:map [field :string]
                                                        [:kids [:vector [:ref ::tree]]]]}}
                            [:or [:ref ::tree] [:map [:none :boolean]]]])
            answer (future (input/names-caller? {:shape/tree {:malli {:schema tree}}} [[:shape/tree]]))]
        (is (= expected (deref answer 10000 ::endless)))
        (future-cancel answer)))))

(deftest an-operation-a-machine-commands-is-offered-only-by-name
  ;; No guard of the machine stands before an operation tool.
  (let [spec (-> (merge-with into list-spec (select-keys shapes [:types :laws :operations]))
                 (assoc-in [:machines :todo/list :commands]
                           {:measure {:input :shape/square :operation :shape/area}}))
        offered #(set (:tools (agentic/start! (assoc % :domain spec))))]
    (testing "by default"
      (is (= #{"shape_double" "shape_mistyped" "shape_scale" "shape_unlawful"
               "todo_add" "todo_finish" "todo_list-state"}
             (offered {})))
      (is (not (contains? (offered {:transitions [:todo/add]}) "shape_area"))))
    (testing "the host that names it offers it"
      (is (= #{"shape_area" "todo_finish" "todo_list-state"}
             (offered {:operations [:shape/area] :transitions [:todo/finish]})))
      (is (= 9 (:ok ((:call (live-agent)) "shape_area" {:input {:side 3}})))))))

(defn add-up [& ns] (apply + ns))

(deftest no-argument-is-dropped
  ;; The methods take one argument or three, so the second can be left out.
  (let [method (fn [n] {:signature (vec (repeat n :shape/number)) :output :shape/number :handler `add-up})]
    (agentic/start! {:domain (assoc shapes :operations {:shape/add {:methods [(method 1) (method 3)]}})})
    (let [{:keys [call]} (live-agent)]
      (is (= 1 (:ok (call "shape_add" {:arg0 1}))))
      (is (= 6 (:ok (call "shape_add" {:arg0 1 :arg1 2 :arg2 3}))))
      (is (= :hive-domain/no-method (get-in (call "shape_add" {:arg0 1 :arg2 3}) [:error :type]))))))

(deftest a-result-is-held-to-the-declared-type-and-law
  (agentic/start! {:domain shapes})
  (let [{:keys [call]} (live-agent)]
    (is (= :hive-domain/output-mismatch (get-in (call "shape_mistyped" {:input 3}) [:error :type])))
    (let [{:keys [type data]} (:error (call "shape_unlawful" {:input 3}))]
      (is (= :hive-domain/law-violated type))
      (is (= :shape/doubled (:law data))))))

(defn later [n] (future n))
(defn later-text [_] (future "three"))
(defn later-failure [_] (future (throw (ex-info "no answer" {}))))

(deftest a-result-that-comes-later-is-held-to-them-too
  (let [operation (fn [output handler] {:input :shape/number :output output :handler handler})]
    (agentic/start!
     {:domain (-> shapes
                  (assoc-in [:types :shape/anything] {:schema :any})
                  (assoc-in [:laws :shape/not-three]
                            {:kind :relation
                             :params {:input :shape/number :output :shape/anything}
                             :assert [:not= [:var :output] 3]
                             :targets #{:sample}})
                  (assoc :operations
                         {:shape/later (assoc (operation :shape/anything `later) :law :shape/not-three)
                          :shape/later-number (operation :shape/number `later)
                          :shape/later-text (operation :shape/number `later-text)
                          :shape/later-failure (operation :shape/number `later-failure)}))})
    (let [{:keys [call]} (live-agent)
          type-of #(get-in (call % {:input 3}) [:error :type])]
      (is (= 4 (:ok (call "shape_later" {:input 4}))))
      (is (= :hive-domain/law-violated (type-of "shape_later")))
      (is (= 3 (:ok (call "shape_later-number" {:input 3}))))
      (is (= :hive-domain/output-mismatch (type-of "shape_later-text")))
      (is (= :tool-threw (type-of "shape_later-failure"))))))

;; -----------------------------------------------------------------------------
;; Options
;; -----------------------------------------------------------------------------

(deftest the-application-chooses-and-describes-what-it-offers
  (agentic/start! {:domain (merge-with into list-spec (select-keys shapes [:types :laws :operations]))
                   :app {:name "studio"}
                   :transitions [:todo/finish]
                   :operations [:shape/area]
                   :tools {:shape/area {:description "Measure." :read-only? true}
                           :todo/finish {:description "Close the list."}}})
  (let [by-name (into {} (map (juxt :name identity)) ((:tools (live-agent))))]
    (is (= #{"shape_area" "todo_finish" "todo_list-state"} (set (keys by-name))))
    (is (= "Measure." (get-in by-name ["shape_area" :description])))
    (is (= "Close the list." (get-in by-name ["todo_finish" :description])))
    (is (= {:name "studio" :description "Operate domain :todo/v1." :version "0.1.0"}
           (:app (registered))))
    (is (= #{"shape_area" "todo_list-state"} (set (map :name ((:tools (live-agent #{:read})))))))))

(deftest a-refused-start-registers-nothing
  (autonomous/set-app-info! {:name "host"})
  (autonomous/reg-tool :host/ping {:description "Ping." :handler (fn [_ _] :pong)})
  (doseq [[error opts]
          {:hive-domain/invalid-options    {:domain list-spec :stat {}}
           :hive-domain/unknown-id         {:domain list-spec :transitions [:todo/nope]}
           :hive-domain/unresolved-handler {:domain (assoc-in shapes [:operations :shape/double :handler]
                                                              'no.such.namespace/f)}
           :hive-domain/invalid-domain     {:domain (assoc-in list-spec [:machines :todo/list :state]
                                                              :todo/missing)}}]
    (testing error
      (is (= {:error error :untouched? true} (dissoc (start-error opts) :data)))))
  (testing "each kind of unknown id is named with its option"
    (is (= [[:state :todo/other]]
           (get-in (start-error {:domain list-spec :state {:todo/other (atom {})}}) [:data :unknown])))
    (is (= [[:operations :shape/planned]]
           (get-in (start-error {:domain shapes :operations [:shape/planned]}) [:data :unknown])))
    (is (= [:shape/nope]
           (get-in (start-error {:domain shapes :tools {:shape/nope {:title "x"}}}) [:data :unknown]))))
  (testing "a name another tool holds"
    (is (= {:error :name-clash :untouched? true}
           (dissoc (start-error {:domain shapes :tools {:shape/area {:name "host_ping"}}}) :data)))))

(deftest a-handler-without-a-namespace-does-not-resolve
  (is (= {:error :hive-domain/unresolved-handler :data {:operation :shape/double :handlers ['f]} :untouched? true}
         (start-error {:domain (assoc-in shapes [:operations :shape/double :handler] 'f)}))))

(defn- offered-now
  "What agents are offered, handlers included. `:decode` and `:explain` are
   compiled anew by each registration, so no two are equal."
  []
  (update (registered) :tools update-vals #(dissoc % :decode :explain)))

(defn- throws-and-leaves-all
  "True when `(start! opts)` throws and agents are offered what they were."
  [opts]
  (let [before (offered-now)]
    (and (try (agentic/start! opts) false (catch Exception _ true))
         (= before (offered-now)))))

(def ^:private no-token
  "Options of a bridge that `start!` cannot dial: it throws once all is offered."
  {:url "ws://127.0.0.1:1/autonomous/ws" :token nil})

(deftest a-start-that-fails-late-is-taken-back
  (testing "a bridge without a token"
    (is (throws-and-leaves-all {:domain list-spec :bridge no-token})))
  (testing "over an earlier start, whose tools and state agents keep"
    (let [state (atom {:status :empty})]
      (agentic/start! {:domain list-spec :state {:todo/list state}})
      (is (throws-and-leaves-all {:domain list-spec :transitions [:todo/finish] :app {:name "other"}
                                  :bridge no-token}))
      (is (answer/ok? ((:call (live-agent)) "todo_add" {:title "ok"})))
      (is (= {:status :open} @state))))
  (testing "a decorator of the host that refuses one of the tools"
    (autonomous/decorate! (fn [s] (if (get-in s [:tools "shape_unlawful"]) (dissoc s :tools) s)))
    (is (throws-and-leaves-all {:domain shapes}))))

(deftest starting-a-domain-again-replaces-its-earlier-start
  (let [[old new] (repeatedly #(atom {:status :open}))
        earlier (agentic/start! {:domain list-spec :state {:todo/list old}})
        later (agentic/start! {:domain list-spec :state {:todo/list new} :transitions [:todo/finish]})
        {:keys [call tools]} (live-agent)]
    (is (= ["todo_finish" "todo_list-state"] (sort (map :name (tools))) (:tools later))
        "what the later options leave out is gone")
    (is (answer/ok? (call "todo_finish")))
    (is (= [:open :done] (map (comp :status deref) [old new])))
    (testing "stopping the earlier start leaves the later one alone"
      (agentic/stop! earlier)
      (is (= (:tools later) (sort (keys (:tools (registered))))))
      (is (= (:resources later) (keys (:resources (registered))))))
    (agentic/stop! later)
    (is (= [{} {}] (map (registered) [:tools :resources])))))

(deftest a-restart-never-takes-away-what-both-starts-offer
  (agentic/start! {:domain list-spec})
  (let [seen (atom [])]
    (autonomous/decorate! (fn [s] (swap! seen conj (set (keys (:tools s)))) s))
    (reset! seen [])
    (testing "a good start"
      (agentic/start! {:domain list-spec})
      (is (= [#{"todo_add" "todo_finish" "todo_list-state"}] (distinct @seen))))
    (testing "one that is taken back"
      (reset! seen [])
      (is (throws-and-leaves-all {:domain list-spec :bridge no-token}))
      (is (= [#{"todo_add" "todo_finish" "todo_list-state"}] (distinct @seen))))))

(deftest a-decorator-of-the-host-may-rest-on-a-tool
  (agentic/start! {:domain list-spec})
  (autonomous/decorate! (fn [s] (update-in s [:tools "todo_finish"] assoc :title "Finish")))
  (testing "a start that fails leaves every tool"
    (is (throws-and-leaves-all {:domain list-spec :bridge no-token})))
  (testing "a start without that tool is refused and leaves every tool"
    (is (throws-and-leaves-all {:domain list-spec :transitions [:todo/add]})))
  (testing "a start with it is none of the decorator's business"
    (is (= ["todo_add" "todo_finish" "todo_list-state"] (:tools (agentic/start! {:domain list-spec}))))))

(deftest a-later-start-may-give-a-name-to-another-tool
  (let [named (fn [add finish] {:domain list-spec
                                :tools {:todo/add {:name add} :todo/finish {:name finish}}})
        ids #(update-vals (:tools (registered)) :id)]
    (agentic/start! (named "one" "two"))
    (is (throws-and-leaves-all (assoc (named "two" "one") :bridge no-token)))
    (is (= {"one" :todo/add "two" :todo/finish} (dissoc (ids) "todo_list-state")))
    (agentic/start! (named "two" "one"))
    (is (= {"two" :todo/add "one" :todo/finish} (dissoc (ids) "todo_list-state")))))

(defn- at-once
  "What each of `fs` answers, all of them called at the same moment."
  [& fs]
  (let [go (promise)
        running (mapv (fn [f] (future @go (f))) fs)]
    (deliver go true)
    (mapv deref running)))

(deftest starts-at-the-same-moment-take-turns
  (dotimes [_ 100]
    (testing "two good ones: the last holds every tool, and both stops leave none"
      (let [states (repeatedly 2 #(atom {:status :empty}))
            started (apply at-once (map (fn [state] #(agentic/start! {:domain list-spec :state {:todo/list state}}))
                                        states))]
        ((:call (live-agent)) "todo_add" {:title "ok"})
        ((:call (live-agent)) "todo_finish")
        (is (= #{:empty :done} (into #{} (map (comp :status deref)) states)))
        (run! agentic/stop! started)
        (is (= {} (:tools (registered))))))
    (testing "a good one beside one that fails"
      (let [[started failed] (at-once #(agentic/start! {:domain list-spec})
                                      #(start-error {:domain list-spec :bridge no-token}))]
        (is (some? failed))
        (is (= (:tools started) (sort (keys (:tools (registered))))))
        (agentic/stop! started)
        (is (= {} (:tools (registered))))))))

(deftest a-stop-waits-for-its-turn
  (let [started (agentic/start! {:domain list-spec})
        stopping (locking @#'agentic/one-at-a-time
                   (let [stopping (future (agentic/stop! started))]
                     (is (= ::waits (deref stopping 300 ::waits)))
                     (is (= (:tools started) (sort (keys (:tools (registered))))))
                     stopping))]
    @stopping
    (is (= {} (:tools (registered))))))

(deftest a-decorator-may-rename-what-a-start-offers
  (autonomous/decorate! (decorator/prefix-names "app_"))
  (let [earlier (agentic/start! {:domain list-spec})
        later (agentic/start! {:domain list-spec :transitions [:todo/finish]})
        offered #(sort (keys (:tools (registered))))]
    (is (= ["app_todo_finish" "app_todo_list-state"] (offered)))
    (agentic/stop! earlier)
    (is (= ["app_todo_finish" "app_todo_list-state"] (offered)))
    (agentic/stop! later)
    (is (= [] (offered)))))

(deftest a-decorator-that-drops-metadata-allows-a-start-only-after-a-stop
  (autonomous/decorate! (fn [s] (update s :tools update-vals #(with-meta % nil))))
  (let [started (agentic/start! {:domain list-spec})]
    (is (= {:error :hive-domain/already-registered :untouched? true}
           (dissoc (start-error {:domain list-spec}) :data)))
    (agentic/stop! started)
    (is (= {} (:tools (registered))))
    (is (= (:tools started) (:tools (agentic/start! {:domain list-spec}))))))

(deftest what-the-application-registered-itself-is-never-replaced
  (testing "a tool of the same id"
    (autonomous/reg-tool :todo/add {:description "Mine." :handler (fn [_ _] :mine)})
    (is (= {:error :hive-domain/already-registered :data {:taken [[:tool :todo/add]]} :untouched? true}
           (start-error {:domain list-spec})))
    (autonomous/unreg-tool :todo/add))
  (testing "a resource at the same URI"
    (autonomous/reg-resource "machine://todo/list/evidence" {:read (fn [_] :mine)})
    (is (= {:error :hive-domain/already-registered
            :data {:taken [[:resource "machine://todo/list/evidence"]]} :untouched? true}
           (start-error {:domain list-spec})))
    (autonomous/unreg-resource "machine://todo/list/evidence"))
  (testing "a tool of another domain"
    (agentic/start! {:domain list-spec})
    (is (= :hive-domain/already-registered
           (:error (start-error {:domain (assoc list-spec :domain/id :other/v1)}))))))

(deftest domains-share-one-application-and-leave-it-as-they-found-it
  (autonomous/set-app-info! {:name "host"})
  (autonomous/reg-tool :host/ping {:description "Ping." :handler (fn [_ _] :pong)})
  (let [before (registered)
        lists (agentic/start! {:domain list-spec})
        shapes (agentic/start! {:domain shapes})]
    (is (= "host" (get-in (registered) [:app :name])) "a named application keeps its name")
    (is (= (+ 1 (count (:tools lists)) (count (:tools shapes))) (count (:tools (registered)))))
    (agentic/stop! lists)
    (is (= (set (cons "host_ping" (:tools shapes))) (set (keys (:tools (registered))))))
    (agentic/stop! shapes)
    (is (= before (registered)))))

(deftest a-host-can-mount-the-surface-itself
  (let [derived (spi/derive-surface :hive-domain/source {:domain list-spec} {:app {:name "mounted"}})
        {:keys [call tools]} (agent-on (registry/make-runtime (:ok derived)))]
    (is (= "mounted" (get-in derived [:ok :app :name])))
    (is (= ["todo_add" "todo_finish" "todo_list-state"] (sort (map :name (tools)))))
    (is (= {:status :open} (get-in (call "todo_add" {:title "ok"}) [:ok :after])))
    (is (empty? (:tools (registered))) "nothing reaches the live registry")
    (is (= :hive-domain/invalid-options
           (get-in (spi/derive-surface :hive-domain/source {} {}) [:error :type])))))
