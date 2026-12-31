(ns hive-domain.autonomous-ownership-test
  "A stop and a restart take only what their start still owns: never a tool or a
   resource that the application registered since, under a freed id, name or URI
   or over one that the start offers."
  (:require [autonomous.core :as autonomous]
            [autonomous.decorator :as decorator]
            [autonomous.runtime.registry :as registry]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.autonomous :as agentic]
            [hive-domain.autonomous-test :refer [list-spec shapes]]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private spec
  "A domain with a machine and operations, so that a restart can leave out the
   machine with its evidence resource."
  (merge-with into list-spec (select-keys shapes [:types :laws :operations])))

(def ^:private evidence "machine://todo/list/evidence")

(defn- mine!
  "Register a tool and a resource of the application."
  [id tool-name]
  (autonomous/reg-tool id {:name tool-name :description "Mine." :handler (fn [_ _] :mine)})
  (autonomous/reg-resource evidence {:description "Mine." :read (fn [_] :mine)}))

(defn- offered
  "What agents are offered now: tool name or URI -> whether it is the
   application's."
  []
  (let [{:keys [tools resources]} (registry/surface-value)]
    (update-vals (merge tools resources) #(= "Mine." (:description %)))))

(def ^:private decorators
  "Label -> what the host does to the surface agents see."
  {:none identity
   :drops-metadata (fn [s] (update s :tools update-vals #(with-meta % nil)))
   :drops-own-keys (fn [s] (update s :tools update-vals #(dissoc % :hive-domain.autonomous.ownership/owner)))})

(defn- each-way
  "Call `(f id)` with the application taking the id of a tool, and its name
   alone, on a new runtime under each of `decorators`."
  [f]
  (doseq [[label decorator] decorators
          id [:todo/add :mine/add]]
    (testing (str "decorator " label ", the application registers " id)
      (registry/with-instance (registry/make-runtime)
        #(do (autonomous/decorate! decorator) (f id))))))

(deftest a-stop-spares-what-the-application-registered-since-the-restart
  (doseq [id [:todo/add :mine/add]]
    (testing id
      (registry/with-instance (registry/make-runtime)
        #(let [earlier (agentic/start! {:domain spec :operations [:shape/area]})
               later (agentic/start! {:domain spec :operations [:shape/area] :transitions []})]
           (is (= {"shape_area" false} (offered)))
           (mine! id "todo_add")
           (agentic/stop! earlier)
           (is (= {"shape_area" false "todo_add" true evidence true} (offered)))
           (agentic/stop! later)
           (is (= {"todo_add" true evidence true} (offered))))))))

(deftest a-second-stop-changes-nothing
  (each-way
   (fn [id]
     (let [started (agentic/start! {:domain spec})]
       (agentic/stop! started)
       (is (= {} (offered)) "the first takes all")
       (mine! id "todo_add")
       (agentic/stop! started)
       (is (= {"todo_add" true evidence true} (offered)))))))

(deftest a-stop-spares-what-the-application-put-over-a-tool-of-the-start
  (each-way
   (fn [_]
     (let [started (agentic/start! {:domain spec})]
       (mine! :todo/add "todo_add")
       (agentic/stop! started)
       (is (= {"todo_add" true evidence true} (offered)))))))

(deftest a-tool-is-taken-by-its-name-when-the-application-uses-its-id
  (each-way
   (fn [_]
     (let [started (agentic/start! {:domain spec})]
       (mine! :todo/add "my_add")
       (is (= [false true] (map (offered) ["todo_add" "my_add"])) "both are live")
       (agentic/stop! started)
       (is (= {"my_add" true evidence true} (offered))))))
  (testing "a restart that leaves the tool out takes it back"
    (registry/with-instance (registry/make-runtime)
      #(let [options {:domain spec :operations [:shape/area]}]
         (agentic/start! options)
         (mine! :todo/add "my_add")
         (agentic/start! (assoc options :transitions []))
         (is (= {"shape_area" false "my_add" true evidence true} (offered))))))
  (testing "also when agents see every tool under another name"
    (doseq [[id tool-name] [[:todo/add "my_add"] [:todo/add "todo_add"] [:mine/add "todo_add"]]
            restart? [false true]]
      (testing [id tool-name restart?]
        (registry/with-instance (registry/make-runtime)
          #(let [started (do (autonomous/decorate! (decorator/prefix-names "app_"))
                             (agentic/start! {:domain spec :operations []}))]
             (when (= :mine/add id) (autonomous/unreg-tool :todo/add))
             (mine! id tool-name)
             (if restart?
               (agentic/start! {:domain spec :operations [] :transitions []})
               (agentic/stop! started))
             (is (= {(str "app_" tool-name) true evidence true} (offered)))))))))

(deftest a-start-that-fails-takes-nothing-of-the-application
  (let [hidden? (atom true)]
    (registry/with-instance (registry/make-runtime)
      #(do (autonomous/decorate! (fn [s] (cond-> s @hidden? (assoc :tools {}))))
           (autonomous/reg-tool :mine/add {:name "todo_add" :description "Mine." :handler (fn [_ _] :mine)})
           (is (= :name-clash (try (agentic/start! {:domain spec}) nil
                                   (catch clojure.lang.ExceptionInfo e (:autonomous/error (ex-data e))))))
           (reset! hidden? false)
           (autonomous/set-app-info! {:name "app"})
           (is (= {"todo_add" true} (offered)))))))

(deftest a-stop-acts-on-the-registry-of-its-start
  (let [ours (registry/make-runtime)
        other (registry/make-runtime)
        within (fn [runtime f] (registry/with-instance runtime f))
        start #(agentic/start! {:domain spec})
        started (within ours start)
        elsewhere (within other start)
        all (within other offered)]
    (is (= all (within ours offered)))
    (testing "called where another registry, or none, is bound"
      (within other #(agentic/stop! started))
      (is (= [{} all] [(within ours offered) (within other offered)]))
      (agentic/stop! elsewhere)
      (is (= {} (within other offered))))
    (testing "so the domain can be started there again"
      (is (= (:tools started) (:tools (within ours start)))))
    (testing "and one of the whole process can be stopped from inside another"
      (let [app (:app (registry/surface-value))
            process-wide (start)]
        (try (within ours #(agentic/stop! process-wide))
             (is (= [{} all] [(offered) (within ours offered)]))
             (finally (autonomous/set-app-info! app)
                      (run! autonomous/unreg-tool (:tools process-wide))
                      (run! autonomous/unreg-resource (:resources process-wide))))))))

(deftest a-tool-that-agents-do-not-see-is-stopped-too
  (let [hidden? (atom false)]
    (registry/with-instance (registry/make-runtime)
      #(let [started (agentic/start! {:domain spec})]
         (autonomous/decorate! (fn [s] (cond-> s @hidden? (assoc :tools {} :resources {}))))
         (reset! hidden? true)
         (autonomous/reg-tool :host/ping {:description "Mine." :handler (fn [_ _] :pong)})
         (is (= {} (offered)))
         (agentic/stop! started)
         (testing "and what the application registers after that is spared, seen or not"
           (mine! :todo/add "todo_add")
           (agentic/stop! started))
         (reset! hidden? false)
         (autonomous/set-app-info! {:name "app"})
         (is (= {"host_ping" true "todo_add" true evidence true} (offered)))))))

(deftest a-restart-takes-only-what-the-earlier-start-still-owns
  (let [restarted (fn [id options]
                    (registry/with-instance (registry/make-runtime)
                      #(do (agentic/start! {:domain spec :operations [:shape/area]})
                           (autonomous/unreg-tool :todo/add)
                           (mine! id "todo_add")
                           [(try (agentic/start! (merge {:domain spec :operations [:shape/area]} options)) nil
                                 (catch clojure.lang.ExceptionInfo e (:error (ex-data e))))
                            (offered)])))
        kept {"shape_area" false "todo_add" true evidence true}]
    (testing "one that leaves the machine out leaves the application's alone"
      (is (= [nil kept] (restarted :todo/add {:transitions []})))
      (is (= [nil kept] (restarted :mine/add {:transitions []}))))
    (testing "one that needs the id or the URI is refused, and changes nothing"
      (is (= [:hive-domain/already-registered (assoc kept "todo_finish" false "todo_list-state" false)]
             (restarted :todo/add {})
             (restarted :mine/add {:transitions [:todo/finish]}))))))
