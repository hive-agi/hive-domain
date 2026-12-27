(ns hive-domain.emit.tla-test
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.emit.tla :as tla]
            [hive-domain.examples.caixa :as caixa]
            [hive-domain.fs :as fs]
            [hive-domain.module :as module]
            [hive-domain.refused-machine :as refused]
            [hive-domain.schema :as schema]
            [hive-domain.workspace :as workspace]
            [malli.core :as m]
            [hive-domain.evidence :as evidence])
  (:import [java.io ByteArrayOutputStream File PrintStream]
           [java.lang.management ManagementFactory]
           [java.net URL URLClassLoader]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]
           [javax.management ObjectName]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private state-schema
  [:map {:closed true} [:ready :boolean] [:level [:int {:min 0 :max 2}]]])

(def ^:private states
  [{:level 0 :ready true} {:level 1 :ready true} {:level 2 :ready true}])

(def ^:private level-read [:get [:var :state] :level])
(def ^:private ready-read [:get [:var :state] :ready])
(def ^:private from-read [:get [:var :input] :from])

(def ^:private fixture
  {:domain/id :counter/v1
   :domain/version "1.0.0"
   :types {:counter/state {:schema state-schema}
           :counter/input {:schema [:map {:closed true}
                                    [:from [:int {:min 0 :max 2}]]]}}
   :operations {}
   :laws {:counter/stays-ready {:kind :invariant :params {:state :counter/state}
                               :assert ready-read :targets #{:recife}}
          :counter/reaches-top {:kind :liveness :params {:state :counter/state}
                               :assert [:= level-read 2] :targets #{:recife}}}
   :machines {:counter/small-counter
              {:state :counter/state
               :initial (first states)
               :commands {}
               :invariants [:counter/stays-ready]
               :liveness [:counter/reaches-top]
               :transitions
               {:counter/reset {:id :counter/reset :state :counter/state :input :counter/input
                                :input-domain [{:from 2}] :state-domain states
                                :guard [:= level-read from-read]
                                :updates {:level 0 :ready ready-read}}
                :counter/advance {:id :counter/advance :state :counter/state :input :counter/input
                                  :input-domain [{:from 1} {:from 0}] :state-domain states
                                  :guard [:= level-read from-read]
                                  :updates {:level [:+ level-read 1] :ready ready-read}}}}}})

(def ^:private temporal-fixture
  (let [machine [:machines :counter/small-counter]
        transition (conj machine :transitions)]
    (-> fixture
        (assoc-in [:laws :counter/response]
                  {:kind :leads-to :when [:= level-read 0] :assert [:= level-read 2]})
        (assoc-in [:laws :counter/recurs]
                  {:kind :always-eventually :assert [:= level-read 0]})
        (update-in (conj machine :liveness) into [:counter/response :counter/recurs])
        (assoc-in (conj transition :counter/advance :fairness) :weak)
        (assoc-in (conj transition :counter/reset :fairness) :strong)
        (assoc-in (conj transition :counter/idle)
                  (-> (get-in fixture (conj transition :counter/reset))
                      (assoc :id :counter/idle :guard [:= level-read 1]
                             :updates {:level level-read :ready ready-read}))))))

(defn- render-fixture [spec]
  (tla/render (domain/compile-domain spec {:facets []}) :counter/small-counter))

(def ^:private golden-tla
  "---- MODULE SmallCounter ----
EXTENDS Integers

VARIABLES level, ready

vars == <<level, ready>>

TypeOK ==
  [level |-> level, ready |-> ready] \\in {[level |-> 0, ready |-> FALSE], [level |-> 0, ready |-> TRUE], [level |-> 1, ready |-> FALSE], [level |-> 1, ready |-> TRUE], [level |-> 2, ready |-> FALSE], [level |-> 2, ready |-> TRUE]}

Init ==
  /\\ level = 0
  /\\ ready = TRUE

Domain_counter_advance == [level |-> level, ready |-> ready] \\in {[level |-> 0, ready |-> TRUE], [level |-> 1, ready |-> TRUE], [level |-> 2, ready |-> TRUE]}

Domain_counter_reset == [level |-> level, ready |-> ready] \\in {[level |-> 0, ready |-> TRUE], [level |-> 1, ready |-> TRUE], [level |-> 2, ready |-> TRUE]}

Action_counter_advance_1 ==
  /\\ Domain_counter_advance
  /\\ ((level = 0))
  /\\ level' = ((level + 1))
  /\\ UNCHANGED <<ready>>
  /\\ Domain_counter_advance'

Action_counter_advance_2 ==
  /\\ Domain_counter_advance
  /\\ ((level = 1))
  /\\ level' = ((level + 1))
  /\\ UNCHANGED <<ready>>
  /\\ Domain_counter_advance'

Action_counter_reset_1 ==
  /\\ Domain_counter_reset
  /\\ ((level = 2))
  /\\ level' = (0)
  /\\ UNCHANGED <<ready>>
  /\\ Domain_counter_reset'

Next ==
  \\/ Action_counter_advance_1
  \\/ Action_counter_advance_2
  \\/ Action_counter_reset_1

Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)

StaysInDomain ==
  /\\ (Domain_counter_advance /\\ ((level = 0))) => ENABLED Action_counter_advance_1
  /\\ (Domain_counter_advance /\\ ((level = 1))) => ENABLED Action_counter_advance_2
  /\\ (Domain_counter_reset /\\ ((level = 2))) => ENABLED Action_counter_reset_1

Invariant_counter_stays_ready ==
  (ready)

Eventually_counter_reaches_top ==
  <>((level = 2))

====\n")

(def ^:private golden-cfg
  "SPECIFICATION Spec
CHECK_DEADLOCK TRUE
INVARIANTS
  TypeOK
  StaysInDomain
  Invariant_counter_stays_ready
PROPERTIES
  Eventually_counter_reaches_top\n")

(deftest compiled-machine-matches-golden-module-and-config
  (let [result (render-fixture fixture)]
    (is (= {:status :rendered :name "SmallCounter" :tla golden-tla :cfg golden-cfg}
           result))
    (testing "the same machine renders identically despite its declarations' order"
      (is (= result
             (render-fixture
              (-> fixture
                  (update-in [:types :counter/state :schema]
                             (fn [[type options & entries]] (into [type options] (reverse entries))))
                  (update-in [:machines :counter/small-counter :transitions]
                             (fn [transitions]
                               (into (sorted-map)
                                     (map (fn [[id step]]
                                            [id (-> step
                                                    (update :input-domain (comp vec reverse))
                                                    (update :state-domain (comp vec reverse)))]))
                                     transitions))))))))))

(def ^:private named-level-fixture
  "The counter fixture with its state fields typed by named domain types, the
   way caixa types its status field."
  (-> fixture
      (assoc-in [:types :counter/level] {:schema [:int {:min 0 :max 2}]})
      (assoc-in [:types :counter/flag] {:schema :boolean})
      (assoc-in [:types :counter/state :schema]
                [:map {:closed true} [:ready :counter/flag] [:level :counter/level]])))

(deftest a-state-schema-naming-domain-types-renders-as-if-inlined
  (is (= {:status :rendered :name "SmallCounter" :tla golden-tla :cfg golden-cfg}
         (render-fixture named-level-fixture))))

(deftest caixa-renders-to-tla
  (let [{:keys [status name tla cfg] :as result}
        (tla/render (domain/compile-domain (caixa/spec) {:facets []}) :caixa/machine)]
    (is (= :rendered status) (pr-str (dissoc result :tla :cfg)))
    (is (= "Machine" name))
    (is (str/includes? tla "status |-> \":open\""))
    (is (str/includes? cfg "SPECIFICATION Spec"))))

(deftest temporal-laws-and-fairness-match-golden-source
  ;; Mixed fairness: advance :weak (two inputs), reset :strong, idle unfair.
  ;; Exactly one WF per advance action, one SF for reset, nothing for idle,
  ;; and no WF_vars(Next) once any transition declares fairness.
  (let [{:keys [status tla cfg]} (render-fixture temporal-fixture)]
    (is (= :rendered status))
    (is (= ["Spec == Init /\\ [][Next]_vars /\\ WF_vars(Action_counter_advance_1) /\\ WF_vars(Action_counter_advance_2) /\\ SF_vars(Action_counter_reset_1)"
            (str "StaysInDomain ==\n"
                 "  /\\ (Domain_counter_advance /\\ ((level = 0))) => ENABLED Action_counter_advance_1\n"
                 "  /\\ (Domain_counter_advance /\\ ((level = 1))) => ENABLED Action_counter_advance_2\n"
                 "  /\\ (Domain_counter_idle /\\ ((level = 1))) => ENABLED Action_counter_idle_1\n"
                 "  /\\ (Domain_counter_reset /\\ ((level = 2))) => ENABLED Action_counter_reset_1")
            "Invariant_counter_stays_ready ==\n  (ready)"
            "Eventually_counter_reaches_top ==\n  <>((level = 2))"
            "AlwaysEventually_counter_recurs ==\n  []<>((level = 0))"
            "LeadsTo_counter_response ==\n  ((level = 0)) ~> ((level = 2))"
            "====\n"]
           (->> (str/split tla #"\n\n") (drop-while #(not (str/starts-with? % "Spec ==")))  vec)))
    (is (str/includes? tla "  \\/ Action_counter_idle_1"))
    (is (not (str/includes? tla "_vars(Action_counter_idle_1)")))
    (is (not (str/includes? tla "WF_vars(Next)")))
    (is (= "SPECIFICATION Spec\nCHECK_DEADLOCK TRUE\nINVARIANTS\n  TypeOK\n  StaysInDomain\n  Invariant_counter_stays_ready\nPROPERTIES\n  Eventually_counter_reaches_top\n  AlwaysEventually_counter_recurs\n  LeadsTo_counter_response\n"
           cfg))))

(deftest unsupported-lowerings-produce-no-partial-text
  (let [machine [:machines :counter/small-counter]
        advance (conj machine :transitions :counter/advance)]
    (doseq [[path value reason part]
            [[[:laws :counter/reaches-top :assert] [:get [:var :input] :from] :missing-input-value :law]]]
      ;; check refuses this law first, so the lowering's own refusal is read
      ;; from an artifact no check has passed
      (let [spec (domain/normalize (assoc-in fixture path value))
            result (tla/render (domain/compile-unchecked spec {:facets []})
                               :counter/small-counter)]
        (is (= [:unknown-variable] (mapv :reason (:errors (domain/check spec)))))
        (is (= {:status :unsupported :reason reason :part part}
               (select-keys result [:status :reason :part])))
        (is (not-any? #(contains? result %) [:tla :cfg]))))
    (testing "a coherent machine whose state type cannot be enumerated compiles; TLA refuses it as data"
      (let [noted (-> fixture
                      (update-in [:types :counter/state :schema] conj [:note :string])
                      (assoc-in (conj machine :initial) {:level 0 :ready true :note ""})
                      (update-in (conj machine :transitions) update-vals
                                 (fn [t] (update t :state-domain
                                                 (partial mapv #(assoc % :note ""))))))
            result (render-fixture noted)]
        (is (= [] (:errors (hive-domain.core/check noted))))
        (is (= {:status :unsupported :reason :unbounded-string :part :state-type}
               (select-keys result [:status :reason :part])))
        (is (not-any? #(contains? result %) [:tla :cfg]))))
    (testing "a transition reading what its types lack is refused before any lowering"
      (doseq [[path value reason]
              [[[:types :counter/state :schema 2 1] :string :state-domain-outside-type]
               [(conj advance :guard) [:get [:var :input] :missing] :unknown-field]
               [(conj advance :updates :level) [:get [:var :output] :level] :unknown-variable]]]
        (is (contains? (set (map :reason (:errors (hive-domain.core/check
                                                    (assoc-in fixture path value)))))
                       reason))))))

(defn- with-temp-dir [f]
  (let [dir (.toFile (Files/createTempDirectory "hive-domain-tla-" (make-array FileAttribute 0)))]
    (try (f dir)
         (finally (doseq [file (reverse (file-seq dir))]
                    (io/delete-file file true))))))

(defn- write-generated-spec! [descriptor spec]
  (fs/write-text! (module/spec-file descriptor) (str "(def spec " (pr-str spec) ")\n")))

(deftest workspace-emits-pairs-and-refuses-the-whole-module
  (with-temp-dir
    (fn [root]
      (let [dir (io/file root "counter")
            config (io/file dir "domain-gen.edn")
            base {:namespace 'counter.domain :output-dir "generated"}
            describe (fn [enabled?]
                       (fs/write-text! config (pr-str (cond-> base enabled? (assoc :tla {}))))
                       (module/describe dir))]
        (testing "without :tla the sweep skips, but an explicit module runs"
          (write-generated-spec! (describe false) fixture)
          (let [answer (atom nil)
                printed (with-out-str (reset! answer (workspace/run root ["tla"])))]
            (is (= {:exit 0 :results []} @answer))
            (is (str/includes? printed "no module declares :tla")))
          (let [{:keys [exit results]} (workspace/run root ["tla" "counter"])
                [{:keys [status output-file config-file]}] results]
            (is (= 0 exit))
            (is (= :emitted status))
            (is (= golden-tla (slurp output-file)))
            (is (= golden-cfg (slurp config-file)))
            (io/delete-file output-file)
            (io/delete-file config-file)))
        (testing "an opted-in module emits nothing if any of its machines refuses"
          (let [descriptor (describe true)
                bad-id :counter/z-unsupported
                spec (-> fixture
                         (assoc-in [:types :counter/unbounded] {:schema :string})
                         (assoc-in [:machines bad-id]
                                   {:state :counter/unbounded :initial "any"
                                    :commands {} :invariants [] :liveness []}))]
            (write-generated-spec! descriptor spec)
            (let [{:keys [exit results]} (workspace/run root ["tla"])]
              (is (= 1 exit))
              (is (= [{:machine bad-id :status :unsupported :reason :unbounded-string}]
                     (mapv #(select-keys % [:machine :status :reason]) results)))
              (is (not-any? #(or (str/ends-with? (.getName ^File %) ".tla")
                                 (str/ends-with? (.getName ^File %) ".cfg"))
                            (file-seq (module/output-dir descriptor)))))))))))

(defn- with-tla-tools [f]
  ;; TLC keeps simulator/model state in static fields; isolate each run without
  ;; leaving the worktree's test JVM or polluting a long-lived REPL.
  (let [thread (Thread/currentThread)
        previous (.getContextClassLoader thread)
        server (ManagementFactory/getPlatformMBeanServer)
        tlc-beans (ObjectName. "tlc2.*:*")
        host (clojure.lang.RT/baseLoader)
        jars (->> ["tla2sany.drivers.SANY" "tlc2.TLC"]
                  (map #(-> (Class/forName % false host)
                            .getProtectionDomain .getCodeSource .getLocation))
                  distinct)
        delegate (fn [name]
                   (if (some #(str/starts-with? name %) ["tla2sany." "tlc2." "util." "pcal."])
                     (throw (ClassNotFoundException. name))
                     (.loadClass host name)))
        host-classes (proxy [ClassLoader] [host]
                       (loadClass
                         ([name] (delegate name))
                         ([name _resolve?] (delegate name))))]
    (with-open [loader (URLClassLoader. (into-array URL jars) host-classes)]
      (locking server
        (let [existing (set (.queryNames server tlc-beans nil))]
          (try
            (.setContextClassLoader thread loader)
            (f #(Class/forName % true loader))
            (finally
              (.setContextClassLoader thread previous)
              ;; The platform MBean server is shared even across classloaders.
              (doseq [bean (.queryNames server tlc-beans nil) :when (not (existing bean))]
                (.unregisterMBean server bean)))))))))

(defn- run-sany [load-class dir path]
  (let [resolver (clojure.lang.Reflector/invokeConstructor
                  (load-class "util.SimpleFilenameToStream") (to-array [(str dir)]))
        spec (clojure.lang.Reflector/invokeConstructor
              (load-class "tla2sany.modanalyzer.SpecObj") (to-array [path resolver]))
        log (ByteArrayOutputStream.)]
    (with-open [out (PrintStream. log)]
      (let [code (clojure.lang.Reflector/invokeStaticMethod
                  (load-class "tla2sany.drivers.SANY") "frontEndMain" (to-array [spec path out]))]
        (is (and (zero? code)
                 (.isSuccess (.getParseErrors spec))
                 (.isSuccess (.getSemanticErrors spec)))
            (str log))))))

(defn- run-tlc [load-class dir module config]
  (let [tool-io (load-class "util.ToolIO")
        tlc (clojure.lang.Reflector/invokeConstructor (load-class "tlc2.TLC") (object-array 0))
        tool (fn [method & args]
               (clojure.lang.Reflector/invokeStaticMethod tool-io method (to-array args)))
        args (into-array String ["-workers" "1" "-metadir" (str (io/file dir "states"))
                                 "-config" config module])]
    (tool "setMode" (.getInt (.getField tool-io "TOOL") nil))
    (tool "setUserDir" (str dir))
    (let [accepted? (.handleParameters tlc args)]
      {:accepted? accepted?
       :code (when accepted? (.process tlc))
       :output (str/join "\n" (tool "getAllMessages"))})))

(deftest ^:integration emitted-module-loads-and-checks-with-tla2tools
  (if (and (io/resource "tla2sany/drivers/SANY.class") (io/resource "tlc2/TLC.class"))
    (with-temp-dir
      (fn [dir]
        (let [{:keys [name tla cfg] :as result} (render-fixture fixture)]
          (when (is (= :rendered (:status result)) (pr-str result))
            (let [module (fs/write-text! (io/file dir (str name ".tla")) tla)
                  config (fs/write-text! (io/file dir (str name ".cfg")) cfg)]
              (with-tla-tools
                (fn [load-class]
                  (run-sany load-class dir module)
                  (let [{:keys [accepted? code output]} (run-tlc load-class dir module config)]
                    (when (is accepted? output)
                      (is (= 0 code) output)
                      (is (str/includes? output "No error has been found") output)
                      (is (re-find #"\b3 distinct states found\b" output) output))))))))))
    (println "SKIP SANY/TLC integration: tla2tools not on the classpath; add :test-tla.")))

(deftest ^:integration emits-declared-vector-membership-in-a-machine-guard
  (let [xs [:get [:var :state] :xs] phase [:get [:var :state] :phase]
        type [:map {:closed true} [:xs [:vector {:max 1} :boolean]]
              [:phase [:enum :a/key :b/key]]]
        initial {:xs [false] :phase :a/key}
        move {:state-domain [initial] :input-domain [true]
              :guard [:and [:in false xs] [:not= phase :b/key]] :updates {}}
        machine {:id :probe/membership :initial initial :transitions {:probe/stay move}}
        rendered (tla/render machine {} type)
        ;; The same values in an enum do not declare the field to be a vector.
        refusal (tla/render machine {} [:enum {} initial])]
    (is (= :rendered (:status rendered)) (pr-str rendered))
    (is (= {:status :unsupported :reason :unsupported-membership-source
            :part :guard :transition :probe/stay}
           (select-keys refusal [:status :reason :part :transition])))
    (is (not (contains? refusal :tla)))
    (when (and (io/resource "tla2sany/drivers/SANY.class") (io/resource "tlc2/TLC.class"))
      (with-temp-dir
        (fn [dir]
          (let [{:keys [name tla cfg]} rendered
                module (fs/write-text! (io/file dir (str name ".tla")) tla)
                config (fs/write-text! (io/file dir (str name ".cfg")) cfg)]
            (with-tla-tools
              (fn [load-class]
                (run-sany load-class dir module)
                (let [{:keys [code output]} (run-tlc load-class dir module config)]
                  (is (= 0 code) output)
                  (is (str/includes? output "No error has been found") output))))))))))

(deftest a-tla-refusal-is-visible-in-the-proof-bundle-and-gate
  (with-temp-dir
    (fn [dir]
      (let [id :counter/stays-ready
            spec (assoc-in fixture [:laws id :assert] [:or ready-read [:in false #{nil}]])
            mod {:name "counter" :config {:tla {}}}
            backend {:prove (constantly {:status :error}) :verify (constantly false)}
            expected [{:machine :counter/small-counter :law id :site :law
                       :status :unproven :reason :unsupported-literal}]]
        (with-redefs [module/read-spec (constantly spec)
                      module/output-dir (constantly dir)]
          (let [run (workspace/prove-module! mod backend {} {})
                bundle (evidence/read (:file run))
                output (with-out-str (#'workspace/print-prove-result run)
                                     (#'workspace/print-prove-verdict [run]))
                checked (workspace/prove-module! mod backend
                          {:model-check (fn [_ _] {:status :ok :details {:distinct-states 3}})} {})]
            (is (= expected (:tla-refusals run) (:tla-refusals bundle)))
            (is (= :tla-refused (:verdict run) (evidence/run-verdict bundle)))
            (is (= :unproven (get-in bundle [:laws id :status])))
            (is (empty? (:model-checks bundle)))
            (is (str/includes? output "TLA+ refused:"))
            (is (str/includes? output ":unsupported-literal"))
            (is (not (str/includes? output "module(s) verified")))
            (is (= :model-checked (get-in (evidence/read (:file checked)) [:laws id :status])))
            (is (= expected (:tla-refusals checked)))))))))

(deftest ^:integration leads-to-holds-and-tlc-finds-a-temporal-counterexample
  (if (and (io/resource "tla2sany/drivers/SANY.class") (io/resource "tlc2/TLC.class"))
    (let [machine [:machines :counter/small-counter]
          response-only (assoc-in temporal-fixture (conj machine :liveness) [:counter/response])
          ;; The first step still reaches 1, and a path to 2 exists. Removing
          ;; fairness from advance allows stuttering forever at 0 or 1.
          unfair (update-in response-only (conj machine :transitions :counter/advance) dissoc :fairness)]
      (doseq [[description spec holds?] [["all laws under action fairness" temporal-fixture true]
                                          ["response genuinely fails without advance fairness" unfair false]]]
        (testing description
          (with-temp-dir
            (fn [dir]
              (let [{:keys [name tla cfg] :as result} (render-fixture spec)]
                (when (is (= :rendered (:status result)) (pr-str result))
                  (let [module (fs/write-text! (io/file dir (str name ".tla")) tla)
                        config (fs/write-text! (io/file dir (str name ".cfg")) cfg)]
                    (with-tla-tools
                      (fn [load-class]
                        (run-sany load-class dir module)
                        (let [{:keys [accepted? code output]} (run-tlc load-class dir module config)]
                          (when (is accepted? output)
                            (if holds?
                              (do (is (= 0 code) output)
                                  (is (str/includes? output "No error has been found") output)
                                  (is (re-find #"\b3 distinct states found\b" output) output))
                              (do (is (and (number? code) (not (zero? code))) output)
                                  (is (str/includes? output "Temporal property LeadsTo_counter_response was violated") output)
                                  (is (re-find #"\b3 distinct states found\b" output) output)
                                  (is (str/includes? output "counter-example") output)
                                  (is (str/includes? output "Stuttering") output)))))))))))))))
    (println "SKIP leads-to TLC integration: tla2tools not on the classpath; add :test-tla.")))

(defn- tla-tools? []
  (and (io/resource "tla2sany/drivers/SANY.class") (io/resource "tlc2/TLC.class")))

(defn- check-with-tlc
  "SANY-check then model-check a rendered module; answers TLC's exit code and output."
  [{:keys [name tla cfg]}]
  (with-temp-dir
    (fn [dir]
      (let [module (fs/write-text! (io/file dir (str name ".tla")) tla)
            config (fs/write-text! (io/file dir (str name ".cfg")) cfg)]
        (with-tla-tools
          (fn [load-class]
            (run-sany load-class dir module)
            (run-tlc load-class dir module config)))))))

(deftest ^:integration an-enabled-domain-exit-is-a-tlc-invariant-violation
  ;; Same defect class as the recife emitter's hive-domain-stays-in-domain:
  ;; reset at level 2 would write level 3, outside [:int 0 2]. The move is
  ;; enabled, so level 2 is not terminal and the deadlock check stays on; the
  ;; StaysInDomain invariant names the exit. Before it, TLC dropped the step
  ;; silently: with no deadlock check it answered "No error has been found".
  ;; `check` refuses this machine for the same exit, so the module is rendered
  ;; from the lowering alone.
  (if (tla-tools?)
    (let [escape (-> fixture
                     (assoc-in [:machines :counter/small-counter :transitions
                                :counter/reset :updates :level] [:+ level-read 1])
                     (assoc-in [:machines :counter/small-counter :liveness] []))
          rendered (tla/render (refused/compiled escape #{refused/exit :transition-dead}
                                                   {:facets []})
                               :counter/small-counter)
          {:keys [accepted? code output]} (check-with-tlc rendered)]
      (is (= :rendered (:status rendered)) (pr-str rendered))
      (is (str/includes? (:cfg rendered) "CHECK_DEADLOCK TRUE"))
      (when (is accepted? output)
        (is (and (number? code) (not (zero? code))) output)
        (is (str/includes? output "Invariant StaysInDomain is violated") output)))
    (println "SKIP domain-exit TLC integration: tla2tools not on the classpath; add :test-tla.")))

(deftest ^:integration caixa-model-checks-with-tlc
  ;; caixa's state schema names :caixa/status; the module resolves it and TLC
  ;; checks every caixa invariant and its leads-to law over the reachable space.
  (if (tla-tools?)
    (let [rendered (tla/render (domain/compile-domain (caixa/spec) {:facets []}) :caixa/machine)
          {:keys [accepted? code output]} (check-with-tlc rendered)]
      (is (= :rendered (:status rendered)) (pr-str rendered))
      (when (is accepted? output)
        (is (= 0 code) output)
        (is (str/includes? output "No error has been found") output)
        (is (re-find #"\b18 distinct states found\b" output) output)))
    (println "SKIP caixa TLC integration: tla2tools not on the classpath; add :test-tla.")))

(def ^:private done-read [:get [:var :state] :done])

(def ^:private terminating-fixture
  "Counts to 2, then finish sets done; at done no move is enabled."
  {:domain/id :job/v1
   :domain/version "1.0.0"
   :types {:job/state {:schema [:map {:closed true}
                                [:done :boolean] [:level [:int {:min 0 :max 2}]]]}
           :job/input {:schema [:map {:closed true} [:go :boolean]]}}
   :operations {}
   :laws {:job/finishes {:kind :liveness :assert done-read}}
   :machines {:job/run
              {:state :job/state :initial {:done false :level 0} :commands {}
               :invariants [] :liveness [:job/finishes]
               :transitions
               {:job/step {:id :job/step :state :job/state :input :job/input
                           :input-domain [{:go true}]
                           :guard [:and [:not done-read] [:< level-read 2]]
                           :updates {:level [:+ level-read 1]}
                           :fairness :weak}
                :job/finish {:id :job/finish :state :job/state :input :job/input
                             :input-domain [{:go true}]
                             :guard [:and [:not done-read] [:= level-read 2]]
                             :updates {:done true}
                             :fairness :weak}}}}})

(defn- render-job
  "The printed TLA+ module of `spec`. `terminating-fixture` has an undeclared
   dead end, which `check` refuses, and the module must still print it: the
   lowering is `compile-unchecked`."
  [spec]
  (tla/render (domain/compile-unchecked (domain/normalize spec) {:facets []}) :job/run))

(defn- declare-terminal [spec expression]
  (assoc-in spec [:machines :job/run :terminal] expression))

(def ^:private job-cfg
  "SPECIFICATION Spec\nCHECK_DEADLOCK TRUE\nINVARIANTS\n  TypeOK\n  StaysInDomain\nPROPERTIES\n  Eventually_job_finishes\n")

(deftest the-printed-module-always-checks-deadlock
  (testing "with or without a declared :terminal, CHECK_DEADLOCK is TRUE"
    (is (= job-cfg (:cfg (render-job terminating-fixture))))
    (is (= job-cfg (:cfg (render-job (declare-terminal terminating-fixture done-read))))))
  (testing "the printed module does not know terminal states"
    (is (= (:tla (render-job terminating-fixture))
           (:tla (render-job (declare-terminal terminating-fixture done-read)))))))

(deftest terminal-is-an-optional-expression-on-machine-def
  (let [machine (get-in terminating-fixture [:machines :job/run])]
    (is (m/validate schema/MachineDef machine))
    (is (m/validate schema/MachineDef (assoc machine :terminal done-read)))
    (is (not (m/validate schema/MachineDef (assoc machine :terminal [:mystery 1 2]))))
    (is (not (m/validate schema/MachineDef (assoc machine :terminates? true))))))

(deftest ^:integration a-terminating-machine-is-a-tlc-deadlock-in-the-printed-module
  (if (tla-tools?)
    (let [{:keys [code output]} (check-with-tlc (render-job terminating-fixture))]
      (is (and (number? code) (not (zero? code))) output)
      (is (str/includes? output "Deadlock reached") output))
    (println "SKIP deadlock TLC integration: tla2tools not on the classpath; add :test-tla.")))
