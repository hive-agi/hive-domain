(ns hive-domain.emit-protoc-test
  "The real IProtocRunner: protoc with protoc-gen-clojure, as a subprocess.

   The pure half (`command`, `diagnose`, `explain`) is tested without a
   process. The live half runs the installed plugin and is SKIPPED, by name,
   when protoc or the plugin is absent, so a machine without them reports the
   skip instead of a false pass."
  (:require [clojure.java.io :as io]
            [clojure.java.shell :as shell]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.emit.protocols.port :as port]
            [hive-domain.emit.protocols.protoc :as protoc]
            [hive-domain.module :as module]
            [hive-domain.workspace :as workspace]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def fixture-root "test/fixtures/proto")
(def market-file "kiosk/market/v1/market.proto")

(defn- temp-dir []
  (.toFile (java.nio.file.Files/createTempDirectory
            "hive-domain-emit-protoc-test"
            (make-array java.nio.file.attribute.FileAttribute 0))))

(defn- on-path?
  [program]
  (zero? (:exit (shell/sh "sh" "-c" (str "command -v " program)))))

(def ^:private live?
  (delay (and (on-path? "protoc") (on-path? protoc/default-plugin))))

(defmacro ^:private when-live
  "Run `body` when protoc and the plugin are installed; else print the skip."
  [& body]
  `(if @live?
     (do ~@body)
     (println "SKIP: protoc or protoc-gen-clojure is not on PATH")))

;; -----------------------------------------------------------------------------
;; Pure
;; -----------------------------------------------------------------------------

(deftest command-builds-the-argv
  (testing "a bare plugin name is left to PATH; the modes prefix the out dir"
    (is (= ["protoc" "--proto_path=proto" "--clojure_out=grpc-client,grpc-server:gen"
            "a.proto" "b.proto"]
           (protoc/command {:proto-paths ["proto"] :files ["a.proto" "b.proto"]
                            :out "gen"}))))
  (testing "a plugin PATH is passed as --plugin, and modes may be empty"
    (is (= ["/opt/protoc" "--plugin=protoc-gen-clojure=/opt/bin/protoc-gen-clojure"
            "--proto_path=p" "--clojure_out=." "a.proto"]
           (protoc/command {:protoc "/opt/protoc"
                            :plugin "/opt/bin/protoc-gen-clojure"
                            :modes []
                            :proto-paths ["p"] :files ["a.proto"]}))))
  (testing "an invocation with nothing to compile is refused"
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #":proto-paths"
                          (protoc/command {:files ["a.proto"]})))
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #":files"
                          (protoc/command {:proto-paths ["p"]})))))

(deftest diagnose-names-the-measured-gaps
  (is (= #{:proto3-optional}
         (protoc/diagnose
          (str "x.proto: is a proto3 file that contains optional fields, but code "
               "generator protoc-gen-clojure hasn't been updated to support "
               "optional fields in proto3."))))
  (is (= #{:plugin-missing}
         (protoc/diagnose "protoc-gen-clojure: program not found or is not executable")))
  (is (empty? (protoc/diagnose "x.proto:3:1: Expected \";\".")))
  (is (empty? (protoc/diagnose nil))))

(deftest explain-prefers-the-gap-over-the-raw-error
  (is (nil? (protoc/explain {:exit 0})))
  (is (= "the plugin does not support proto3 `optional` fields"
         (protoc/explain {:exit 1 :gaps #{:proto3-optional} :err "noise"})))
  (is (= "x.proto:3:1: Expected \";\"."
         (protoc/explain {:exit 1 :gaps #{} :err "\nx.proto:3:1: Expected \";\".\n"})))
  (is (= "protoc exited 2" (protoc/explain {:exit 2 :gaps #{} :err ""}))))

;; -----------------------------------------------------------------------------
;; Live
;; -----------------------------------------------------------------------------

(deftest the-shell-runner-generates-protojure-wire-namespaces
  (when-live
   (let [out (io/file (temp-dir) "gen")
         result (port/run-protoc
                 (protoc/shell-runner)
                 {:proto-paths [(.getCanonicalPath (io/file fixture-root))]
                  :files [market-file]
                  :out (str out)})]
     (is (zero? (:exit result)) (:err result))
     (is (empty? (:gaps result)))
     (testing "one message namespace, and a server and a client per service"
       (is (= ["kiosk/market/v1.cljc"
               "kiosk/market/v1/CompetitorObserverService/client.cljc"
               "kiosk/market/v1/CompetitorObserverService/server.cljc"
               "kiosk/market/v1/OwnCatalogService/client.cljc"
               "kiosk/market/v1/OwnCatalogService/server.cljc"
               "kiosk/market/v1/SalesHistoryService/client.cljc"
               "kiosk/market/v1/SalesHistoryService/server.cljc"]
              (:files result))))
     (testing "the launcher's JVM warnings are not reported as the run's stderr"
       (is (not (re-find #"WARNING:" (:err result))))))))

(deftest a-failed-run-is-data-not-an-exception
  (when-live
   (let [result (port/run-protoc
                 (protoc/shell-runner)
                 {:proto-paths [(.getCanonicalPath (io/file fixture-root))]
                  :files ["no/such/file.proto"]
                  :out (str (io/file (temp-dir) "gen"))})]
     (is (pos? (:exit result)))
     (is (= [] (:files result)))
     (is (string? (protoc/explain result))))))

(deftest the-protojure-task-runs-for-a-module-and-is-opt-in
  (when-live
   (let [root (temp-dir)
         write! (fn [module-name extra]
                  (let [dir (io/file root "modules" module-name)]
                    (io/make-parents (io/file dir "domain-gen.edn"))
                    (spit (io/file dir "domain-gen.edn")
                          (str "{:project-dir \".\"\n"
                               " :proto-paths [" (pr-str (.getCanonicalPath (io/file fixture-root))) "]\n"
                               " :files [" (pr-str market-file) "]\n"
                               " :namespace kiosk.market.generated.v1\n"
                               extra
                               " :domain-version \"0.0.1\"}\n"))))
         run (fn [arguments]
               (binding [*out* (java.io.StringWriter.)]
                 (workspace/run root arguments)))]
     (write! "alpha" "")
     (write! "beta" " :protojure {:output-dir \"wire\"}\n")
     (testing "a sweep runs only for the module that declares :protojure"
       (let [{:keys [results exit]} (run ["protojure"])]
         (is (zero? exit))
         (is (= ["beta"] (mapv :module results)))
         (is (= "wire" (:output-dir (first results))))
         (is (.isFile (io/file root "modules" "beta" "wire" "kiosk" "market" "v1.cljc")))))
     (testing "naming a module runs unconditionally, into the default directory"
       (let [{:keys [results]} (run ["protojure" "alpha"])]
         (is (= ["alpha"] (mapv :module results)))
         (is (.isFile (io/file root "modules" "alpha" "src-protojure"
                               "kiosk" "market" "v1.cljc")))))
     (testing "the module API takes any runner, so a stub needs no process"
       (let [seen (atom nil)
             stub (reify port/IProtocRunner
                    (run-protoc [_ opts] (reset! seen opts) {:exit 0 :files []}))
             [alpha] (module/discover root)]
         (is (= "alpha" (:module (workspace/protojure-module! stub alpha))))
         (is (= "src-protojure" (:out @seen)))
         (is (= [market-file] (:files @seen))))))))
