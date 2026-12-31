(ns hive-domain.glue-test
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.glue :as glue]
            [hive-domain.machine :as machine]
            [hive-domain.module :as module]
            [hive-domain.workspace :as workspace])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def fixture (module/describe "test/fixtures/glue/uci"))
(def table (get-in fixture [:config :glue]))
(def spec (module/read-spec fixture))

(defn- failure [f]
  (try (f) nil
       (catch Exception e
         (some ex-data (reverse (take-while some? (iterate ex-cause e)))))))

(defn- expand [domain mapping]
  (macroexpand-1 (list `glue/defglue 'engine domain mapping)))

(deftest generated-engine-needs-no-transport
  (load-file (str (module/spec-file fixture)))
  (let [{:keys [manifest initial fire]} ((resolve 'example.uci/preview))
        steps (reductions (fn [{:keys [ok]} id] (fire ok id {})) {:ok initial}
                          [:uci/launch :uci/ready :uci/set-position :uci/go])]
    (is (= [:down :handshake :idle :idle :searching] (mapv (comp :phase :ok) steps)))
    (is (= [[:engine/start] [] [:wire/position] [:wire/go]] (mapv :effects (rest steps))))
    (doseq [{:keys [ok]} (take 3 steps)]
      (is (= {:error :refused :transition :uci/go :effects []} (fire ok :uci/go {}))))
    (is (= [] (:effects (fire (:ok (nth steps 3)) :uci/go {:extra true}))))
    (is (= :unknown-transition (:error (fire initial :other/launch {}))))
    (is (= (glue/manifest spec table) manifest))
    (is (= 9 (count (:transitions manifest))))
    (is (= {:input :uci/no-input :output :uci/engine-state :effect :wire/go :direction :command
            :failure {:transition :uci/transport-failed :input {}}}
           (get-in manifest [:transitions :uci/go])))
    (is (= (machine/declaration-hash {:domain spec :machine :uci/engine}) (:spec-hash manifest)))
    (is (= :manifest-mismatch
           (:reason (failure #(glue/preview spec table (assoc-in manifest [:transitions :uci/go :output] :uci/no-input))))))
    (is (= :stale (:reason (failure #(glue/preview (assoc spec :domain/version "2.0.0") table manifest)))))
    (let [v (eval (expand spec table))]
      (is (nil? (machine/layer-stamp v)))
      (is (= manifest (:manifest @v)))
      (is (= (fire initial :uci/launch {}) ((:fire @v) initial :uci/launch {}))))))

(deftest literal-vector-closed-before-collapse
  (doseq [[mapping reason id]
          [[(update table :bindings pop) :missing :uci/quit]
           [(update table :bindings conj (first (:bindings table))) :duplicate :uci/launch]
           [(assoc-in table [:bindings 2 :transition] :other/set-position) :extra :other/set-position]
           [(assoc-in table [:bindings 2 :transition] :set-position) :bad-shape :set-position]
           [(assoc-in table [:bindings 0 :direction] :out) :bad-shape :uci/launch]
           [(assoc-in table [:bindings 0 :effect] '(do :wire/start)) :bad-shape :uci/launch]
           [(update-in table [:bindings 1] dissoc :effect) :bad-shape :uci/ready]
           [(assoc-in table [:bindings 3 :guard] true) :bad-shape :uci/go]
           [(assoc-in table [:bindings 3 :updates] {}) :bad-shape :uci/go]
           [(assoc-in table [:bindings 3 :output] :uci/no-input) :bad-shape :uci/go]
           [(assoc table :bindings 'handlers) :bad-shape nil]
           [(assoc table :spec-hash "old") :stale nil]]]
    (let [error (failure #(expand spec mapping))]
      (is (= [reason :uci/engine id] ((juxt :reason :machine :transition) error))
          (str "Expected rejection of " (pr-str mapping) "; got " (pr-str error))))))

(defn- with-module [f]
  (let [dir (.toFile (Files/createTempDirectory "glue-test" (make-array FileAttribute 0)))
        config (assoc (:config fixture) :proto-paths ["." (.getCanonicalPath (io/file "proto"))])
        engine (slurp (io/file (:dir fixture) "proto/engine.proto"))]
    (try
      (spit (io/file dir "domain-gen.edn") (pr-str config))
      (spit (io/file dir "engine.proto") engine)
      (f dir engine config)
      (finally (run! io/delete-file (reverse (file-seq dir)))))))

(deftest invalid-edn-reports-config-path-and-line
  (with-module
    (fn [dir _ _]
      (let [file (io/file dir "domain-gen.edn")]
        (spit file "{:namespace example.uci\n :glue #?(:clj {})}\n")
        (is (= {:file (.getPath file) :line 2 :error :hive-domain.fs/invalid-edn}
               (select-keys (failure #(module/describe dir)) [:file :line :error])))))))

(deftest workspace-regeneration-is-byte-stable-and-opt-in
  (with-module
    (fn [dir _ config]
      (let [output (module/spec-file (module/describe dir))
            golden (slurp (module/spec-file fixture))]
        (is (zero? (:exit (workspace/run dir ["gen"]))))
        (is (= golden (slurp output)))
        (spit (io/file dir "domain-gen.edn") (pr-str (update-in config [:glue :bindings] #(vec (reverse %)))))
        (workspace/run dir ["gen"])
        (is (= golden (slurp output)))
        (spit (io/file dir "domain-gen.edn") (pr-str (dissoc config :glue)))
        (workspace/run dir ["gen"])
        (is (= (update spec :metadata dissoc :proto/transition-outputs)
               (module/read-spec (module/describe dir))))
        (is (not (str/includes? (slurp output) "manifest")))))))

(deftest workspace-check-refuses-drift-at-source
  (with-module
    (fn [dir engine config]
      (doseq [[change reason id]
              [[(str/replace engine "rpc Go(" "rpc Search(") :extra :uci/go]
               [(str/replace engine "rpc Go(" (str "rpc Ping(NoInput) returns (NoInput) {\n"
                                                   "    option (hive.domain.v1.guard) = \"true\";\n"
                                                   "    option (hive.domain.v1.updates) = \"{}\";\n"
                                                   "  }\n  rpc Go(")) :missing :uci/ping]
               [(str/replace engine "rpc Go(NoInput) returns (EngineState)" "rpc Go(NoInput) returns (NoInput)") :stale nil]]]
        (testing (name reason)
          (spit (io/file dir "engine.proto") change)
          (let [error (failure #(workspace/run dir ["check"]))]
            (is (= [reason :uci/engine id] (mapv error [:reason :machine :transition])) (pr-str error)))))
      (is (not (.exists (module/spec-file (module/describe dir)))))
      (testing "RPC responses need not be the next-state type"
        (let [current (:expected (failure #(workspace/run dir ["gen"])))]
          (spit (io/file dir "domain-gen.edn") (pr-str (assoc-in config [:glue :spec-hash] current)))
          (workspace/run dir ["gen"])
          (let [generated (module/describe dir)]
            (is (= :uci/no-input
                   (get-in (glue/manifest (module/read-spec generated) (get-in generated [:config :glue]))
                           [:transitions :uci/go :output])))))))))
