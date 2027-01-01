(ns hive-domain.workspace-test
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.emit.typed :as typed]
            [hive-domain.evidence :as evidence]
            [hive-domain.module :as module]
            [hive-domain.verify :as verify]
            [hive-domain.workspace :as workspace]
            [clojure.java.shell :as shell]
            [hive-domain.facet :as facet]
            [hive-domain.proof :as proof])
  (:import [java.io File]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- temp-dir
  ^File []
  (.toFile (Files/createTempDirectory "hive-domain-workspace"
                                      (make-array FileAttribute 0))))

(defn- spec-of
  [id]
  {:domain/id id
   :domain/version "0.2.0"
   :types {:tiny/value {:schema [:map {:closed true}
                                 [:tiny.value/n [:int {:min 0}]]]}}
   :operations {:tiny/echo {:methods [{:signature [:tiny/value]
                                       :output :tiny/value}]}}
   :laws {}
   :machines {}})

(defn- write-module!
  "A generated module on disk: domain-gen.edn, VERSION, and an emitted spec."
  [root module-name version spec]
  (let [dir (io/file root "modules" module-name)
        config (io/file dir "domain-gen.edn")
        spec-file (io/file dir "src-generated" "tiny" "generated"
                           (str module-name ".cljc"))]
    (io/make-parents config)
    (spit config (str "{:project-dir \".\"\n"
                      " :namespace tiny.generated." module-name "\n"
                      " :output-dir \"src-generated\"\n"
                      " :domain-version \"0.0.1\"}\n"))
    (spit (io/file dir "VERSION") (str version "\n"))
    (io/make-parents spec-file)
    (spit spec-file (str "(ns tiny.generated." module-name ")\n\n"
                         "(def spec\n  " (pr-str spec) ")\n"))
    dir))

(defn- workspace!
  []
  (let [root (temp-dir)]
    (write-module! root "alpha" "1.2.3" (spec-of :alpha/v1))
    (write-module! root "beta" "0.4.0" (spec-of :beta/v1))
    root))

(deftest discovers-every-module-without-configuration
  (let [root (workspace!)
        modules (module/discover root)]
    (is (= ["alpha" "beta"] (mapv :name modules)))
    (is (= ['tiny.generated.alpha 'tiny.generated.beta]
           (mapv :namespace modules)))
    (testing "a single-module repository is the same shape"
      (is (= ["alpha"]
             (mapv :name (module/discover (io/file root "modules" "alpha"))))))))

(deftest reads-the-emitted-spec-without-a-classpath
  (let [root (workspace!)
        [alpha] (module/discover root)]
    (is (= (spec-of :alpha/v1) (module/read-spec alpha)))
    (is (= "1.2.3" (module/version alpha)))))

(deftest missing-generation-fails-loudly-rather-than-resolving-stale
  (let [root (temp-dir)
        _ (spit (doto (io/file root "domain-gen.edn") io/make-parents)
                "{:namespace tiny.generated.never}\n")
        [module] (module/discover root)]
    (is (thrown? clojure.lang.ExceptionInfo (module/read-spec module)))))

(deftest a-module-may-name-the-file-of-its-spec
  (let [root (temp-dir)
        source (io/file root "src" "shop" "rules.clj")]
    (spit (io/file root "domain-gen.edn") "{:spec-file \"src/shop/rules.clj\"}\n")
    (testing "a file that is not there is named, and nothing speaks of generation"
      (let [error (try (module/read-spec (module/describe root))
                       (catch clojure.lang.ExceptionInfo error error))]
        (is (= :hive-domain.module/missing-spec (:error (ex-data error))))
        (is (str/includes? (str (ex-message error)) "src/shop/rules.clj"))
        (is (not (str/includes? (str (ex-message error)) "generated")))))
    (io/make-parents source)
    (spit source (str "(ns shop.rules)\n\n(def spec\n  \"The rules.\"\n  "
                      (pr-str (spec-of :shop/v1)) ")\n"))
    (is (= (spec-of :shop/v1) (module/read-spec (module/describe root))))
    (testing "the tasks read that file"
      (is (= [[]] (mapv :bad (verify/verify root)))))
    (testing "a file written by hand is no generated path"
      (is (not-any? #{(.getCanonicalFile source)}
                    (module/generated-paths (module/describe root)))))))

(deftest a-spec-file-is-a-relative-path-in-a-string
  (let [refusal (fn [named]
                  (let [root (temp-dir)]
                    (spit (io/file root "domain-gen.edn") (pr-str {:spec-file named}))
                    (try (module/read-spec (module/describe root))
                         nil
                         (catch Exception error error))))]
    (doseq [named ["/tmp/rules.clj" 'rules.clj]]
      (let [error (refusal named)]
        (is (= [:hive-domain.module/invalid-spec-file named]
               ((juxt :error :spec-file) (ex-data error))))
        (is (str/includes? (str (ex-message error)) ":spec-file"))
        (is (str/includes? (str (ex-message error)) (pr-str named))))))
  (testing "it may lead out of the module's directory"
    (let [root (temp-dir)
          inner (io/file root "module")]
      (.mkdirs inner)
      (spit (io/file root "rules.clj") (pr-str (list 'def 'spec (spec-of :shop/v1))))
      (spit (io/file inner "domain-gen.edn") (pr-str {:spec-file "../rules.clj"}))
      (is (= (spec-of :shop/v1) (module/read-spec (module/describe inner)))))))

(deftest a-module-may-set-the-limit-of-the-retry
  (let [options (fn [config]
                  (let [root (temp-dir)]
                    (spit (io/file root "domain-gen.edn") (pr-str config))
                    (module/prove-options (module/describe root))))]
    (is (= [{} {:retry-limit 0} {:retry-limit 2000}]
           (map options [{} {:retry-limit 0} {:retry-limit 2000 :namespace 'shop.rules}])))
    (doseq [limit [-1 1.5 "10"]]
      (let [error (try (options {:retry-limit limit}) nil
                       (catch clojure.lang.ExceptionInfo error error))]
        (is (= [:hive-domain.module/invalid-retry-limit limit]
               ((juxt :error :retry-limit) (ex-data error)))))))
  (testing "prove hands it to the prover"
    (let [seen (atom nil)]
      (with-redefs [module/read-spec (constantly (spec-of :shop/v1))
                    proof/prove! (fn [_ _ options]
                                   (reset! seen options)
                                   (throw (ex-info "enough" {})))]
        (is (thrown? clojure.lang.ExceptionInfo
                     (workspace/prove-module! {:name "shop" :config {:retry-limit 7}} {} {} {}))))
      (is (= {:retry-limit 7} @seen)))))

(deftest version-file-is-the-single-source-of-truth
  (let [root (workspace!)
        [alpha] (module/discover root)]
    (is (= "1.2.3" (module/sync-domain-version! alpha)))
    (is (str/includes? (slurp (io/file (:dir alpha) "domain-gen.edn"))
                       ":domain-version \"1.2.3\""))
    (testing "syncing is idempotent"
      (let [before (slurp (io/file (:dir alpha) "domain-gen.edn"))]
        (module/sync-domain-version! (module/describe (:dir alpha)))
        (is (= before (slurp (io/file (:dir alpha) "domain-gen.edn"))))))))

(deftest emits-typed-aliases-next-to-the-generated-spec
  (let [root (workspace!)
        [alpha] (module/discover root)
        {:keys [namespace aliases output-file]} (typed/emit! alpha)]
    (is (= 'tiny.generated.alpha.typed-anns namespace))
    (is (= 1 aliases))
    (let [source (slurp output-file)]
      (is (str/includes? source "(ns ^:typed.clojure tiny.generated.alpha.typed-anns"))
      (testing "aliases are re-homed onto simple names — the type's own qualifier
                is a proto package, not a Clojure namespace"
        (is (re-find #"typed\.clojure/defalias\s+Value\b" source))
        (is (not (str/includes? source "tiny/Value")))))
    (testing "emission is deterministic"
      (let [first-pass (slurp output-file)]
        (typed/emit! alpha)
        (is (= first-pass (slurp output-file)))))))

(deftest an-explicit-typed-anns-namespace-wins
  (is (= 'bazaar.domain.typed-anns
         (typed/target-namespace
          {:config {:namespace 'bazaar.domain.generated.v1
                    :typed-anns {:namespace 'bazaar.domain.typed-anns}}}))))

(deftest verify-rules-on-every-emitted-spec
  (let [root (workspace!)
        reports (verify/verify root)]
    (is (= ["alpha" "beta"] (mapv :module reports)))
    (is (empty? (verify/failed reports)))
    (is (= [1 1] (mapv :methods reports)))))

(deftest verify-fails-a-spec-hive-domain-rejects
  (let [root (temp-dir)]
    (write-module! root "broken" "0.1.0"
                   (assoc-in (spec-of :broken/v1)
                             [:operations :tiny/echo :methods]
                             [{:signature [:tiny/absent] :output :tiny/value}]))
    (let [reports (verify/verify root)]
      (is (= 1 (count (verify/failed reports))))
      (is (= :domain-spec (ffirst (:bad (first reports))))))))

(deftest a-module-selects-its-own-facets
  (let [root (workspace!)
        config (io/file root "modules" "alpha" "domain-gen.edn")]
    (spit config (str/replace (slurp config) #"\}\s*$" " :facets [:malli]}\n"))
    (let [[alpha beta] (verify/verify root)]
      (is (= [:malli] (:facets alpha)))
      (is (empty? (:bad alpha)))
      (testing "a module naming none keeps the full default selection"
        (is (= facet/default-selection (:facets beta)))))))

(deftest scaffolding-never-overwrites-existing-work
  (let [root (temp-dir)
        created (workspace/scaffold! root "acme" ["billing" "shipping"])
        paths (set (map #(.getName (io/file (:path %))) created))]
    (is (every? #(= :created (:status %)) created))
    (is (contains? paths "bb.edn"))
    (is (contains? paths "domain-gen.edn"))
    (is (.isFile (io/file root "modules" "billing" "domain-gen.edn")))
    (is (.isFile (io/file root "modules" "shipping" "deps.edn")))
    (testing "the scaffolded repository is discoverable by the same tasks"
      (is (= ["billing" "shipping"] (mapv :name (module/discover root)))))
    (testing "a second run keeps what is already there"
      (let [again (workspace/scaffold! root "acme" ["billing" "shipping"])]
        (is (every? #(= :kept (:status %)) again))))))

(deftest scaffolding-a-single-module-repository-puts-it-at-the-root
  (let [root (temp-dir)]
    (workspace/scaffold! root "solo" [])
    (is (.isFile (io/file root "domain-gen.edn")))
    (is (not (.exists (io/file root "modules"))))
    (is (= 1 (count (module/discover root))))))

(defn- buf?
  "True when buf is on PATH. `shell/sh` answers a map either way, so the exit
   status decides: a map is not a presence."
  []
  (zero? (:exit (shell/sh "sh" "-c" "command -v buf"))))

(defn- lint-scaffolded!
  "Scaffold a `billing` workspace, write `body` as its behaviour proto in the
   layout the scaffold promises (the package matches its directory, so
   PACKAGE_DIRECTORY_MATCH still holds), add `extra` files under the module's
   proto root, and run `buf lint` and `buf build` over it. Nothing is copied
   by hand: every hive-domain vocabulary file the proto imports must come from
   the scaffolder itself."
  [imports body extra]
  (let [root (temp-dir)
        _ (workspace/scaffold! root "acme" ["billing"])
        proto-dir (io/file root "modules" "billing" "proto")
        proto (io/file proto-dir "billing" "v1" "billing.proto")]
    (io/make-parents proto)
    (spit proto (str "syntax = \"proto3\";\n\npackage billing.v1;\n\n"
                     (apply str (map #(str "import \"" % "\";\n") imports))
                     "\n"
                     "message NoInput {\n}\n\n"
                     "message State {\n  string status = 1;\n}\n\n"
                     "service Machine {\n"
                     "  rpc Reset(NoInput) returns (State) {\n"
                     body
                     "  }\n}\n"))
    (doseq [[path text] extra]
      (spit (doto (io/file proto-dir path) io/make-parents) text))
    {:root root
     :lint (shell/sh "buf" "lint" :dir (str root))
     :build (shell/sh "buf" "build" "-o" "/dev/null" :dir (str root))}))

(deftest the-scaffolder-vendors-the-whole-proto-vocabulary
  (let [root (temp-dir)]
    (workspace/scaffold! root "acme" ["billing"])
    (testing "every vocabulary file is vendored once, at the shared proto root,
              byte for byte the repository's own proto tree"
      (doseq [path workspace/vocabulary-files]
        (is (= (slurp (io/file "proto" path))
               (slurp (io/file root "proto" path)))
            path)
        (is (not (.exists (io/file root "modules" "billing" "proto" path))) path)))
    (testing "the shared root is a buf module and on the module's proto path"
      (is (str/includes? (slurp (io/file root "buf.yaml")) "  - path: proto\n"))
      (is (= ["proto" "../../proto"]
             (:proto-paths (:config (first (module/discover root))))))))
  (testing "a single-module repository vendors into its own proto root"
    (let [root (temp-dir)]
      (workspace/scaffold! root "solo" [])
      (doseq [path workspace/vocabulary-files]
        (is (.isFile (io/file root "proto" path)) path))
      (is (= ["proto"] (:proto-paths (:config (first (module/discover root)))))))))

(deftest the-scaffolded-buf-yaml-lints-the-behaviour-style-clean
  (if-not (buf?)
    (println "SKIP: buf is not on PATH; the scaffolded buf.yaml was not measured")
    (let [{:keys [root lint build]}
          (lint-scaffolded! ["hive/domain/v1/options.proto"]
                            "    option (hive.domain.v1.guard) = \"true\";\n"
                            {})]
      (is (zero? (:exit lint)) (str (:out lint) (:err lint)))
      (is (zero? (:exit build)) (str (:out build) (:err build)))
      (testing "the six behaviour rules are off, and only those"
        (let [config (slurp (io/file root "buf.yaml"))]
          (is (str/includes? config "STANDARD"))
          (doseq [rule ["SERVICE_SUFFIX" "RPC_REQUEST_STANDARD_NAME"
                        "RPC_RESPONSE_STANDARD_NAME" "RPC_REQUEST_RESPONSE_UNIQUE"
                        "ENUM_ZERO_VALUE_SUFFIX" "PACKAGE_VERSION_SUFFIX"]]
            (is (str/includes? config rule))))))))

(deftest a-scaffolded-module-using-refinement-contracts-lints-clean
  (if-not (buf?)
    (println "SKIP: buf is not on PATH; the refinement vocabulary was not measured")
    (let [{:keys [lint build]}
          (lint-scaffolded! ["hive/domain/v1/options.proto"
                             "hive/domain/v1/refinement_options.proto"]
                            (str "    option (hive.domain.v1.refinement_contract) = {\n"
                                 "      pre: \"true\"\n"
                                 "      post: \"true\"\n"
                                 "    };\n"
                                 "    option (hive.domain.v1.refinement_tree) = \"reset-tree.json\";\n"
                                 "    option (hive.domain.v1.guard) = \"true\";\n")
                            {"billing/v1/reset-tree.json" "{\"stmt\": {\"skip\": {}}}\n"})]
      (testing "refinement_options.proto and the refinement.proto it imports
                both resolve: no \"imported file does not exist\""
        (is (zero? (:exit lint)) (str (:out lint) (:err lint)))
        (is (zero? (:exit build)) (str (:out build) (:err build)))))))

(deftest typed-emission-is-opt-in-when-sweeping
  (let [root (workspace!)]
    (testing "a sweep skips modules that do not declare :typed-anns — the emitted
              namespace loads typed.clj.runtime, which a repository shipping
              dependency-free spec data must opt into"
      (is (empty? (:results (workspace/run root ["typed"])))))
    (testing "naming a module emits for it regardless"
      (is (= 1 (count (:results (workspace/run root ["typed" "alpha"]))))))
    (testing "declaring :typed-anns opts the module into the sweep"
      (let [config (io/file root "modules" "beta" "domain-gen.edn")]
        (spit config (str/replace (slurp config) #"\}\s*$" " :typed-anns {}}\n")))
      (is (= ["beta"] (mapv :module (:results (workspace/run root ["typed"]))))))))

(deftest recife-emission-is-opt-in-when-sweeping
  (let [root (workspace!)]
    (testing "a sweep skips modules that do not declare :recife — the emitted
              namespace loads recife, which a repository shipping
              dependency-free spec data must opt into"
      (is (empty? (:results (workspace/run root ["recife"])))))
    (testing "a module with no machine emits nothing even when named"
      (is (empty? (:results (workspace/run root ["recife" "alpha"])))))))

(deftest prove-writes-a-bundle-under-the-module-output-directory
  (let [root (workspace!)
        [alpha] (module/discover root)
        stub {:prove (fn [_] {:status :error :error "none"})
              :verify (fn [_] false)}
        {:keys [file statuses audit]} (workspace/prove-module! alpha stub
                                                               {} {:versions {:hive-domain "t"}})
        bundle (evidence/read file)]
    (is (= (.getCanonicalPath
            (evidence/bundle-file (module/output-dir alpha) "alpha"))
           file))
    (is (= :current (evidence/status (module/read-spec alpha) bundle)))
    (is (= {:hive-domain "t"} (:versions bundle)))
    (is (= {} statuses))
    (is (empty? audit))))

(deftest prove-says-plainly-when-hive-ansatz-is-absent
  (let [root (workspace!)
        present? (try (some? (and (requiring-resolve 'hive-ansatz.adapters.ansatz/live-env)
                                  (requiring-resolve 'hive-ansatz.ports/prove!)))
                      (catch Throwable _ false))]
    (if present?
      (println "SKIP: hive-ansatz is on the classpath; the absent path was not measured")
      (let [output (with-out-str
                     (is (= 1 (:exit (workspace/run root ["prove"])))))]
        (is (str/includes? output "not on the classpath"))
        (is (not-any? #(str/ends-with? (.getName ^File %) ".evidence.edn")
                      (file-seq root)))))))

(defn- git!
  "Run git in `root`, throwing rather than letting a silent failure look like
   a clean worktree."
  [root & arguments]
  (let [{:keys [exit err] :as result} (apply shell/sh
                                             (concat arguments [:dir (str root)]))]
    (when-not (zero? exit)
      (throw (ex-info "git failed in a fixture"
                      {:command (vec arguments) :exit exit :err err})))
    result))

(deftest drift-is-judged-only-against-generated-paths
  (let [root (workspace!)]
    (git! root "git" "init" "-q")
    (git! root "git" "config" "user.email" "test@example.com")
    (git! root "git" "config" "user.name" "test")
    (git! root "git" "config" "commit.gpgsign" "false")
    (git! root "git" "add" "-A")
    (git! root "git" "commit" "-qm" "initial")
    (let [modules (module/discover root)
          paths (into []
                      (comp (mapcat module/generated-paths)
                            (map (partial #'workspace/relative-to (io/file root))))
                      modules)]
      (testing "a module's generated paths are its config and its output dir"
        (is (= #{"modules/alpha/domain-gen.edn" "modules/alpha/src-generated"
                 "modules/beta/domain-gen.edn" "modules/beta/src-generated"}
               (set paths))))
      (testing "an unrelated edit elsewhere in the worktree is not drift"
        (spit (io/file root "NOTES.md") "scratch\n")
        (is (str/blank? (#'workspace/git-porcelain root paths))))
      (testing "an edit to a generated spec is drift"
        (let [spec (module/spec-file (first modules))]
          (spit spec (str (slurp spec) "\n;; hand-edited\n"))
          (is (not (str/blank? (#'workspace/git-porcelain root paths)))))))))
