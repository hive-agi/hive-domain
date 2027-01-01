(ns hive-domain.workspace
  "One entry point for every DomainSpec repository task.

     clojure -M:domain gen      [module]   regenerate DomainSpec source
     clojure -M:domain typed    [module]   emit Typed Clojure alias namespaces
     clojure -M:domain adt      [module]   emit hive-dsl ADT namespaces
     clojure -M:domain recife   [module]   emit recife component namespaces
     clojure -M:domain protocols [module]  emit proto service port namespaces
     clojure -M:domain records  [module]   emit one record per message
     clojure -M:domain contracts [module]  emit port contract namespaces
     clojure -M:domain protojure [module]  run protoc-gen-clojure (Protojure wire code)
     clojure -M:domain tla      [module]   emit TLA+ modules and TLC configs
     clojure -M:domain prove    [module]   prove obligations, write the evidence bundle
     clojure -M:domain behaviour [module]  check each module's Quint behaviour entries
     clojure -M:domain verify             rule on every emitted spec
     clojure -M:domain monotone <base> <candidate> [waivers]
                                          fail when a bundle loses what its base established
     clojure -M:domain check              regenerate, then fail on git drift
     clojure -M:domain versions           show each module's released version
     clojure -M:domain new <name> [module ...]  scaffold a new repository

   Modules are DISCOVERED, not configured: any directory holding a
   domain-gen.edn is one, so a single-module repository and a `modules/*`
   workspace run the identical commands."
  (:require [clojure.java.io :as io]
            [clojure.java.shell :as shell]
            [clojure.string :as str]
            [hive-domain.emit.adt :as adt]
            [hive-domain.emit.tla :as tla]
            [hive-domain.emit.typed :as typed]
            [hive-domain.behaviour :as behaviour]
            [hive-domain.behaviour.quint :as quint]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.evidence.monotone :as monotone]
            [hive-domain.fs :as fs]
            [hive-domain.module :as module]
            [hive-domain.mutate :as mutate]
            [hive-domain.proof :as proof]
            [hive-domain.proto :as proto]
            [hive-domain.prove :as prove]
            [hive-domain.recife-port :as recife-port]
            [hive-domain.tools :as tools]
            [hive-domain.verify :as verify]
            [hive-domain.emit.contracts :as contracts]
            [hive-domain.emit.protocols :as protocols]
            ;; Loaded for their backend registration.
            [hive-domain.emit.protocols.native]
            [hive-domain.emit.protocols.port :as port]
            [hive-domain.emit.protocols.protoc :as protoc]
            [hive-domain.emit.protocols.protojure]
            [hive-domain.emit.records :as records]
            [hive-domain.emit.recife :as recife]
            [hive-domain.evidence.joint :as joint]
            [hive-domain.stage :as stage]
            [hive-domain.workspace.deps :as deps])
  (:import [java.io File]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn generate!
  "Regenerate one module in-process: protoc, DomainSpec source, editor config.

   Running here rather than shelling out per module means one JVM and no
   per-module alias — `transpile!` resolves every path against `:project-dir`."
  [module]
  (let [version (module/sync-domain-version! module)
        module (module/describe (:dir module))
        result (proto/transpile! (assoc (:config module)
                                        :project-dir (str (:dir module))))]
    {:module (:name module)
     :version version
     :namespace (:namespace result)
     :output-file (:output-file result)}))

(defn- modules-of
  [root module-name]
  (let [modules (module/discover root)]
    (when (empty? modules)
      (throw (ex-info "No module found — a module is a directory holding a domain-gen.edn"
                      {:error :hive-domain.workspace/no-modules
                       :root (str root)})))
    (module/select modules module-name)))

(defn- relative-to
  "`file` as a path relative to `root`, usable as a git pathspec."
  [^File root ^File file]
  (str (.relativize (.toPath (.getCanonicalFile root))
                    (.toPath (.getCanonicalFile file)))))

(defn- git-porcelain
  "`git status --porcelain` restricted to `paths`, or nil outside a repository."
  [root paths]
  (let [{:keys [exit out]} (apply shell/sh
                                  (concat ["git" "status" "--porcelain" "--"]
                                          paths
                                          [:dir (str root)]))]
    (when (zero? exit) out)))

;; -----------------------------------------------------------------------------
;; Scaffold
;; -----------------------------------------------------------------------------

(defn- git-url
  "The remote a git dependency checked out at `dir` was fetched from, without
   the credentials of an http one, or nil."
  [dir]
  (let [{:keys [exit out]} (shell/sh "git" "-C" (str dir) "config" "--get" "remote.origin.url")]
    (when (zero? exit)
      (not-empty (str/replace (str/trim out) #"^(https?://)[^/@]*@" "$1")))))

(defn- generator-coordinate
  "The coordinate a new repository names the running hive-domain by. A git
   dependency also needs the URL it was fetched from."
  []
  (let [{:git/keys [sha] :as coordinate} (tools/hive-domain-coordinate)
        url (when sha
              (git-url (.getParentFile (io/file (io/resource "hive_domain/tools.clj")))))]
    (cond-> (deps/known coordinate)
      url (assoc :git/url url))))

(def ^:private bb-template
  (str "{:min-bb-version \"1.3.0\"\n"
       "\n"
       " ;; Thin delegation — the logic lives in hive-domain.workspace so every\n"
       " ;; DomainSpec repository behaves identically.\n"
       " :tasks\n"
       " {:requires ([babashka.process :refer [shell]])\n"
       "\n"
       "  gen      {:doc \"Regenerate every module (or one: bb gen <module>).\"\n"
       "            :task (apply shell \"clojure -M:domain gen\" *command-line-args*)}\n"
       "  typed    {:doc \"Emit Typed Clojure alias namespaces.\"\n"
       "            :task (apply shell \"clojure -M:domain typed\" *command-line-args*)}\n"
       "  protocols {:doc \"Emit proto service port namespaces (--backend native|protojure).\"\n"
       "            :task (apply shell \"clojure -M:domain protocols\" *command-line-args*)}\n"
       "  verify   {:doc \"Rule on every emitted DomainSpec.\"\n"
       "            :task (shell \"clojure -M:domain verify\")}\n"
       "  check    {:doc \"Regenerate and fail if committed output drifted.\"\n"
       "            :task (shell \"clojure -M:domain check\")}\n"
       "  versions {:doc \"Show each module's released version.\"\n"
       "            :task (shell \"clojure -M:domain versions\")}\n"
       "  lint     {:doc \"buf lint across the workspace.\"\n"
       "            :task (shell \"buf lint\")}\n"
       "  breaking {:doc \"buf breaking against main — wire compatibility gate.\"\n"
       "            :task (shell \"buf breaking --against .git#branch=main\")}}}\n"))

(def ^:private gitignore-template
  (str ".cpcache/\n"
       ".clj-kondo/.cache/\n"
       ".lsp/.cache/\n"
       "target/\n"
       ".nrepl-port\n"
       "local.deps.edn\n"))

(defn- buf-template
  "The scaffolded buf.yaml.

   STANDARD, less the six rules the behaviour style cannot satisfy: a service
   carrying behaviour options IS a machine, so it is named for the machine and
   not `*Service`, one shared `NoInput`/`State` pair stands in for every RPC's
   own request and response, a status enum's zero is a real state, and the
   package carries no version because the domain version is the module's
   VERSION. Everything else in STANDARD still applies, and one of them decides
   the layout: a package must match its directory, so a file under
   `proto/<module>/v1/` is packaged `<module>.v1`, and each proto directory is
   a buf module of its own. See \"buf lint and the behaviour style\" in
   doc/reference.md."
  [roots]
  (str "version: v2\n"
       "modules:\n"
       (apply str (map #(str "  - path: " % "\n") roots))
       "lint:\n"
       "  use:\n"
       "    - STANDARD\n"
       "  except:\n"
       "    # A service carrying behaviour options IS a machine: its RPCs are\n"
       "    # the transitions, so it is named for the machine.\n"
       "    - SERVICE_SUFFIX\n"
       "    # One shared NoInput/State pair stands in for every RPC's own\n"
       "    # request and response: neither is unique to one RPC nor named for\n"
       "    # it.\n"
       "    - RPC_REQUEST_STANDARD_NAME\n"
       "    - RPC_RESPONSE_STANDARD_NAME\n"
       "    - RPC_REQUEST_RESPONSE_UNIQUE\n"
       "    # A status enum's zero is a real state, not UNSPECIFIED, and the\n"
       "    # package version is the module's VERSION file.\n"
       "    - ENUM_ZERO_VALUE_SUFFIX\n"
       "    - PACKAGE_VERSION_SUFFIX\n"
       "breaking:\n"
       "  use:\n"
       "    - FILE\n"))

(defn- domain-gen-template
  "A module's domain-gen.edn. A module of a `modules/*` workspace also reads the
   repository's shared `proto` root, where the hive-domain vocabulary is
   vendored once (see `vendor-vocabulary!`)."
  [name module multi?]
  (str "{:project-dir \".\"\n"
       " :proto-paths [\"proto\"" (when multi? " \"../../proto\"") "]\n"
       " :files [\"" module "/v1/" module ".proto\"]\n"
       " :namespace " name ".domain.generated." module "\n"
       " :output-dir \"src-generated\"\n"
       " :domain-id :" module "/v1\n"
       " :domain-version \"0.1.0\"\n"
       " :kondo-export {:group \"" name "\"\n"
       "                :artifact \"" module "-domain\"\n"
       "                :resources-dir \"resources\"}}\n"))

(def vocabulary-files
  "The hive-domain proto vocabulary a module may import, as paths under a
   proto root, in import order. `options.proto` is the behaviour vocabulary;
   `refinement_options.proto` is the opt-in refinement vocabulary and imports
   `refinement.proto`. The scaffolder vendors all three, so a module that
   imports either one resolves every file it transitively needs. The jar
   carries them under `hive_domain/proto/`, the same bytes as the repository's
   `proto/` tree."
  ["hive/domain/v1/options.proto"
   "hive/domain/v1/refinement.proto"
   "hive/domain/v1/refinement_options.proto"])

(defn vocabulary-source
  "The bytes of vocabulary file `path` (one of `vocabulary-files`) as text,
   read from the classpath resource `hive_domain/proto/<path>`."
  [path]
  (if-let [resource (io/resource (str "hive_domain/proto/" path))]
    (slurp resource)
    (throw (ex-info "hive-domain proto vocabulary missing from the classpath"
                    {:error :hive-domain.workspace/missing-vocabulary
                     :path path}))))

(defn- write-missing!
  "Write `content` to `file` only when it does not exist. Scaffolding must never
   overwrite work already in the repository."
  [^File file content]
  (if (.exists file)
    {:path (.getPath file) :status :kept}
    {:path (fs/write-text! file content) :status :created}))

(defn- vendor-vocabulary!
  "Vendor every `vocabulary-files` entry under `proto-root`, keeping a file
   already there. Every file is written, not only `options.proto`: a module
   that imports `refinement_options.proto` needs `refinement.proto` too, and
   `buf lint` refuses an import it cannot resolve."
  [^File proto-root]
  (mapv #(write-missing! (io/file proto-root %) (vocabulary-source %))
        vocabulary-files))

(defn scaffold!
  "Write a DomainSpec repository skeleton under `root`.

   With no module names the repository is single-module and its domain-gen.edn
   sits at the root; otherwise each name becomes `modules/<name>`. The scaffolded
   `buf.yaml` names each module's `proto` directory as a buf module, so the
   package of a file (which must match its directory) stays clear of the path
   above it.

   The hive-domain proto vocabulary (`vocabulary-files`) is vendored once, in
   the repository's `proto` directory: in a single-module repository that is
   the module's own proto root; in a workspace it is a buf module of its own,
   which every module's domain-gen.edn also reads, so a file is never
   contained in two buf modules."
  [root name module-names]
  (let [root (io/file root)
        coordinate (generator-coordinate)
        modules (if (seq module-names) module-names [name])
        multi? (boolean (seq module-names))
        module-roots (mapv #(str (when multi? (str "modules/" % "/")) "proto") modules)
        proto-roots (if multi? (into ["proto"] module-roots) module-roots)]
    (-> [(write-missing! (io/file root "deps.edn") (deps/root-deps coordinate))
         (write-missing! (io/file root "bb.edn") bb-template)
         (write-missing! (io/file root ".gitignore") gitignore-template)
         (write-missing! (io/file root "buf.yaml") (buf-template proto-roots))]
        (into (vendor-vocabulary! (io/file root "proto")))
        (into
         (mapcat
          (fn [module]
            (let [dir (if multi? (io/file root "modules" module) root)]
              [(write-missing! (io/file dir "domain-gen.edn")
                               (domain-gen-template name module multi?))
               (write-missing! (io/file dir "VERSION") "0.1.0\n")
               (when multi?
                 (write-missing! (io/file dir "deps.edn") (deps/module-deps coordinate)))
               (write-missing! (io/file dir "proto" module "v1" ".gitkeep") "")]))
          modules)))))

;; -----------------------------------------------------------------------------
;; Tasks
;; -----------------------------------------------------------------------------

(defn- run-gen
  [root module-name]
  (let [results (mapv generate! (modules-of root module-name))]
    (doseq [{:keys [module version namespace]} results]
      (println (format "── %-24s %-10s %s" module version namespace)))
    {:results results :exit 0}))

(defn- run-typed
  "Emit Typed Clojure aliases.

   Naming a module emits for it unconditionally. Sweeping every module emits
   only for those whose domain-gen.edn declares `:typed-anns` — the emitted
   namespace requires typed.clj.runtime at load, which a repository shipping
   dependency-free spec data must opt into rather than inherit."
  [root module-name]
  (let [selected (modules-of root module-name)
        targets (if module-name
                  selected
                  (filterv #(contains? (:config %) :typed-anns) selected))
        results (mapv typed/emit! targets)]
    (doseq [{:keys [module aliases namespace]} results]
      (println (format "── %-24s %3d aliases  %s" module aliases namespace)))
    (when (and (nil? module-name) (empty? targets))
      (println "── no module declares :typed-anns — skipping typed emission"))
    {:results results :exit 0}))

(defn- run-adt
  "Emit hive-dsl ADT namespaces.

   Naming a module emits for it unconditionally. Sweeping every module emits
   only for those whose domain-gen.edn declares `:adt` — the emitted namespace
   requires hive-dsl at load, which a repository shipping dependency-free spec
   data must opt into rather than inherit."
  [root module-name]
  (let [selected (modules-of root module-name)
        targets (if module-name
                  selected
                  (filterv #(contains? (:config %) :adt) selected))
        results (mapv adt/emit! targets)]
    (doseq [{:keys [module sums namespace]} results]
      (println (format "── %-24s %3d sums  %s" module sums namespace)))
    (when (and (nil? module-name) (empty? targets))
      (println "── no module declares :adt — skipping ADT emission"))
    {:results results :exit 0}))

(defn- run-recife
  "Emit recife component namespaces.

   Naming a module emits for it unconditionally. Sweeping every module emits
   only for those whose domain-gen.edn declares `:recife` — the emitted
   namespace requires recife at load, which a repository shipping
   dependency-free spec data must opt into rather than inherit."
  [root module-name]
  (let [selected (modules-of root module-name)
        targets (if module-name
                  selected
                  (filterv #(contains? (:config %) :recife) selected))
        results (into [] (mapcat recife/emit!) targets)]
    (doseq [{:keys [module components namespace]} results]
      (println (format "── %-24s %3d components  %s"
                       module components namespace)))
    (when (empty? results)
      (println (if (seq targets)
                 "── no module declares a machine — nothing to emit"
                 "── no module declares :recife — skipping component emission")))
    {:results results :exit 0}))

(defn- run-tla
  "The `tla` task: print each machine as a TLA+ module and TLC config.
   The printed module does not know terminal states: its config always sets
   CHECK_DEADLOCK TRUE, so TLC reports a declared `:terminal` end as a
   deadlock. The recife path (`recife` task) honours `:terminal`."
  [root module-name]
  (let [selected (modules-of root module-name)
        targets (if module-name
                  selected
                  (filterv #(contains? (:config %) :tla) selected))
        results (into [] (mapcat tla/emit!) targets)]
    (doseq [{:keys [module machine status reason output-file config-file]} results]
      (if (= :unsupported status)
        (println (format "── %-24s %s refused: %s" module machine reason))
        (println (format "── %-24s %s  %s" module output-file config-file))))
    (when (empty? results)
      (println (if (seq targets)
                 "── no module declares a machine — nothing to emit"
                 "── no module declares :tla — skipping TLA+ emission")))
    {:results results
     :exit (if (some #(= :unsupported (:status %)) results) 1 0)}))

(defn- parse-protocols-args
  "The `[module backend]` a `protocols` invocation names.

   `--backend <id>` (or `--backend=<id>`) selects the backend; the first bare
   argument is the module. Either may be omitted."
  [arguments]
  (loop [args (seq arguments) module nil backend nil]
    (if-let [arg (first args)]
      (cond
        (= arg "--backend") (recur (nnext args) module (second args))
        (str/starts-with? arg "--backend=")
        (recur (next args) module (subs arg (count "--backend=")))
        (nil? module) (recur (next args) arg backend)
        :else (recur (next args) module backend))
      [module backend])))

(defn- run-protocols
  "Emit one Clojure namespace of ports from a module's proto services.

   Naming a module emits for it unconditionally; the backend is `native`
   unless `--backend protojure` (or the module's `:protocols :backend`) says
   otherwise. Sweeping every module emits only for those whose domain-gen.edn
   declares `:protocols` -- the emitted namespace is a sibling of the spec and
   a repository opts in rather than inheriting one per service."
  [root module-name backend]
  (let [selected (modules-of root module-name)
        targets (if module-name
                  selected
                  (filterv #(contains? (:config %) :protocols) selected))
        opts (cond-> {} backend (assoc :backend (keyword backend)))
        results (mapv #(protocols/emit! % opts) targets)]
    (doseq [{:keys [module namespace backend services]} results]
      (println (format "\u2500\u2500 %-24s %-10s %3d services  %s"
                       module (name backend) services namespace)))
    (when (and (nil? module-name) (empty? targets))
      (println "\u2500\u2500 no module declares :protocols \u2014 skipping protocol emission"))
    {:results results :exit 0}))

(defn- run-sibling
  "Emit one opt-in sibling namespace per module through `emit!`.

   Naming a module emits for it unconditionally; a sweep emits only for the
   modules whose domain-gen.edn declares `config-key`. `count-key` names the
   count the summary line reports, labelled `noun`."
  [root module-name {:keys [emit! config-key count-key noun]}]
  (let [selected (modules-of root module-name)
        targets (if module-name
                  selected
                  (filterv #(contains? (:config %) config-key) selected))
        results (mapv emit! targets)]
    (doseq [{:keys [module namespace] :as result} results]
      (println (format "── %-24s %3d %s  %s"
                       module (get result count-key) noun namespace)))
    (when (and (nil? module-name) (empty? targets))
      (println (format "── no module declares %s — skipping" config-key)))
    {:results results :exit 0}))

(defn- run-records
  "Emit one record per message, in a sibling namespace of the spec."
  [root module-name]
  (run-sibling root module-name {:emit! records/emit!
                                 :config-key :records
                                 :count-key :records
                                 :noun "records"}))

(defn- run-contracts
  "Emit the port contracts: the checked decorators, the function-map ports and
   the dispatch multimethods, over the ports `protocols` emits."
  [root module-name]
  (run-sibling root module-name {:emit! contracts/emit!
                                 :config-key :contracts
                                 :count-key :services
                                 :noun "services"}))

(defn protojure-module!
  "Run protoc-gen-clojure over `module`'s protos through `runner`.

   The generated wire namespaces go to `:protojure :output-dir` (default
   `src-protojure`) under the module, apart from `src-generated`: they require
   protojure at load, which the dependency-free spec data must never do.
   `:protojure` may also name `:plugin` and `:modes`. Returns the runner's
   result with `:module` and `:output-dir`."
  [runner {:keys [config] :as module}]
  (let [settings (:protojure config)
        out (or (:output-dir settings) "src-protojure")]
    (assoc (port/run-protoc runner (cond-> {:proto-paths (:proto-paths config)
                                            :files (:files config)
                                            :out out}
                                     (:plugin settings) (assoc :plugin (:plugin settings))
                                     (:modes settings) (assoc :modes (:modes settings))))
           :module (:name module)
           :output-dir out)))

(defn- run-protojure
  "Generate Protojure's wire namespaces (message serdes, gRPC server and
   client) for the selected modules. Naming a module runs for it
   unconditionally; a sweep runs only for modules that declare `:protojure`.
   A failure that is a known limit of the plugin is reported as that limit."
  [root module-name]
  (let [selected (modules-of root module-name)
        targets (if module-name
                  selected
                  (filterv #(contains? (:config %) :protojure) selected))
        results (mapv #(protojure-module! (protoc/shell-runner (str (:dir %))) %)
                      targets)]
    (doseq [{:keys [module exit files output-dir] :as result} results]
      (if (zero? exit)
        (println (format "── %-24s %3d files  %s" module (count files) output-dir))
        (println (format "── %-24s refused: %s" module (protoc/explain result)))))
    (when (and (nil? module-name) (empty? targets))
      (println "── no module declares :protojure — skipping"))
    {:results results
     :exit (if (every? (comp zero? :exit) results) 0 1)}))

(defn- schemas-emitter
  "`hive-domain.emit.hive-schemas/emit!`, or nil when hive-schemas is absent.

   Resolved at CALL time rather than required at the top of this namespace:
   rendering plans needs hive-schemas.emit on the classpath, and hive-domain's
   own core must stay loadable without it."
  []
  (tools/resolve-port 'hive-domain.emit.hive-schemas/emit!))

(defn- run-schemas
  "Emit hive-schemas verification suites.

   Naming a module emits for it unconditionally. Sweeping every module emits
   only for those whose domain-gen.edn declares `:hive-schemas` — the emitted
   namespace requires hive-schemas.test at load, which a repository shipping
   dependency-free spec data must opt into rather than inherit."
  [root module-name]
  (if-let [emit! (schemas-emitter)]
    (let [selected (modules-of root module-name)
          targets  (if module-name
                     selected
                     (filterv #(contains? (:config %) :hive-schemas) selected))
          results  (mapv emit! targets)]
      (doseq [{:keys [module plans namespace]} results]
        (println (format "── %-24s %3d plans  %s" module plans namespace)))
      (when (empty? results)
        (println "── no module declares :hive-schemas — skipping suite emission"))
      {:results results :exit 0})
    (do (println "── hive-schemas is not on the classpath — add it to run this task")
        {:exit 1})))

(defn ansatz-ports
  "The ports of `proof/ansatz-backend` bound to a live hive-ansatz and Ansatz
   kernel, storing artifacts content-addressed under `store`; nil when
   hive-ansatz or the kernel is not on the classpath. See
   `hive-domain.tools/ansatz-ports`."
  [^File store]
  (tools/ansatz-ports store))

(defn tool-versions
  "Versions of the tools whose output a bundle records; nil where unknown. See
   `hive-domain.tools/tool-versions`."
  []
  (tools/tool-versions))

(defn- status-counts
  [bundle]
  (frequencies
   (concat (map :status (vals (:laws bundle)))
           (mapcat (fn [{:keys [invariants liveness]}]
                     (map :status (concat (vals invariants) (vals liveness))))
                   (vals (:machines bundle))))))

(defn- module-bundle
  "The evidence bundle of `module`'s proven `artifact` with the `gathered` data."
  [module artifact gathered]
  (evidence/bundle artifact
                   (cond-> (assoc gathered :module (:name module))
                     (contains? (:config module) :tla)
                     (assoc :tla-refusals (tla/refusals artifact)))))

(def ^:private slowest-shown
  "How many of the slowest obligations a prove run names."
  5)

(defn- write-result!
  "Write `bundle` for `module` and answer what a prove run reports of it."
  [module artifact bundle]
  (let [file (evidence/bundle-file (module/output-dir module) (:name module))]
    (assoc (evidence/run-verdict-report (:domain artifact) bundle)
           :module (:name module) :file (evidence/write! file bundle)
           :statuses (status-counts bundle) :audit (evidence/audit bundle)
           :failures (:failures bundle []) :tla-refusals (:tla-refusals bundle [])
           :open (vec (joint/open-lines bundle))
           :without-evidence (evidence/without-evidence bundle)
           :invariants (mapv :status (mapcat (comp vals :invariants) (vals (:machines bundle))))
           :equivalent (count (mapcat :equivalent (vals (:mutants bundle))))
           :below (filterv #(= :fail (:verdict %)) (:assurance bundle))
           :slowest (proof/slowest (:proofs artifact) slowest-shown)
           :overruns (proof/overruns (:proofs artifact)))))

(defn- module-limits
  "The stage limits `module` declares under `:limits`, over the defaults."
  [module]
  (stage/limits (:limits (:config module))))

(defn prove-module!
  "Compile `module`, discharge obligations, and write its evidence bundle.
   `ports` and `data` feed `prove/gather`. When `:tla` is requested, check
   renderability without writing a model or claiming TLC evidence.

   Every stage runs under a bound (`hive-domain.stage`), which `:limits` in the
   module's config overrides. A stage past its bound leaves its obligation or
   its machine without a verdict and the bundle is written with the rest;
   `:overruns` lists each one. Only a compile or a bundle assembly past its
   bound leaves nothing to write: the verdict is then `:timeout`."
  [module backend ports data]
  (let [overruns (atom [])
        stages {:limits (module-limits module) :on-overrun #(swap! overruns conj %)}]
    (try
      (let [artifact (-> (stage/run stages :compile
                                    #(domain/compile-domain (module/read-spec module)
                                                            (module/compile-options module)))
                         (proof/prove! backend (module/prove-options module)))
            gathered (prove/gather artifact (assoc ports :stages stages) data)
            bundle (stage/run stages :bundle #(module-bundle module artifact gathered))]
        (update (write-result! module artifact bundle) :overruns into @overruns))
      (catch clojure.lang.ExceptionInfo error
        (when-not (stage/overrun-of error) (throw error))
        {:module (:name module) :verdict :timeout :overruns @overruns}))))

(defn- certificate-store
  ^File [module]
  (io/file (module/output-dir module) "certificates"))

(defn- prove-ports
  "The runners a prove run feeds its bundle from: the model checker (recife
   through hive-recife, resolved, or unavailable) and the guard-mutant checker."
  []
  {:model-check (recife-port/port) :mutants mutate/unjustified})

(defn- subject-line
  "One line naming a subject of a failing assurance row and what it needed
   against what it reached."
  [{:keys [subject required reached]}]
  (format "   %s requires %s, reached %s"
          (pr-str subject) (name required) (name reached)))

(defn- overrun-line
  "One line for the obligations or machines that overran one `stage`."
  [[{:keys [stage limit-ms]} reports]]
  (let [subject #(or (:transition %) (:law %) (:machine %))]
    (format "TIMED OUT: %d at stage %s, limit %d ms%s%s"
            (count reports) (name stage) limit-ms
            (if-let [subjects (seq (keep subject (take slowest-shown reports)))]
              (str ": " (pr-str (vec subjects))) "")
            (if (some (comp false? :stopped?) reports) " (still running)" ""))))

(defn- print-timing
  "What ran past its bound, by stage, and then the slowest obligations."
  [{:keys [overruns slowest]}]
  (when (seq overruns)
    (run! #(println (str "   " (overrun-line %)))
          (group-by #(select-keys % [:stage :limit-ms]) overruns))
    (doseq [{:keys [id elapsed-ms status]} slowest]
      (println (format "   slowest: %d ms %s %s" elapsed-ms (pr-str id) (name status))))))

(defn- print-premise-findings
  "One line per law of `findings`, law id -> why, or one line saying the bundle
   has no such record."
  [label findings]
  (if (= :not-judged findings)
    (println (str "   " label ": no premise record"))
    (doseq [[id why] (sort-by key findings)]
      (println (str "   " label ":") id (pr-str why)))))

(defn- print-prove-result
  [{:keys [module file statuses failures equivalent below tla-refusals open
           vacuous-premises unknown-premises] :as result}]
  (println (format "── %-24s %s  %s" module (or file "no bundle written") (pr-str statuses)))
  (print-timing result)
  (when (seq failures)
    (println (format "   %d failure(s): %s" (count failures)
                     (pr-str (frequencies (map :reason failures))))))
  (print-premise-findings "Empty law" vacuous-premises)
  (print-premise-findings "Premise not judged" unknown-premises)
  (doseq [row tla-refusals] (println "   TLA+ refused:" (pr-str row)))
  (doseq [line open] (println (str "   " line)))
  (doseq [row below] (println (subject-line row)))
  (when (pos? (or equivalent 0))
    (println (format "   %d surviving mutant(s) equivalent modulo stuttering, not failures"
                     equivalent))))

(defn- prove-exit
  "0 when every result's bundle is `:verified` by `evidence/run-verdict`, else 1.
   A subject below its declared `:assurance` and a stale assurance record are
   both non-`:verified` verdicts, so both exit non-zero."
  [results]
  (if (every? (comp #{:verified} :verdict) results) 0 1))

(defn- premise-counts
  "How many laws of `results` are empty and how many premises were not judged,
   as the tail of a line; empty when there are none. A module whose bundle has
   no such record is counted apart, never as zero."
  [results]
  (let [recorded (fn [k] (transduce (comp (map k) (filter map?) (map count)) + results))
        empty-laws (recorded :vacuous-premises)
        unknown (recorded :unknown-premises)
        silent (count (filter #(some #{:not-judged} ((juxt :vacuous-premises :unknown-premises) %))
                              results))]
    (str (when (pos? (+ empty-laws unknown))
           (format "; %d laws are empty, %d premises not judged" empty-laws unknown))
         (when (pos? silent)
           (format "; %d module(s) without a premise record" silent)))))

(defn- open-law-line
  "One line naming a law of `module` without evidence, the machines it is open on
   when machines list it, and the reason."
  [module {:keys [law machines reason]}]
  (str "NO EVIDENCE " module ": " law
       (when (seq machines) (str " on " (str/join " " machines)))
       " " reason))

(defn- print-prove-verdict
  "The closing lines of a prove run, the ones a CI log shows last: one line per
   module that failed, naming the verdict and the failure reasons, then one
   line per unsatisfied assurance requirement naming its subject. When every
   module is verified, one line that also counts the machine invariants that
   are not `:proven` and what the premises leave open (`premise-counts`).
   Then one line per law without evidence (`open-law-line`). An open law fails
   no run by itself."
  [results]
  (doseq [{:keys [module verdict failures]} results
          :when (not= :verified verdict)]
    (println (format "FAILED %s: %s %s" module (name verdict)
                     (pr-str (frequencies (map :reason failures))))))
  (doseq [{:keys [module below]} results
          row below]
    (println (format "BELOW ASSURANCE %s: %s requires %s, reached %s"
                     module (pr-str (:subject row))
                     (name (:required row)) (name (:reached row)))))
  (when (every? (comp #{:verified} :verdict) results)
    (let [statuses (mapcat :invariants results)
          unproven (count (remove #{:proven} statuses))]
      (println (str (format "OK %d module(s) verified" (count results))
                    (when (pos? unproven)
                      (format "; %d of %d machine invariants not proven"
                              unproven (count statuses)))
                    (premise-counts results)))))
  (doseq [{:keys [module without-evidence]} results
          open without-evidence]
    (println (open-law-line module open))))

(defn- prove-selected!
  [selected backends]
  (let [versions (tool-versions)
        ports (prove-ports)
        results (mapv #(prove-module! %1 %2 ports {:versions versions}) selected backends)]
    (run! print-prove-result results)
    (print-prove-verdict results)
    {:results results
     :exit (prove-exit results)}))

(defn- run-prove
  "Prove every selected module and write its evidence bundle. The backend is
   resolved from hive-ansatz at call time; when it is absent the task says so,
   writes nothing and exits 1. A tool that is absent (TLC) is recorded in the
   bundle as unavailable, never as a pass."
  [root module-name]
  (let [selected (modules-of root module-name)
        backends (mapv #(some-> (ansatz-ports (certificate-store %))
                                (proof/ansatz-backend (:limits (:config %))))
                       selected)]
    (if (some nil? backends)
      (do (println "── hive-ansatz and the Ansatz kernel are not on the classpath"
                   "— add them to run the prove task")
          (println "── without them no proof artifact is checked at all: nothing is"
                   "written and nothing is stamped :proven")
          {:exit 1})
      (prove-selected! selected backends))))

(defn- run-verify
  [root]
  (let [reports (verify/verify root)
        failed (verify/failed reports)]
    (doseq [report reports]
      (println (verify/report-line report)))
    (println)
    (println (format "%d modules, %d types, %d failing"
                     (count reports)
                     (reduce + (map #(or (:types %) 0) reports))
                     (count failed)))
    {:results reports :exit (if (seq failed) 1 0)}))

(defn- behaviour-line
  "One printed line per verdict: the state, the check id, what the tool said,
   what the entry expected and how long it took. A line is never silent about a
   check that did not run."
  [verdict expect]
  (format "%-9s %-12s %-9s expected %-9s %6dms %s"
          (if (:ok? verdict) "OK" "FAIL")
          (some-> (:id verdict) name)
          (some-> (:verdict verdict) name)
          (or (some-> expect name) "-")
          (or (:wall-ms verdict) 0)
          (or (:detail verdict) "")))

(defn- print-verdict
  "Print one verdict as a line. An `:unavailable` verdict keeps its own word:
   the tool was absent, which is neither a pass nor a failed check."
  [verdict expect]
  (let [line (behaviour-line verdict expect)]
    (println (if (= :unavailable (:verdict verdict))
               (str/replace line #"^FAIL\s+FAIL" "UNAVAILABLE FAIL")
               line))))

(defn- print-outcome
  "Print one entry's outcome: a typecheck when there is one, its checks, and the
   entry's own detail when it has no check to print one against."
  [outcome expect-of]
  (when-let [typecheck (:typecheck outcome)]
    (println (behaviour-line typecheck :holds)))
  (doseq [verdict (:results outcome)]
    (print-verdict verdict (expect-of (:id verdict))))
  (when (and (:detail outcome) (empty? (:results outcome)))
    (let [unavailable? (= :unavailable (:verdict outcome))]
      (println (format "%-9s %-12s %-9s expected %-9s %6dms %s"
                       (cond unavailable? "UNAVAILABLE"
                             (:ok? outcome) "OK"
                             :else "FAIL")
                       "entry"
                       (if unavailable? "unavailable" (if (:ok? outcome) "ok" "failed"))
                       "-" 0 (:detail outcome))))))

(defn- run-check
  "Regenerate, then fail when any generated path differs from what is committed."
  [root]
  (run-gen root nil)
  (run-typed root nil)
  (run-adt root nil)
  (run-protocols root nil nil)
  (run-records root nil)
  (run-contracts root nil)
  (let [paths (into []
                    (comp (mapcat module/generated-paths)
                          (map (partial relative-to (io/file root)))
                          (distinct))
                    (module/discover root))]
    (if-let [status (git-porcelain root paths)]
      (if (str/blank? status)
        (do (println "✔ generated output is in sync") {:exit 0})
        (do (println "✘ generated output drifted — commit the regeneration:")
            (println status)
            {:exit 1}))
      (do (println "✘ not a git repository — cannot check for drift") {:exit 1}))))

(defn- run-behaviour
  "Check every selected module's `:behaviour` entries and fail on any unmet one.

   The task only DISPATCHES: each notation resolves its own tool and grades its
   own entries, so a second notation is never reported as a missing quint. A
   verdict of `:unavailable` prints as UNAVAILABLE and an unknown notation's
   `:default` error prints as a FAIL line; both exit 1.

   A module with no `:behaviour` key prints nothing and is ok, so a repository
   that has not written behaviour yet is not red.

   `env` is the environment the notations resolve their tools in; nil reads the
   real one."
  [root module-name & [env]]
  (let [selected (modules-of root module-name)
        pending (into []
                      (comp (mapcat (fn [module]
                                      (map #(vector module %) (:behaviour (:config module)))))
                            (filter second))
                      selected)]
    (if (empty? pending)
      (do (println "── no module declares :behaviour — nothing to check") {:exit 0})
      (let [outcomes
            (mapv (fn [[module entry :as pair]]
                    (let [expect-of (into {} (map (juxt :id :expect)) (:checks entry))
                          outcome (behaviour/check-behaviour
                                   entry (cond-> {:runner quint/run-process!
                                                  :module-dir (str (:dir module))}
                                           env (assoc :env env)))]
                      (println (format "── %s/%s main %s"
                                       (:name module) (or (:file entry) "-")
                                       (or (:main entry) "-")))
                      (print-outcome outcome expect-of)
                      [pair outcome]))
                  pending)]
        {:results (mapv second outcomes)
         :exit (if (every? (comp :ok? second) outcomes) 0 1)}))))

(defn- run-versions
  [root]
  (doseq [module (module/discover root)]
    (println (format "%-24s %s" (:name module) (module/version module))))
  {:exit 0})

(defn- run-new
  [root arguments]
  (if-let [name (first arguments)]
    (do (doseq [{:keys [path status]} (remove nil? (scaffold! root name (rest arguments)))]
          (println (format "%-8s %s" (clojure.core/name status) path)))
        (println)
        (println "Next: write your .proto files, then `clojure -M:domain gen`.")
        {:exit 0})
    (do (println "Usage: clojure -M:domain new <name> [module ...]") {:exit 1})))

(defn- print-regression
  [label {:keys [subject was now reason]}]
  (println (format "%s %s: %s -> %s%s" label (pr-str subject) (name was) (name now)
                   (if reason (str "  (" reason ")") ""))))

(defn- run-monotone
  "Compare the bundle in `candidate` against the bundle in `base`, two files
   the caller names (the first run has no base, so there is no default), under
   the waivers in `waivers-file`, which the caller reads at the base revision.
   Exits 1 when a subject established at the base is lost without a waiver."
  [_root [base candidate waivers-file]]
  (if-not (and base candidate)
    (do (println "Usage: clojure -M:domain monotone <base-bundle> <candidate-bundle> [base-waivers]")
        {:exit 1})
    (let [base-bundle (evidence/read base)
          candidate-bundle (evidence/read candidate)]
      (if-not (and base-bundle candidate-bundle)
        (do (println "\u2718 no bundle at" (if base-bundle candidate base)) {:exit 1})
        (let [{:keys [ok? lost justified] :as result}
              (monotone/compare-bundles base-bundle candidate-bundle
                                        (monotone/read-waivers waivers-file))]
          (run! #(print-regression "WAIVED" %) justified)
          (run! #(print-regression "LOST" %) lost)
          (println (if ok?
                     (format "OK nothing established at the base is lost (%d waived)"
                             (count justified))
                     (format "FAILED %d subject(s) lost without a waiver held at the base"
                             (count lost))))
          {:results result :exit (if ok? 0 1)})))))

(def ^:private usage
  (str "Usage: clojure -M:domain <task>\n\n"
       "  gen      [module]            regenerate DomainSpec source\n"
       "  typed    [module]            emit Typed Clojure alias namespaces\n"
       "  adt      [module]            emit hive-dsl ADT namespaces\n"
       "  recife   [module]            emit recife component namespaces\n"
       "  protocols [module]           emit proto service port namespaces\n"
       "  records  [module]            emit one record per message\n"
       "  contracts [module]           emit port contract namespaces\n"
       "  protojure [module]           run protoc-gen-clojure: Protojure wire namespaces\n"
       "  tla      [module]            emit TLA+ modules and TLC configs\n"
       "  prove    [module]            prove obligations, write the evidence bundle\n"
       "  behaviour [module]           check each module's Quint behaviour entries\n"
       "  schemas  [module]            emit hive-schemas verification suites\n"
       "  verify                       rule on every emitted spec\n"
       "  monotone <base> <candidate> [waivers]\n"
       "                               fail when the candidate bundle loses what the base established\n"
       "  check                        regenerate, then fail on git drift\n"
       "  versions                     show each module's released version\n"
       "  new <name> [module ...]      scaffold a new repository\n"))

(def ^:private tasks
  "Task name -> handler `(fn [root arguments])`. A new task is one entry."
  {"gen" (fn [root [module]] (run-gen root module))
   "typed" (fn [root [module]] (run-typed root module))
   "adt" (fn [root [module]] (run-adt root module))
   "recife" (fn [root [module]] (run-recife root module))
   "protocols" (fn [root arguments]
                 (let [[module backend] (parse-protocols-args arguments)]
                   (run-protocols root module backend)))
   "records" (fn [root [module]] (run-records root module))
   "contracts" (fn [root [module]] (run-contracts root module))
   "protojure" (fn [root [module]] (run-protojure root module))
   "tla" (fn [root [module]] (run-tla root module))
   "prove" (fn [root [module]] (run-prove root module))
   "behaviour" (fn [root [module]] (run-behaviour root module))
   "schemas" (fn [root [module]] (run-schemas root module))
   "verify" (fn [root _] (run-verify root))
   "monotone" run-monotone
   "check" (fn [root _] (run-check root))
   "versions" (fn [root _] (run-versions root))
   "new" run-new})

(defn- unknown-task
  [task]
  (println usage)
  {:exit (if task 1 0)})

(defn run
  "Execute one workspace task under `root`. Returns `{:exit n}`."
  [root [task & arguments]]
  (if-let [handler (get tasks task)]
    (handler root arguments)
    (unknown-task task)))

(defn -main
  [& arguments]
  (let [{:keys [exit]} (run (io/file ".") arguments)]
    (shutdown-agents)
    (System/exit (or exit 0))))
