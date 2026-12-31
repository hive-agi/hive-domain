(ns hive-domain.tools-test
  "The artifact check behind `tools/ansatz-ports` over a kernel DOUBLE: the
   file must hash to its address, hold the named theorem, state exactly the
   certificate's statement and re-verify. Each refusal is a named reason,
   never a throw. The live kernel runs the same check in
   `proof-ansatz-live-test`."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.tools :as tools]
            [hive-domain.version :as version])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]
           [java.security MessageDigest]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- address-of [^bytes bytes]
  (str "sha256:" (apply str (map #(format "%02x" (bit-and % 0xff))
                                  (.digest (MessageDigest/getInstance "SHA-256") bytes)))))

(defn- file-of [address] (str (subs address 7) ".cbor"))

(defn- kernel
  "A kernel double over `store`: a decl is `{:name :type :ok? :axiom?
   :rests-on :redeclares? :non-canonical?}` written as EDN, its type is the
   `[params prop]` it states, its identity is its `:name`, the kernel
   re-verifies the decls whose `:ok?` is true, `:install!` installs the
   admission of a TRUE verdict (and answers false when the environment
   changed since the check), the axioms an artifact rests on are the `:rests-on` of EVERY decl it
   carries, a decl with `:redeclares?` has the name of a resident constant it
   does not equal, and a decl with `:non-canonical?` has a name that does not
   survive being printed and read back."
  [store]
  {:store store
   :env :env
   :codec :codec
   :fns {:address-of address-of
         :file-of file-of
         :read-decls (fn [_ path] {:decls (edn/read-string (slurp path))})
         :decl-name (fn [_ decl] (:name decl))
         :decl-key :name
         :type-of :type
         :axiom? (comp true? :axiom?)
         :canonical-name? (complement :non-canonical?)
         :axioms-of (fn [decls theorem]
                      (let [thm (first (filter #(= theorem (:name %)) decls))]
                        {:verified? (true? (:ok? thm))
                         :axioms (set (mapcat :rests-on decls))
                         :redeclared (set (map :name (filter :redeclares? decls)))}))
         :statement-of (fn [params prop] [params prop])
         ;; installs what a TRUE verdict admitted; nothing is decided here
         :install! (fn [_admission] true)}})

(defn- store-decls!
  "Write `decls` into `store` under their content address; the address."
  [store decls]
  (let [bytes (.getBytes (pr-str decls) "UTF-8")
        address (address-of bytes)]
    (io/copy bytes (io/file store (file-of address)))
    address))

(defn- temp-store []
  (.toFile (Files/createTempDirectory "hive-domain-tools" (make-array FileAttribute 0))))

(def params '[x :- Int])
(def prop '(>= Int x 0))

(defn- jar-source
  "The URL of `hive_domain/tools.clj` in a new jar, with `pom` as its
   pom.properties unless nil."
  [pom]
  (let [jar (io/file (temp-store) "hive-domain.jar")]
    (with-open [out (java.util.jar.JarOutputStream. (io/output-stream jar))]
      (doseq [[path text] (cond-> {"hive_domain/tools.clj" "(ns hive-domain.tools)"}
                            pom (assoc version/pom-properties pom))]
        (.putNextEntry out (java.util.jar.JarEntry. ^String path))
        (.write out (.getBytes ^String text "UTF-8"))
        (.closeEntry out)))
    (java.net.URL. (str "jar:" (.toURL (.toURI jar)) "!/hive_domain/tools.clj"))))

(deftest the-recorded-version-names-the-code-that-runs
  (let [sha "0123456789abcdef0123456789abcdef01234567"
        file-source #(.toURL (.toURI (io/file % "src/hive_domain/tools.clj")))
        both (juxt tools/coordinate-of (comp tools/version-of tools/coordinate-of))]
    (testing "a git dependency: its sha"
      (is (= [{:git/sha sha} sha]
             (both (file-source (str "/home/x/.gitlibs/libs/io.github.hive-agi/hive-domain/" sha))))))
    (testing "a jar: its Maven version"
      (is (= [{:mvn/version "1.2.3"} "1.2.3"]
             (both (jar-source "groupId=io.github.hive-agi\nversion=1.2.3\n")))))
    (testing "a jar without a version, and no source at all"
      (is (= [nil "RELEASE"] (both (jar-source nil)) (both nil))))
    (testing "a checkout, also one whose path holds a short sha"
      (doseq [root ["/home/x/hive-domain" "/home/x/libs/g/a/0123456"]]
        (is (= [{:local/root root} "RELEASE"] (both (file-source root)))))))
  (testing "the tests run from a checkout"
    (is (= {:local/root (.getCanonicalPath (io/file "."))} (tools/hive-domain-coordinate)))
    (is (= "RELEASE" (tools/hive-domain-version) (:hive-domain (tools/tool-versions))))))

(deftest one-artifact-holds-only-the-statement-it-stores
  (let [store (temp-store)
        k (kernel store)
        address (store-decls! store [{:name "refine_s_1_assign" :type [params prop] :ok? true}])]
    (testing "the stored statement verifies"
      (is (true? (tools/artifact-verdict k address 'refine_s_1_assign params prop))))
    (testing "the same artifact cited for another :prop is refused, named"
      (is (= :artifact-statement-mismatch
             (tools/artifact-verdict k address 'refine_s_1_assign params '(= Int x 7)))))
    (testing "renamed binders state another theorem"
      (is (= :artifact-statement-mismatch
             (tools/artifact-verdict k address 'refine_s_1_assign '[y :- Int] '(>= Int y 0)))))))

(deftest an-artifact-holds-only-its-theorem-and-rests-only-on-allowed-axioms
  (let [store (temp-store)
        k (kernel store)
        installed (atom 0)
        k (update-in k [:fns :install!] (fn [install!] (fn [& args] (swap! installed inc)
                                                         (apply install! args))))
        verdict #(tools/artifact-verdict k (store-decls! store %) 't params prop)
        theorem {:name "t" :type [params prop] :ok? true}]
    (testing "the standard axioms, or none, are allowed"
      (is (true? (verdict [theorem])))
      (is (true? (verdict [(assoc theorem :rests-on tools/allowed-axioms)]))))
    (testing "a constant generated for the theorem may ride along"
      (is (true? (verdict [theorem {:name "t.eq_1" :type [params prop] :ok? true}]))))
    (testing "definitions and lemmas the kernel checks may ride along (a rules certificate)"
      (is (true? (verdict [{:name "Valid" :type [params prop] :ok? true}
                           {:name "helper" :type [params prop] :ok? true}
                           (assoc theorem :rests-on [])]))))
    (testing "a TRUE verdict is the only one that installs"
      (is (= 4 @installed)))
    (reset! installed 0)
    (testing "an axiom of the statement's type beside the theorem (the forged artifact)"
      (is (= :artifact-extra-declarations
             (verdict [{:name "t_axiom" :type [params prop] :axiom? true}
                       (assoc theorem :rests-on ["t_axiom"])]))))
    (testing "an axiom dressed as a generated constant is still an axiom"
      (is (= :artifact-extra-declarations
             (verdict [{:name "t.axiom" :type [params prop] :axiom? true} theorem]))))
    (testing "an axiom beside definitions is refused, whatever its name"
      (is (= :artifact-extra-declarations
             (verdict [{:name "Valid" :type [params prop] :ok? true}
                       {:name "helper" :type [params prop] :axiom? true}
                       theorem]))))
    (testing "a definition beside the theorem does not launder an axiom the theorem rests on"
      (is (= :artifact-axiom-not-allowed
             (verdict [{:name "Valid" :type [params prop] :ok? true}
                       (assoc theorem :rests-on ["Classical.choice" "resident_axiom"])]))))
    (testing "a theorem resting on an axiom outside the allowlist"
      (is (= :artifact-axiom-not-allowed
             (verdict [(assoc theorem :rests-on ["propext" "sorryAx"])]))))
    (testing "a theorem the kernel refuses before anything is installed"
      (is (= :artifact-theorem-unverified (verdict [(assoc theorem :ok? false)]))))
    (testing "a carried lemma resting on an axiom outside the allowlist, beside an
              honest theorem that does not cite it (import! would install it)"
      (is (= :artifact-axiom-not-allowed
             (verdict [{:name "side_sorry" :type [params prop] :ok? true :rests-on ["sorryAx"]}
                       theorem]))))
    (testing "a carried declaration under a resident name that differs from it"
      (is (= :artifact-redeclares-resident
             (verdict [{:name "Sound" :type [params prop] :ok? true :redeclares? true}
                       theorem]))))
    (testing "a carried declaration whose name does not survive its printed form
              (a one-component dotted Name, a numeric component)"
      (is (= :artifact-name-not-canonical
             (verdict [{:name "R.evil" :type [params prop] :ok? true :non-canonical? true}
                       theorem])))
      (is (= :artifact-name-not-canonical
             (verdict [(assoc theorem :non-canonical? true)]))))
    (testing "two declarations under one name (a
              theorem named like an inductive was merged into its block and never
              checked), whatever their kinds or order"
      (is (= :artifact-duplicate-declaration
             (verdict [{:name "D" :type [params prop] :ok? true}
                       {:name "D" :type [params prop] :ok? true}
                       theorem])))
      (is (= :artifact-duplicate-declaration
             (verdict [theorem {:name "t" :type [params prop] :ok? true}])))
      (is (= :artifact-duplicate-declaration
             (verdict [theorem theorem]))))
    (testing "no refused artifact reached install!"
      (is (zero? @installed)))))

(deftest installation-follows-a-true-verdict-and-never-decides-it
  (let [store (temp-store)
        address (store-decls! store [{:name "t" :type [params prop] :ok? true}])
        verdict #(tools/artifact-verdict (assoc-in (kernel store) [:fns :install!] %)
                                         address 't params prop)]
    (testing "an install that finds the environment changed since the check refuses"
      (is (= :artifact-env-changed (verdict (constantly false)))))
    (testing "an install that throws answers, never throws"
      (is (= :artifact-theorem-unverified
             (verdict (fn [_] (throw (ex-info "kernel died" {})))))))
    (testing "the install receives the admission the verdict was decided on"
      (let [seen (atom nil)]
        (is (true? (verdict (fn [admission] (reset! seen admission) true))))
        (is (true? (:verified? @seen)))))))

(deftest only-the-named-malformed-reasons-pass-through
  ;; An :axioms-of answering
  ;; {:malformed true} made the verdict TRUE, and {:malformed "x"} answered
  ;; "x". Only the two reasons the kernel port names pass through; any other
  ;; :malformed value is a theorem not re-verified, and nothing is installed.
  (let [store (temp-store)
        address (store-decls! store [{:name "t" :type [params prop] :ok? true}])
        installed (atom 0)
        verdict (fn [malformed]
                  (tools/artifact-verdict
                   (-> (kernel store)
                       (assoc-in [:fns :axioms-of]
                                 (fn [_ _] {:verified? true :axioms #{} :redeclared #{}
                                            :malformed malformed}))
                       (assoc-in [:fns :install!] (fn [_] (swap! installed inc) true)))
                   address 't params prop))]
    (testing "the two named reasons pass through"
      (is (= :artifact-duplicate-declaration (verdict :artifact-duplicate-declaration)))
      (is (= :artifact-malformed-block (verdict :artifact-malformed-block))))
    (testing "anything else is :artifact-theorem-unverified, never TRUE nor itself"
      (doseq [m [true "x" :artifact-something-else :artifact-missing 0 {}]]
        (is (= :artifact-theorem-unverified (verdict m)) (pr-str m))))
    (testing "an absent or false :malformed is no refusal"
      (is (true? (verdict nil)))
      (is (true? (verdict false))))
    (testing "only the two unmarked verdicts installed"
      (is (= 2 @installed)))))

(deftest a-tampered-certificate-or-artifact-is-refused-with-a-named-reason
  (let [store (temp-store)
        k (kernel store)
        address (store-decls! store [{:name "t" :type [params prop] :ok? true}])]
    (testing "an edited address names no file"
      (is (= :artifact-missing
             (tools/artifact-verdict k (str "sha256:" (apply str (repeat 64 "0")))
                                     't params prop))))
    (testing "replaced bytes no longer hash to the address"
      (spit (io/file store (file-of address))
            (pr-str [{:name "t" :type [params '(= Int x 7)] :ok? true}]))
      (is (= :artifact-hash-mismatch (tools/artifact-verdict k address 't params prop)))))
  (let [store (temp-store)
        k (kernel store)
        address (store-decls! store [{:name "t" :type [params prop] :ok? false}])]
    (testing "a theorem the kernel does not re-verify"
      (is (= :artifact-theorem-unverified (tools/artifact-verdict k address 't params prop))))
    (testing "a theorem the artifact does not hold"
      (is (= :artifact-theorem-absent (tools/artifact-verdict k address 'u params prop)))))
  (let [store (temp-store)
        k (assoc-in (kernel store) [:fns :statement-of]
                    (fn [_ _] (throw (ex-info "unknown constant" {}))))
        address (store-decls! store [{:name "t" :type [params prop] :ok? true}])]
    (testing "a statement the kernel cannot read is refused, not thrown"
      (is (= :artifact-statement-unreadable (tools/artifact-verdict k address 't params prop)))))
  (let [store (temp-store)
        address (store-decls! store [{:name "t" :type [params prop] :ok? true}])
        boom (fn [& _] (throw (ex-info "kernel died" {})))]
    (testing "a kernel that throws while reading the stored type answers, never throws"
      (is (= :artifact-theorem-unverified
             (tools/artifact-verdict (assoc-in (kernel store) [:fns :type-of] boom)
                                     address 't params prop))))
    (testing "a kernel that throws while re-checking the proof answers, never throws"
      (is (= :artifact-theorem-unverified
             (tools/artifact-verdict (assoc-in (kernel store) [:fns :axioms-of] boom)
                                     address 't params prop)))))
  (let [store (temp-store)
        bytes (.getBytes "not edn [" "UTF-8")
        address (address-of bytes)]
    (io/copy bytes (io/file store (file-of address)))
    (testing "bytes that are no declaration envelope"
      (is (= :artifact-unreadable
             (tools/artifact-verdict (kernel store) address 't params prop))))))

(deftest a-resource-failure-is-named-not-reported-as-an-unverified-theorem
  ;; Measured 2026-12-14: outbound's retry.1
  ;; verifies TRUE in isolation and was reported :rejected
  ;; :artifact-theorem-unverified under -Xmx2g: the Throwable catch turned an
  ;; OutOfMemoryError into "the theorem is unverified". Failing closed is
  ;; right; the reason is wrong. Every resource failure is still a refusal
  ;; (never TRUE), and names the resource, the limit hit and what to raise.
  (let [store (temp-store)
        decls [{:name "t" :type [params prop] :ok? true}]
        address (store-decls! store decls)
        failing (fn [throwable]
                  (tools/artifact-verdict
                   (assoc-in (kernel store) [:fns :axioms-of]
                             (fn [_ _] (throw throwable)))
                   address 't params prop))]
    (testing "an OutOfMemoryError during the re-check is a resource refusal"
      (let [v (failing (OutOfMemoryError. "Java heap space"))]
        (is (map? v))
        (is (= :artifact-resource-exhausted (:reason v)))
        (is (= :out-of-memory (:cause v)))
        (is (= :kernel-error (:failure v)))
        (is (= "JVM heap" (:resource v)))
        (is (re-find #"-Xmx \d+ MiB" (:limit v)) (:limit v))
        (is (re-find #"-Xmx" (:raise v)) (:raise v))
        (is (re-find #"out-of-memory" (:message v)))
        (is (not= :artifact-theorem-unverified (:reason v)))
        (is (not (true? v)) "still a refusal: fail closed")))
    (testing "a StackOverflowError is named as its own cause"
      (let [v (failing (StackOverflowError.))]
        (is (= :artifact-resource-exhausted (:reason v)))
        (is (= :stack-overflow (:cause v)))
        (is (= "JVM thread stack" (:resource v)))))
    (testing "a timeout is a timeout, with the limit it hit"
      (let [v (failing (java.util.concurrent.TimeoutException. "timed out after 30000 ms"))]
        (is (= :artifact-resource-exhausted (:reason v)))
        (is (= :timeout (:cause v)))
        (is (= :timeout (:failure v)))
        (is (= "wall-clock time" (:resource v)))
        (is (re-find #"timeout" (:raise v)))))
    (testing "an exhausted solver budget names the budget and its limit"
      (let [v (failing (ex-info "Tactic error: omega work budget exhausted (1000000)"
                                {:kind :tactic-error :tactic :omega
                                 :limit :work :value 1000000}))]
        (is (= :artifact-resource-exhausted (:reason v)))
        (is (= :solver-budget (:cause v)))
        (is (= :solver-budget (:failure v)))
        (is (= "work=1000000" (:limit v)))
        (is (re-find #"budget" (:raise v)))))
    (testing "a false proof is still :artifact-theorem-unverified, never a resource"
      (is (= :artifact-theorem-unverified
             (tools/artifact-verdict (kernel store)
                                     (store-decls! store [(assoc (first decls) :ok? false)])
                                     't params prop))))
    (testing "a kernel that refuses with a plain error is still unverified"
      (is (= :artifact-theorem-unverified (failing (ex-info "ill-typed proof" {})))))))

(deftype StubThm [name levelParams type value])

(deftest a-resource-failure-while-re-checking-is-never-swallowed-as-false
  ;; The re-check itself: `check-constant` throwing OutOfMemoryError must not
  ;; read as "the proof does not re-check".
  (let [thm (StubThm. "t" [] nil nil)
        env :env
        fns (fn [check-constant]
              {:check-constant check-constant
               :mk-thm (fn [_ _ _ _] thm)
               :lookup (fn [_ _] nil)
               :name-of identity
               :expr-constants (fn [_ _] nil)})
        rechecks? @#'tools/rechecks?]
    (testing "the kernel's OutOfMemoryError surfaces as a resource failure"
      (let [t (try (rechecks? (fns (fn [& _] (throw (OutOfMemoryError. "Java heap space"))))
                              env thm)
                   nil
                   (catch Throwable t t))]
        (is (some? t) "the resource failure is not answered as false")
        (is (= :out-of-memory (get-in (ex-data t) [:hive-domain.tools/resource :cause])))))
    (testing "a failure already named passes through admitted-throw as itself
              (review hd1216: its rebuilt message no longer re-classifies)"
      (let [named (try (rechecks? (fns (fn [& _] (throw (OutOfMemoryError. "Java heap space"))))
                                  env thm)
                       nil
                       (catch Throwable t t))
            again (try (#'tools/admitted-throw named) nil (catch Throwable t t))]
        (is (= :out-of-memory (get-in (ex-data again) [:hive-domain.tools/resource :cause])))))
    (testing "a refusal is still false, never a resource failure"
      (is (false? (rechecks? (fns (fn [& _] (throw (ex-info "ill-typed" {})))) env thm))))
    (testing "a re-check the kernel accepts is true"
      (is (true? (rechecks? (fns (fn [_ _] env)) env thm))))))
