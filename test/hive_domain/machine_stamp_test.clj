(ns hive-domain.machine-stamp-test
  "A machine stamp is held once per machine and each layer carries a small
   reference to it. A machine with hundreds of obligations compiles and is
   stamped current; no caller can make a layer read as current with a stamp
   the expansion did not establish."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.machine :as machine]
            [hive-domain.proof :as proof])
  (:import [java.io StringWriter]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]
           [java.util.concurrent TimeUnit]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private test-ns 'hive-domain.machine-stamp-test)

(def ^:private admit-every-theorem
  ;; Held to the `proof/attempt` contract: the certificate names the lowered
  ;; theorem and proposition, and the verifier answers exactly true.
  {:prove (fn [lowered] (assoc (select-keys lowered [:theorem :params :prop]) :status :proven))
   :verify (constantly true)})

(defn- wide-spec
  "A counter machine with `invariants` invariants and `transitions`
   transitions: (invariants x (transitions + 1)) inductive obligations."
  [invariants transitions]
  (let [inv-ids (mapv #(keyword "wide" (str "inv-" %)) (range invariants))
        tr-ids (mapv #(keyword "wide" (str "t" %)) (range transitions))]
    {:domain/id :wide/v1
     :types {:wide/state [:map {:closed true} [:n [:int {:min 0 :max 3}]]]
             :wide/by [:int {:min 0 :max 1}]}
     :laws (into {} (map-indexed (fn [i id] [id {:kind :invariant :params {:state :wide/state}
                                                 :assert [:<= [:get [:var :state] :n] (+ 3 i)]}]))
                 inv-ids)
     :machines {:wide/machine
                {:state :wide/state :initial {:n 0} :invariants inv-ids
                 ;; 3 is where the move stops: the declared end
                 :terminal [:= [:get [:var :state] :n] 3]
                 :transitions (into {} (map (fn [id] [id {:id id :state :wide/state :input :wide/by
                                                          :input-domain [0 1]
                                                          :guard [:< [:get [:var :state] :n] 3]
                                                          :updates {:n [:+ [:get [:var :state] :n] [:var :input]]}}]))
                                    tr-ids)}}}))

(defn- bundle-for [declaration]
  (evidence/bundle (proof/prove! (domain/compile-domain (machine/declaration-spec declaration))
                                 admit-every-theorem)
                   {:module "wide"}))

(defn- with-evidence-file [bundle f]
  (let [path (Files/createTempFile "hive-stamp-" ".evidence.edn" (make-array FileAttribute 0))]
    (try
      (evidence/write! (.toFile path) bundle)
      (f (str path))
      (finally (Files/deleteIfExists path)))))

(defn- define! [sym declaration options]
  (binding [*ns* (the-ns test-ns) *err* (StringWriter.)]
    (eval (list 'hive-domain.machine/defmachine sym declaration options))))

(defn- generated [sym] (ns-resolve test-ns sym))

(defn- held-var
  "The var that holds the stamp of the machine whose layer is `v`."
  [v]
  (ns-resolve test-ns (symbol (:hive.proof/held (:hive/proof (meta v))))))

(def ^:private wide (delay {:domain (wide-spec 25 20) :machine :wide/machine}))
(def ^:private wide-bundle (delay (bundle-for @wide)))

(deftest a-machine-with-over-a-thousand-obligations-is-stamped-current
  (with-evidence-file
    @wide-bundle
    (fn [path]
      (define! 'WideStamped @wide {:evidence-file path :on-stale :error})
      (let [stamp (machine/proof-stamp @wide @wide-bundle)
            obligations (mapcat :obligations (vals (:invariants stamp)))]
        (is (= 1025 (count obligations)))
        (is (< 40000 (count (pr-str stamp))) "the stamp alone exceeds what a method may embed")
        (is (= :current (:hive.proof/currency stamp)))
        (doseq [sym '[WideStampedTransitions ->WideStamped map->WideStamped initial-WideStamped t0 t19]]
          (is (= stamp (machine/layer-stamp (generated sym))) (str sym))
          (is (> 400 (count (pr-str (:hive/proof (meta (generated sym)))))) (str sym " carries a small reference")))))))

(def ^:private small (delay {:domain (wide-spec 2 2) :machine :wide/machine}))

(defn- currency [v] (:hive.proof/currency (machine/layer-stamp v)))

(deftest a-caller-cannot-hand-a-layer-another-or-a-hand-made-stamp
  (with-evidence-file
    (bundle-for @small)
    (fn [path]
      ;; ProbeOwn last: both machines bind t0 and t1 in this namespace, and
      ;; only the machine defined last works through them.
      (define! 'ProbeOther @wide nil)
      (define! 'ProbeOwn @small {:evidence-file path :on-stale :error})
      (let [own (generated '->ProbeOwn)
            other (generated '->ProbeOther)
            hand-made (assoc (machine/proof-stamp @small (bundle-for @small)) :declaration-hash "sha256:none")]
        (is (= :current (currency own)))
        (testing "a var that copies a layer's reference is not a layer of that machine"
          (let [copied (intern test-ns 'probe-copied (fn []))]
            (alter-meta! copied assoc :hive/proof (:hive/proof (meta own)))
            (is (= :missing (currency copied)))))
        (testing "a layer pointed at another machine's held stamp"
          (let [moved (intern test-ns 'probe-moved (fn []))]
            (alter-meta! moved assoc :hive/proof (:hive/proof (meta other)))
            (is (= :missing (currency moved))))
          (alter-meta! own assoc :hive/proof (:hive/proof (meta other)))
          (is (= :missing (currency own)))
          (define! 'ProbeOwn @small {:evidence-file path :on-stale :error})
          (is (= :current (currency (generated '->ProbeOwn)))))
        (testing "a hand-made stamp in a caller's var, named with its own digest"
          (intern test-ns 'probe-hand-made hand-made)
          (let [forged (intern test-ns 'probe-forged (fn []))]
            (alter-meta! forged assoc :hive/proof
                         (assoc (:hive/proof (meta own))
                                :hive.proof/held "probe-hand-made"
                                :hive.proof/digest (evidence/sha256 (evidence/canonical-form hand-made))))
            (is (= :missing (currency forged)))))))))

(deftest a-held-stamp-replaced-from-outside-never-reads-current
  (with-evidence-file
    (bundle-for @small)
    (fn [path]
      (define! 'ProbeHeld @small {:evidence-file path :on-stale :error})
      (let [layers (map generated '[ProbeHeldTransitions ->ProbeHeld map->ProbeHeld initial-ProbeHeld t0 t1])
            held (held-var (first layers))
            honest @held
            forged (update honest :invariants dissoc :wide/inv-0)]
        (is (every? #{:current} (map currency layers)))
        (testing "alter-var-root"
          (alter-var-root held (constantly forged))
          (is (every? #{:missing} (map currency layers)))
          (alter-var-root held (constantly honest))
          (is (every? #{:current} (map currency layers))))
        (testing "intern under the held name"
          (intern test-ns (.sym ^clojure.lang.Var held) forged)
          (is (every? #{:missing} (map currency layers)))
          (intern test-ns (.sym ^clojure.lang.Var held) honest))
        (testing "a stale redefinition replaces what was established"
          (define! 'ProbeHeld (assoc-in @small [:domain :machines :wide/machine :initial :n] 1) {:evidence-file path})
          (is (= :stale (currency (generated '->ProbeHeld)))))))))

(def ^:private layer-syms
  (juxt #(symbol (str % "Transitions")) #(symbol (str "->" %)) #(symbol (str "map->" %))
        #(symbol (str "initial-" %)) (constantly 't0) (constantly 't1)))

(deftest a-loaded-expansion-reads-current-without-the-macro-expanding
  ;; What a namespace loaded from AOT class files does: it evaluates the
  ;; emitted forms, and no macro expands in that process.
  (let [bundle (bundle-for @small)]
    (binding [*ns* (the-ns test-ns)]
      (eval (:form (machine/expansion 'ProbeLoaded @small bundle))))
    (is (every? #{:current} (map (comp currency generated) (layer-syms "ProbeLoaded"))))
    (is (= (machine/proof-stamp @small bundle) (machine/layer-stamp (generated '->ProbeLoaded))))))

(deftest a-whole-stamp-written-on-a-machine-layer-is-not-read
  (define! 'ProbeWhole @small nil)
  (let [hand-made {:hive.proof/currency :current :declaration-hash "sha256:hand-made"
                   :invariants {:wide/inv-0 {:status :proven}}}]
    (doseq [sym (layer-syms "ProbeWhole")]
      (alter-meta! (generated sym) assoc :hive/proof hand-made)
      (is (= :missing (currency (generated sym))) (str sym)))))

(deftest an-old-reference-put-back-after-a-redefinition-is-not-read
  (with-evidence-file
    (bundle-for @small)
    (fn [path]
      (define! 'ProbeRedef @small {:evidence-file path :on-stale :error})
      (let [old (into {} (map (fn [s] [s (:hive/proof (meta (generated s)))])) (layer-syms "ProbeRedef"))]
        (is (every? #{:current} (map (comp currency generated) (keys old))))
        (define! 'ProbeRedef (assoc-in @small [:domain :machines :wide/machine :initial :n] 1) {:evidence-file path})
        (doseq [[sym reference] old]
          (is (= :stale (currency (generated sym))) (str sym))
          (alter-meta! (generated sym) assoc :hive/proof reference)
          (is (= :missing (currency (generated sym))) (str sym " with the old reference")))))))

(deftest a-machine-whose-methods-another-machine-took-no-longer-reads-current
  ;; Two machines of one namespace with the same transition ids: the second
  ;; rebinds t0 and t1, so no record of the first can take a step any more.
  (with-evidence-file
    (bundle-for @small)
    (fn [path]
      (let [current {:evidence-file path :on-stale :error}
            currencies (fn [record] (set (map (comp currency generated) (layer-syms record))))
            own '[ShareFirstTransitions ->ShareFirst map->ShareFirst initial-ShareFirst]]
        (define! 'ShareFirst @small current)
        (is (= #{:current} (currencies "ShareFirst")))
        (define! 'ShareSecond @small current)
        (is (thrown? IllegalArgumentException
                     ((generated 't0) ((generated 'initial-ShareFirst)) 0)))
        (is (= #{:current} (currencies "ShareSecond")))
        (doseq [sym own]
          (is (= :missing (currency (generated sym))) (str sym)))
        (testing "defined again, the first is the one that works"
          (define! 'ShareFirst @small current)
          (is (= #{:current} (currencies "ShareFirst")))
          (is (= :missing (currency (generated '->ShareSecond)))))))))

(deftest what-is-left-of-a-replaced-machine-no-longer-reads-current
  (with-evidence-file
    (bundle-for @small)
    (fn [path]
      (let [current {:evidence-file path :on-stale :error}]
        (testing "a method the new declaration no longer has"
          (define! 'ProbeShrunk @small current)
          (is (= :current (currency (generated 't1))))
          (define! 'ProbeShrunk (update-in @small [:domain :machines :wide/machine :transitions]
                                           dissoc :wide/t1)
            nil)
          (is (= :missing (currency (generated 't1)))))
        (testing "the constructor of before, when the same declaration made a new one"
          (define! 'ProbeGone @small current)
          (let [old (generated '->ProbeGone)]
            (is (= :current (currency old)))
            (ns-unmap test-ns '->ProbeGone)
            (define! 'ProbeGone @small current)
            (is (= :current (currency (generated '->ProbeGone))))
            (is (= :missing (currency old)))))))))

(deftest a-reference-on-anything-but-an-interned-var-reads-missing
  (define! 'ProbeAnon @small nil)
  (let [reference (:hive/proof (meta (generated '->ProbeAnon)))
        anonymous (doto (clojure.lang.Var/create (fn [])) (.setMeta {:hive/proof reference}))]
    (doseq [value [anonymous
                   (with-meta [] {:hive/proof reference})
                   (with-meta 'initial-ProbeAnon {:hive/proof reference})]]
      (is (= :missing (currency value)) (pr-str (type value))))
    (is (nil? (machine/layer-stamp 42)) "a value without metadata has no stamp")))

(defn- run-java
  "Run `expr` with clojure.main in a fresh JVM on classpath `cp`, at most 60 s."
  [cp expr]
  (let [java (str (System/getProperty "java.home") "/bin/java")
        process (.start (doto (ProcessBuilder. ^java.util.List [java "-cp" cp "clojure.main" "-e" expr])
                          (.redirectErrorStream true)))
        out (future (slurp (.getInputStream process)))]
    (if (.waitFor process 60 TimeUnit/SECONDS)
      {:exit (.exitValue process) :out @out}
      (do (.destroyForcibly process) {:exit :timeout :out ""}))))

(deftest a-machine-compiled-ahead-of-time-reads-current-in-a-fresh-jvm
  ;; One JVM compiles a namespace holding one defmachine to class files; a
  ;; second JVM, where neither the fixture source nor the evidence file
  ;; exists any more, loads the classes and reads the stamp.
  (let [root (.toFile (Files/createTempDirectory "hive-aot-" (make-array FileAttribute 0)))
        classes (doto (io/file root "classes") .mkdirs)
        evidence-file (io/file root "fixture.evidence.edn")
        source (io/file root "fixture-source.txt")
        cp (str classes java.io.File/pathSeparator (System/getProperty "java.class.path"))]
    (try
      (evidence/write! evidence-file (bundle-for @small))
      (spit source (str (pr-str '(ns aot-fixture.machine (:require [hive-domain.machine :refer [defmachine]]))) "\n"
                        (pr-str (list 'defmachine 'Aot @small {:evidence-file (str evidence-file) :on-stale :error})) "\n"))
      (let [compiled (run-java cp (str "(binding [*compile-path* " (pr-str (str classes)) " *compile-files* true]"
                                       " (clojure.lang.Compiler/compile (java.io.StringReader. (slurp " (pr-str (str source)) "))"
                                       " \"aot_fixture/machine.txt\" \"machine.txt\"))"))]
        (is (= 0 (:exit compiled)) (:out compiled))
        (io/delete-file evidence-file)
        (io/delete-file source)
        (is (.isFile (io/file classes "aot_fixture" "machine__init.class")))
        (let [loaded (run-java cp (str "(require 'aot-fixture.machine)"
                                       " (prn (mapv #(:hive.proof/currency (hive-domain.machine/layer-stamp %))"
                                       " [#'aot-fixture.machine/->Aot #'aot-fixture.machine/initial-Aot #'aot-fixture.machine/t0]))"))]
          (is (= 0 (:exit loaded)) (:out loaded))
          (is (= "[:current :current :current]" (str/trim (:out loaded))))))
      (finally
        (doseq [f (reverse (file-seq root))] (.delete ^java.io.File f))))))

(deftest a-stamp-whose-text-does-not-read-back-equal-is-refused-at-expansion
  (let [stamp {:hive.proof/currency :missing :declaration-hash "sha256:none"
               :invariants {(keyword "wide" "inv 0") {:status :unproven}} :liveness {}}
        refusal (try (#'machine/held-form {:held 'Odd__proof__0} stamp) nil
                     (catch clojure.lang.ExceptionInfo e e))]
    (is (some? refusal))
    (is (str/includes? (str (ex-message refusal)) "Odd__proof__0"))
    (is (= stamp (:stamp (ex-data refusal))))))
