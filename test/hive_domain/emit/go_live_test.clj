(ns hive-domain.emit.go-live-test
  "The emitted Go packages against the real Go toolchain: gofmt, go vet and
   go test pass on the horizon and counter packages, and the generated test
   of the horizon decision turns red on a mutant of the model.

   Skipped, with one `SKIP:` line, when no `go` is on PATH: a machine without
   the tool proves nothing either way. Run it under the heavy-run slot fence
  ; it builds three small packages in a temporary
   directory and removes them."
  (:require [clojure.java.io :as io]
            [clojure.java.shell :as shell]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.emit.go :as go]
            [hive-domain.emit.go.gate :as gate]
            [hive-domain.emit.go-fixtures :as fx]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- go-binary []
  (let [{:keys [exit]} (try (shell/sh "go" "version") (catch java.io.IOException _ {:exit -1}))]
    (when (zero? exit) "go")))

(defn- temp-dir []
  (.toFile (java.nio.file.Files/createTempDirectory
            "hive-domain-go" (make-array java.nio.file.attribute.FileAttribute 0))))

(defn- delete-tree! [dir]
  (doseq [f (reverse (file-seq dir))] (io/delete-file f true)))

(defn- write-package! [dir package files]
  (doseq [[file-name text] files] (spit (io/file dir file-name) text))
  (spit (io/file dir "go.mod") (str "module " package "\n\ngo 1.22\n"))
  dir)

(defn- run [dir & args]
  (apply shell/sh (concat args [:dir dir :env (assoc (into {} (System/getenv))
                                                     "GOFLAGS" "-count=1")])))

(defn- toolchain-verdict
  "gofmt, go vet and go test of the package in `dir`."
  [dir]
  {:gofmt (str/trim (:out (run dir "gofmt" "-l" ".")))
   :vet (:exit (run dir "go" "vet" "./..."))
   :test (run dir "go" "test" "./...")})

(defn- horizon-render [compiled]
  (go/render compiled :horizon/follower
             {:package "horizon" :refusals fx/horizon-refusals :file-stem "follower"}))

(def ^:private settled-not-fenced
  "The mutant of the model: the horizon's fence is dropped, so the watermark
   follows the settled position alone, as the faithful variant does."
  (let [capped [:get [:var :input] :settled]]
    [:max [:get [:var :state] :watermark]
     [:if [:get [:var :input] :exhausted] capped [:min capped [:get [:var :input] :last-read]]]]))

(defn- with-package
  "Call `f` with a fresh directory holding `files` as Go package `package`,
   then remove the directory."
  [package files f]
  (let [dir (temp-dir)]
    (try (f (write-package! dir package files))
         (finally (delete-tree! dir)))))

(deftest ^:integration the-emitted-packages-vet-and-pass-their-generated-tests
  (if (go-binary)
    (doseq [[label result] [["horizon" (horizon-render (fx/horizon))]
                            ["counter" (go/render (fx/counter) :counter/m
                                                  {:package "counter" :refusals fx/counter-refusals})]]]
      (testing label
        (with-package (:package result) (:files result)
          (fn [dir]
            (let [{:keys [gofmt vet test]} (toolchain-verdict dir)]
              (is (= "" gofmt) "gofmt lists no file")
              (is (zero? vet) "go vet is clean")
              (is (zero? (:exit test)) (:out test)))))))
    (println "SKIP: no go on PATH, the live Go emitter test did not run")))

(deftest ^:integration a-mutant-of-the-model-turns-the-generated-test-red
  (if (go-binary)
    (let [original (horizon-render (fx/horizon))
          mutant (horizon-render (domain/compile-unchecked (domain/normalize (fx/horizon-spec settled-not-fenced))))
          files {"follower.go" (get-in mutant [:files "follower.go"])
                 "follower_test.go" (get-in original [:files "follower_test.go"])}]
      (is (not= (get-in original [:files "follower.go"]) (files "follower.go"))
          "the mutant core differs from the original")
      (with-package "horizon" files
        (fn [dir]
          (let [{:keys [vet test]} (toolchain-verdict dir)]
            (is (zero? vet) "the mutant is well-typed Go: only the replay can catch it")
            (is (not (zero? (:exit test))) "the generated test fails on the mutant")
            (is (str/includes? (:out test) "the model answers"))))))
    (println "SKIP: no go on PATH, the Go mutant test did not run")))

(deftest ^:integration the-go-gate-runs-the-generated-test
  ;; The gate type-checked the generated test but did
  ;; not run it, so a package whose own replay is red passed the gate. A core
  ;; that disagrees with the model (well-typed, the original test) is now
  ;; refused at the test step, with the test's lines.
  (if (go-binary)
    (let [original (horizon-render (fx/horizon))
          mutant (horizon-render (domain/compile-unchecked (domain/normalize (fx/horizon-spec settled-not-fenced))))
          files {"follower.go" (get-in mutant [:files "follower.go"])
                 "follower_test.go" (get-in original [:files "follower_test.go"])}
          refusal (try (gate/check! "horizon" files) (catch clojure.lang.ExceptionInfo e (ex-data e)))]
      (is (= :go/gate-refused (:reason refusal)))
      (is (= :test (:step refusal)))
      (is (some #(str/includes? % "the model answers") (:lines refusal)))
      (testing "the emitted package passes both steps"
        (is (str/ends-with? (gate/check! "horizon" (:files original)) "go test ok"))))
    (println "SKIP: no go on PATH, the Go gate test step did not run")))

(deftest ^:integration the-go-gate-accepts-a-package-named-like-the-standard-library
  ;; The test step wrote go.mod as
  ;; `module <package>`, so a legal package named sync, fmt, errors, time or
  ;; testing clashed with the standard library ("ambiguous import") and was
  ;; refused.
  (if (go-binary)
    (doseq [package ["sync" "fmt"]]
      (testing package
        (let [result (go/render (fx/counter) :counter/m
                                {:package package :refusals fx/counter-refusals})
              answer (try (gate/check! package (:files result))
                          (catch clojure.lang.ExceptionInfo e (ex-data e)))]
          (is (= :rendered (:status result)))
          (is (string? answer) (when (map? answer) (pr-str (select-keys answer [:reason :step :lines]))))
          (is (and (string? answer) (str/ends-with? answer "go test ok"))))))
    (println "SKIP: no go on PATH, the standard-library package name test did not run")))

(deftest ^:integration the-go-gate-refuses-ill-typed-go-and-passes-the-emitted-package
  ;; The gate of a survey of the Go emitter.
  (if (go-binary)
    (let [planted {"bad.go" "package bad\n\nfunc F(x int64) bool {\n\treturn x < false\n}\n"}
          refusal (try (gate/check! "bad" planted) (catch clojure.lang.ExceptionInfo e (ex-data e)))
          horizon (horizon-render (fx/horizon))]
      (testing "an ill-typed package is refused with the type checker's line"
        (is (= :go/gate-refused (:reason refusal)))
        (is (some #(str/starts-with? % "TYPE") (:lines refusal))))
      (testing "a package that is not gofmt-clean is refused"
        (is (= :go/gate-refused
               (:reason (try (gate/check! "bad" {"bad.go" "package bad\nfunc  F() {}\n"})
                             (catch clojure.lang.ExceptionInfo e (ex-data e)))))))
      (testing "the emitted horizon package passes"
        (is (str/starts-with? (gate/check! "horizon" (:files horizon)) "OK horizon: 2 files"))))
    (println "SKIP: no go on PATH, the Go gate test did not run")))

(deftest a-hung-go-is-answered-within-the-gate-timeout
  ;; The gate ran `go run` with no deadline, so a hung
  ;; toolchain blocked emit! for ever. A fake `go` that only sleeps stands in
  ;; for it; needs /bin/sh and sleep, not Go.
  (let [dir (temp-dir)
        fake (io/file dir "go")]
    (try
      (spit fake "#!/bin/sh\nexec sleep 15\n")
      (.setExecutable fake true)
      (let [started (System/nanoTime)
            answer (deref (future (binding [gate/*go* (str fake) gate/*timeout-ms* 500]
                                    (try (gate/check! "horizon" (:files (horizon-render (fx/horizon))))
                                         (catch clojure.lang.ExceptionInfo e (ex-data e)))))
                          10000 :still-blocked)
            elapsed-ms (/ (- (System/nanoTime) started) 1e6)]
        (is (not= :still-blocked answer) "the gate answers instead of blocking")
        (is (= :go/gate-timeout (:reason answer)))
        (is (= 500 (:timeout-ms answer)))
        (is (< elapsed-ms 10000)))
      (finally (delete-tree! dir)))))
