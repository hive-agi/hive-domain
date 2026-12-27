(ns hive-domain.workspace-behaviour-test
  "The `behaviour` workspace task over modules on disk.

   The task reads `:behaviour` from each selected module's domain-gen.edn and
   prints a line per verdict. A module that declares nothing is silent and ok;
   with no Quint found every entry is UNAVAILABLE and the run exits 1. A live
   case runs the real tool over a copy of the fixture."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.behaviour.quint :as quint]
            [hive-domain.workspace :as workspace])
  (:import [java.io File]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- temp-dir
  ^File []
  (.toFile (Files/createTempDirectory "hive-domain-behaviour"
                                      (make-array FileAttribute 0))))

(defn- module!
  "A module directory with `config` as its domain-gen.edn, under `root`."
  [root name config]
  (let [dir (io/file root "modules" name)
        file (io/file dir "domain-gen.edn")]
    (io/make-parents file)
    (spit file (pr-str config))
    dir))

(defn- fixture-module!
  "A module whose behaviour files are copies of the Quint fixtures."
  [root]
  (let [dir (module! root "counter" {:namespace 'tiny.generated.counter
                                     :behaviour [{:notation :quint
                                                  :file "counter_behaviour.qnt"
                                                  :main "counter"
                                                  :checks [{:id :bounded :kind :invariant
                                                            :name "bounded" :expect :holds}
                                                           {:id :too-low :kind :invariant
                                                            :name "tooLow" :expect :violated}
                                                           {:id :settles :kind :temporal
                                                            :name "settles" :expect :holds}]}]})]
    (doseq [file ["counter_behaviour.qnt" "counter_broken_liveness.qnt" "type_error.qnt"]]
      (io/copy (io/file "test/fixtures/quint" file) (io/file dir file)))
    dir))

(deftest a-module-with-no-behaviour-key-is-silent-and-ok
  (let [root (temp-dir)
        _ (module! root "plain" {:namespace 'tiny.generated.plain})
        output (with-out-str
                 (is (= {:exit 0} (workspace/run root ["behaviour"]))))]
    (testing "nothing to check is not a failure and not a line per module"
      (is (str/includes? output "no module declares :behaviour"))
      (is (not (str/includes? output "plain"))))))

(deftest the-task-is-registered-and-listed
  (let [root (temp-dir)
        _ (module! root "plain" {:namespace 'tiny.generated.plain})
        output (with-out-str (workspace/run root ["nowhere"]))]
    (is (str/includes? output "behaviour [module]"))))

(deftest a-module-holds-what-it-declares-and-a-selected-module-narrows-the-run
  (let [root (temp-dir)]
    (module! root "plain" {:namespace 'tiny.generated.plain})
    (fixture-module! root)
    (if (quint/resolve-quint)
      (let [outcome (atom nil)
            output (with-out-str (reset! outcome (workspace/run root ["behaviour" "counter"])))]
        (is (zero? (:exit @outcome)))
        (is (every? :ok? (:results @outcome)))
        (testing "one line per check, each naming its id, verdict and expectation"
          (is (str/includes? output "OK"))
          (is (str/includes? output "too-low"))
          (is (str/includes? output "expected violated"))
          (is (str/includes? output "typecheck"))
          (is (not (str/includes? output "plain")))))
      (println "SKIP: no quint on PATH; the live task case did not run"))))

(deftest an-unmet-expectation-fails-the-run
  (let [root (temp-dir)]
    (module! root "broken" {:namespace 'tiny.generated.broken
                            :behaviour [{:notation :quint
                                         :file "counter_broken_liveness.qnt"
                                         :main "counter"
                                         :checks [{:id :settles :kind :temporal
                                                   :name "settles" :expect :holds}]}]})
    (io/copy (io/file "test/fixtures/quint/counter_broken_liveness.qnt")
             (io/file root "modules" "broken" "counter_broken_liveness.qnt"))
    (if (quint/resolve-quint)
      (let [outcome (atom nil)
            output (with-out-str (reset! outcome (workspace/run root ["behaviour"])))]
        (is (= 1 (:exit @outcome)))
        (testing "the property does not settle, so an expected-holds check is red"
          (is (str/includes? output "FAIL"))
          (is (str/includes? output "violated"))))
      (println "SKIP: no quint on PATH; the failing task case did not run"))))

(deftest an-entry-declaring-no-check-prints-a-fail-line
  (let [root (temp-dir)]
    (module! root "bare" {:namespace 'tiny.generated.bare
                          :behaviour [{:notation :quint
                                       :file "counter_behaviour.qnt"
                                       :main "counter"}]})
    (io/copy (io/file "test/fixtures/quint/counter_behaviour.qnt")
             (io/file root "modules" "bare" "counter_behaviour.qnt"))
    (let [outcome (atom nil)
          output (with-out-str (reset! outcome (workspace/run root ["behaviour"])))]
      (if (quint/resolve-quint)
        (do (is (= 1 (:exit @outcome)))
            (testing "the typecheck passes but nothing was checked, so the entry fails"
              (is (str/includes? output "FAIL"))
              (is (str/includes? output "no checks are declared"))))
        (println "SKIP: no quint on PATH; the no-check task case did not run")))))

(defn- run-with-checks
  "Run the task over one module whose single entry carries `checks`."
  [checks]
  (let [root (temp-dir)]
    (module! root "m" {:namespace 'tiny.generated.m
                       :behaviour [{:notation :quint :file "counter_behaviour.qnt"
                                    :main "counter" :checks checks}]})
    (io/copy (io/file "test/fixtures/quint/counter_behaviour.qnt")
             (io/file root "modules" "m" "counter_behaviour.qnt"))
    (let [outcome (atom nil)
          output (with-out-str (reset! outcome (workspace/run root ["behaviour"])))]
      {:exit (:exit @outcome) :output output})))

(deftest a-check-with-no-expect-is-a-fail-line-not-a-throw
  (if (quint/resolve-quint)
    (let [{:keys [exit output]}
          (run-with-checks [{:id :a :kind :invariant :name "bounded"}
                            {:id :too-low :kind :invariant :name "tooLow" :expect :violated}])]
      (is (= 1 exit))
      (testing "the missing key is named, the expectation prints as -, and the
                other checks of the entry still run"
        (is (str/includes? output "check has no :expect"))
        (is (str/includes? output "expected -"))
        (is (str/includes? output "too-low"))))
    (println "SKIP: no quint on PATH; the malformed-check task cases did not run")))

(deftest a-check-with-no-name-is-a-fail-line-not-a-throw
  (if (quint/resolve-quint)
    (let [{:keys [exit output]}
          (run-with-checks [{:id :a :kind :invariant :expect :holds}
                            {:id :b :kind :invariant :name "bounded" :expect :holds}])]
      (is (= 1 exit))
      (testing "nothing nil reaches the argv, and the good check beside it passes"
        (is (str/includes? output "check has no :name"))
        (is (str/includes? output "OK"))))
    (println "SKIP: no quint on PATH; the malformed-check task cases did not run")))

(deftest a-check-with-no-id-is-a-fail-line-not-a-throw
  (if (quint/resolve-quint)
    (let [{:keys [exit output]}
          (run-with-checks [{:kind :invariant :name "bounded" :expect :holds}])]
      (is (= 1 exit))
      (is (str/includes? output "check has no :id")))
    (println "SKIP: no quint on PATH; the malformed-check task cases did not run")))

(deftest an-entry-with-no-file-or-main-is-one-error-not-a-throw
  (if (quint/resolve-quint)
    (let [root (temp-dir)]
      (module! root "m" {:namespace 'tiny.generated.m
                         :behaviour [{:notation :quint :checks []}]})
      (let [outcome (atom nil)
            output (with-out-str (reset! outcome (workspace/run root ["behaviour"])))]
        (is (= 1 (:exit @outcome)))
        (is (str/includes? output "entry has no :file"))))
    (println "SKIP: no quint on PATH; the malformed entry case did not run")))

(deftest an-empty-environment-prints-unavailable-and-never-passes
  (let [root (temp-dir)]
    (fixture-module! root)
    (let [outcome (atom nil)
          output (with-out-str
                   (reset! outcome (#'workspace/run-behaviour root nil {})))]
      (is (= 1 (:exit @outcome)))
      (testing "the word is UNAVAILABLE, and it is not a pass"
        (is (str/includes? output "UNAVAILABLE"))
        (is (every? (comp false? :ok?) (:results @outcome)))))))

(deftest an-unknown-notation-prints-a-fail-line-and-exits-1
  (let [root (temp-dir)]
    (module! root "weird" {:namespace 'tiny.generated.weird
                           :behaviour [{:notation :tla :file "x.tla" :checks []}]})
    (let [outcome (atom nil)
          output (with-out-str (reset! outcome (workspace/run root ["behaviour"])))]
      (is (= 1 (:exit @outcome)))
      (testing "the notation is named and the line is a FAIL, not an UNAVAILABLE"
        (is (str/includes? output "FAIL"))
        (is (str/includes? output "unknown behaviour notation :tla"))
        (is (not (str/includes? output "UNAVAILABLE")))))))


