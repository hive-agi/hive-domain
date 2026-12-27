(ns hive-domain.evidence-package-test
  "`<module>.evidence.edn` is on the resource path of the built jar. The jar
   plan of the :build alias (hive-build) copies every `:src-dirs` root of
   version.edn to the jar root, and a bundle is written under the module's
   output directory, so listing that directory in `:src-dirs` is all it takes.
   The test runs the plan's own copy step into a class directory and reads the
   bundle back from it. Without hive-build on the classpath (alias :test-build)
   it says it measured nothing."
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.evidence :as evidence]
            [hive-domain.module :as module]
            [hive-domain.workspace :as workspace]
            [hive-domain.fs :as fs])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- temp-dir ^java.io.File []
  (.toFile (Files/createTempDirectory "hive-domain-package" (make-array FileAttribute 0))))

(defn- module-with-bundle!
  "A module `tiny` under a fresh root whose bundle is written by `prove-module!`."
  [root]
  (let [dir (io/file root "tiny")]
    (fs/write-text! (io/file dir "domain-gen.edn")
                    "{:namespace tiny.generated.tiny :output-dir \"src-generated\" :domain-version \"0.1.0\"}\n")
    (fs/write-text! (io/file dir "src-generated" "tiny" "generated" "tiny.cljc")
                    (str "(ns tiny.generated.tiny)\n\n(def spec\n  "
                         (pr-str {:domain/id :tiny/v1 :domain/version "0.1.0"
                                  :types {:tiny/value {:schema [:map {:closed true}
                                                                [:tiny.value/n [:int {:min 0}]]]}}
                                  :operations {} :laws {} :machines {}})
                         ")\n"))
    (let [module (module/describe dir)]
      (workspace/prove-module! module {:prove (fn [_] {:status :error})
                                       :verify (fn [_] false)}
                               {} {:versions {:hive-domain "t"}})
      module)))

(defn- jar-copy-dirs
  "The source directories the jar plan of project `src-dirs` copies, via the
   plan namespace of hive-build."
  [src-dirs]
  (let [project (requiring-resolve 'hive-build.promote.project/project)
        plan (requiring-resolve 'hive-build.pipeline.plan/plan)
        steps (plan :task/jar
                    (project {:lib 'io.github.hive-agi/tiny-domain :src-dirs src-dirs
                              :publish :none} "0.1.0")
                    {:facts/unpackaged-roots []})]
    (into [] (comp (filter #(= :step/copy-dir (:step/kind %))) (mapcat :step/src-dirs)) steps)))

(deftest the-bundle-is-on-the-resource-path-of-the-built-jar
  (if-not (try (requiring-resolve 'hive-build.pipeline.plan/plan) (catch Throwable _ nil))
    (println "SKIP: hive-build is not on the classpath (alias :test-build);"
             "the packaging of the bundle was not measured")
    (let [root (temp-dir)
          module (module-with-bundle! root)
          bundle-file (evidence/bundle-file (module/output-dir module) "tiny")
          class-dir (io/file root "classes")
          copy-dir (requiring-resolve 'clojure.tools.build.api/copy-dir)]
      (is (.isFile bundle-file))
      (testing "the jar plan copies the module's output directory"
        (is (= ["src-generated" "resources"] (jar-copy-dirs ["src-generated" "resources"]))))
      (testing "after the copy the bundle is a resource at the root of the jar"
        (copy-dir {:src-dirs [(str (io/file (:dir module) "src-generated"))]
                   :target-dir (str class-dir)})
        (let [packaged (io/file class-dir "tiny.evidence.edn")]
          (is (.isFile packaged))
          (is (= (evidence/read bundle-file) (evidence/read packaged)))))
      (testing "a source root that omits the output directory leaves the bundle out"
        (is (not (some #{"src-generated"} (jar-copy-dirs ["src" "resources"]))))))))
