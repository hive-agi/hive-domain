(ns hive-domain.examples-order-test
  "`examples/order`, from the `.proto` file to the code of each language. The spec
   and the code are in Git, so this test writes both again and compares. The block
   the README marks with `emit: ...` must be what the run says.

   A language whose emitter is not on the classpath, or whose tools are not on
   PATH, is left out. The aliases :emit-js, :emit-elm and :emit-python add the
   other languages:

     clojure -M:test:emit-js:emit-elm:emit-python -n hive-domain.examples-order-test"
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.examples.order :as order]
            [hive-domain.fs :as fs]
            [hive-domain.readme-test :as readme]
            [hive-domain.workspace :as workspace])
  (:import [java.io File]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private example (io/file "examples" "order"))

(def ^:private proto-file "proto/order/v1/order.proto")

(defn temporary-directory
  "A new empty directory."
  ^File []
  (.toFile (Files/createTempDirectory "hive-domain-order" (make-array FileAttribute 0))))

(defn project
  "A directory with a copy of the example in `order`, the text of its `.proto` file
   gone through `edit`, and nothing generated."
  ^File [edit]
  (let [root (temporary-directory)
        copy (io/file root "order")
        vocabulary (pr-str (.getCanonicalPath (io/file "proto")))]
    (fs/write-text! (io/file copy "domain-gen.edn")
                    (str/replace (slurp (io/file example "domain-gen.edn"))
                                 "\"../../proto\"" vocabulary))
    (fs/write-text! (io/file copy proto-file) (edit (slurp (io/file example proto-file))))
    root))

(defn run
  "Run a task of the workspace on the module `order` of `root`. Answers
   `{:exit :last-line}`."
  [root task]
  (let [exit (atom nil)
        output (with-out-str
                 (reset! exit (:exit (workspace/run root [task "order"]))))]
    {:exit @exit :last-line (last (str/split-lines output))}))

(defn shown
  "The lines of the block of the README marked with `kind` and `subject`."
  [kind subject]
  (some #(when (= [kind subject] ((juxt :kind :subject) %)) (str/split-lines (:text %)))
        (readme/blocks "README.md")))

(defn- no-tool?
  "Does `line` say that a language was left out, and not that its code is wrong?"
  [line]
  (or (str/includes? line "emitter-not-on-the-classpath")
      (str/includes? line "gate-unavailable")))

(deftest the-spec-in-git-is-what-gen-writes
  (let [root (project identity)]
    (is (= 0 (:exit (run root "gen"))))
    (is (= (slurp (io/file example "src" "order.cljc"))
           (slurp (io/file root "order" "src" "order.cljc"))))))

(deftest gen-refuses-a-machine-that-can-get-stuck
  (let [root (project #(str/replace-first % "#{:shipped :cancelled}" "#{:shipped}"))
        refusal (try (run root "gen") (catch clojure.lang.ExceptionInfo e (ex-data e)))]
    (is (= [{:status :cancelled :total 20 :paid 0}]
           (-> refusal :errors first :states)))))

(deftest the-code-in-git-is-what-the-emitters-write
  (let [compiled (order/compiled)]
    (doseq [{:keys [directory] :as language} (filter order/installed? order/languages)
            :let [files (order/render compiled language)]]
      (testing directory
        (is (seq files))
        (doseq [[path text] files]
          (is (= text (slurp (io/file example "generated" directory path))) path))))))

(deftest every-language-that-runs-says-what-the-readme-shows
  (let [lines (order/lines (str (temporary-directory)))
        ran (remove no-tool? lines)]
    (is (= (count order/languages) (count (shown "emit" "the run"))))
    (is (seq ran))
    (is (= [] (remove (set (shown "emit" "the run")) ran)))))
