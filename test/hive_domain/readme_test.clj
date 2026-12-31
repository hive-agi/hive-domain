(ns hive-domain.readme-test
  "Keeps the texts for new readers true. In README.md, in doc/tutorial.md, in
   doc/first-use.md and in the README files under examples/ an HTML comment right
   before a code block says where the block comes from:

     <!-- source: FILE -->        the block is a part of FILE, word for word
     <!-- output: NAMESPACE -->   the block is what `NAMESPACE/-main` prints
     <!-- part of output: NS -->  the block is a part of what it prints
     <!-- program: NAME -->       the block is a whole program with a `-main`
     <!-- output of NAME -->      the block is what program NAME prints
     <!-- emit: ... -->           compared by `examples-order-test`
     <!-- prove: ... -->          compared by `examples-box-office-prove-test` and
                                  `examples-order-prove-test`

   Relative links must name a file that exists."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [clojure.edn :as edn]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def documents
  "The texts this test reads."
  ["README.md" "doc/tutorial.md" "doc/first-use.md" "examples/README.md"
   "examples/box-office/README.md"])

(def ^:private marked-block
  #"(?m)^<!-- (source|part of output|output of|output|program|prove|emit):? ([^\n]+?) -->\n```\w*\n((?s:.*?))^```$")

(defn blocks
  "The marked code blocks of the text file `path`, in order, as
   `{:kind :subject :text}`."
  [path]
  (mapv (fn [[_ kind subject text]] {:kind kind :subject subject :text text})
        (re-seq marked-block (slurp path))))

(defn- of-kind [path kind]
  (filter #(= kind (:kind %)) (blocks path)))

(defn- printed
  "What the `-main` of namespace `ns-sym` prints."
  [ns-sym]
  (with-out-str ((ns-resolve ns-sym '-main))))

(defn- printed-by-example [subject]
  (let [ns-sym (symbol subject)]
    (require ns-sym)
    (printed ns-sym)))

(defn- printed-by-program
  "Load the program `text`, run its `-main`, and answer what it prints."
  [text]
  (binding [*ns* *ns*]
    (load-string text)
    (printed (second (read-string text)))))

(deftest every-shown-source-is-in-its-file
  (doseq [path documents
          {:keys [subject text]} (of-kind path "source")]
    (is (str/includes? (slurp subject) text) (str path " shows a stale " subject))))

(deftest every-shown-output-is-what-the-example-prints
  (doseq [path documents]
    (doseq [{:keys [subject text]} (of-kind path "output")]
      (is (= (printed-by-example subject) text) (str path ", " subject)))
    (doseq [{:keys [subject text]} (of-kind path "part of output")]
      (is (str/includes? (printed-by-example subject) text) (str path ", " subject)))))

(deftest every-shown-program-prints-what-is-shown
  (doseq [path documents
          {:keys [subject text]} (of-kind path "program")
          :let [shown (filter #(= subject (:subject %)) (of-kind path "output of"))]]
    (is (= 1 (count shown)) (str path " shows one output of " subject))
    (is (= (printed-by-program text) (:text (first shown))) (str path ", " subject))))

(deftest the-repair-the-tutorial-names-repairs-the-program
  (let [program (:text (first (of-kind "doc/tutorial.md" "program")))
        repaired (str/replace program "(- price coupon)" "(max 0 (- price coupon))")]
    (is (not= program repaired))
    (is (= "231 baskets, 0 break the law\n" (printed-by-program repaired)))
    (is (str/includes? (slurp "doc/tutorial.md") "`231 baskets, 0 break the law`"))))

(deftest the-shown-deps-name-the-versions-this-repository-runs
  (let [shown (->> (of-kind "doc/tutorial.md" "prove")
                   (filter #(= "the deps.edn" (:subject %)))
                   first :text edn/read-string)
        aliases (:aliases (edn/read-string (slurp "deps.edn")))
        own (apply merge (map #(get-in aliases [% :extra-deps])
                              [:test-tla :test-kernel :recife-test]))]
    (is (= own (get-in shown [:aliases :prove :extra-deps])))))

(deftest the-readme-has-marked-blocks
  (testing "a marker the pattern no longer reads would check nothing"
    (doseq [path documents]
      (is (= (count (re-seq #"(?m)^<!-- " (slurp path)))
             (count (blocks path)))
          path))
    (is (<= 5 (count (blocks "README.md"))))
    (is (<= 5 (count (blocks "doc/tutorial.md"))))))

(deftest every-relative-link-names-a-file
  (doseq [path (into documents ["doc/reference.md" "CHANGELOG.md"])
          [_ target] (re-seq #"(?:\]\(|src=\"|href=\")([^)\s\"#]+)" (slurp path))
          :when (not (re-find #"^[a-z]+:" target))]
    (is (.exists (io/file (.getParentFile (.getAbsoluteFile (io/file path))) target))
        (str path " links to " target))))
