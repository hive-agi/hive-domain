(ns hive-domain.examples-box-office-prove-test
  "The `prove` task on `examples/box-office`, with the real kernel and the real
   model checker. It runs on a copy, so the example directory stays clean. The
   blocks its README and doc/tutorial.md mark with `prove: ...` must be what the
   runs say. Needs the aliases :test, :test-tla, :test-kernel and :recife-test
   and a directory classes/; a missing tool is a failure here, never a skip."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.evidence :as evidence]
            [hive-domain.examples.evidence :as example-evidence]
            [hive-domain.fs :as fs]
            [hive-domain.readme-test :as readme]
            [hive-domain.workspace :as workspace])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private example (io/file "examples" "box-office"))

(defn- proved
  "Run `prove` on a copy of the example whose source text went through `edit`.
   Answers `{:exit :last-line :summary :bundle}`."
  [edit]
  (let [root (.toFile (Files/createTempDirectory "hive-domain-box-office"
                                                 (make-array FileAttribute 0)))
        copy (io/file root "box-office")
        exit (atom nil)]
    (fs/write-text! (io/file copy "domain-gen.edn") (slurp (io/file example "domain-gen.edn")))
    (fs/write-text! (io/file copy "src" "box_office.cljc")
                    (edit (slurp (io/file example "src" "box_office.cljc"))))
    (let [output (with-out-str
                   (reset! exit (:exit (workspace/run root ["prove" "box-office"]))))
          bundle (evidence/read (io/file copy "src" "box-office.evidence.edn"))]
      {:exit @exit
       :last-line (last (str/split-lines output))
       :summary (vec (example-evidence/summary bundle))
       :bundle bundle})))

(defn- with-false-law
  "`source` with the false law of the README added to the laws and the machine."
  [source]
  (let [law (:text (first (filter #(= ["prove" "the false law"] ((juxt :kind :subject) %))
                                  (readme/blocks "examples/box-office/README.md"))))]
    (-> source
        (str/replace-first ";; In every state: no seat is lost."
                           (str (str/trim law) "\n    ;; In every state: no seat is lost."))
        (str/replace-first ":invariants [:tickets/seats-add-up]"
                           ":invariants [:tickets/seats-add-up :tickets/never-sold-out]"))))

(defn- shown
  "The marked blocks `subject` of every text, as vectors of lines."
  [subject]
  (for [path readme/documents
        block (readme/blocks path)
        :when (= ["prove" subject] [(:kind block) (:subject block)])]
    (str/split-lines (:text block))))

(deftest ^:kernel prove-says-what-the-readme-shows
  (let [{:keys [exit last-line summary bundle]} (proved identity)]
    (is (= 0 exit))
    (is (= "OK 1 module(s) verified" last-line))
    (is (= {:recife {:status :ran}} (:tools bundle)))
    (is (= [] (evidence/audit bundle)))
    (is (seq (shown "the summary")))
    (doseq [lines (shown "the summary")]
      (is (= summary lines)))))

(deftest ^:kernel a-false-law-fails-with-its-counterexample
  (let [{:keys [exit last-line summary bundle]} (proved with-false-law)]
    (is (= 1 exit))
    (is (str/starts-with? last-line "FAILED box-office: failures"))
    (testing "the counterexample is the way from five free seats to none"
      (is (= [5 4 3 2 1 0]
             (map (comp :free :hive-domain/state)
                  (get-in bundle [:laws :tickets/never-sold-out :refuted
                                  :counterexample :states])))))
    (is (seq (shown "the summary with the false law")))
    (doseq [lines (shown "the summary with the false law")]
      (is (= summary lines)))))

(deftest ^:kernel a-false-law-of-an-operation-stays-open
  ;; doc/tutorial.md says so under Limits. When this fails, `prove` became
  ;; stricter: change the tutorial.
  (let [{:keys [exit summary]}
        (proved #(str/replace-first
                  % "[:* [:get [:var :input] :seats] [:get [:var :input] :price]]"
                  "[:+ [:get [:var :input] :seats] 1 [:get [:var :output] :total]]"))]
    (is (= 0 exit))
    (is (= "total-is-seats-times-price: unproven, no evidence" (last summary)))))

(defn- shop
  "Run `prove` on a project `shop` made of the blocks of doc/tutorial.md, the
   source of the till going through `edit`. Answers `{:exit :lines :bundle}`, the
   path of the project written as the tutorial writes it."
  [edit]
  (let [root (.toFile (Files/createTempDirectory "hive-domain-shop"
                                                 (make-array FileAttribute 0)))
        project (.getCanonicalFile (io/file root "shop"))
        block (fn [subject] (str/join "\n" (first (shown subject))))
        exit (atom nil)]
    (fs/write-text! (io/file project "domain-gen.edn") (block "domain-gen.edn"))
    (fs/write-text! (io/file project "src" "till.cljc") (edit (block "the till")))
    (let [output (with-out-str (reset! exit (:exit (workspace/run project ["prove"]))))]
      {:exit @exit
       :lines (mapv #(str/replace % (str project) "/home/you/shop")
                    (str/split-lines output))
       :bundle (evidence/read (io/file project "src" "shop.evidence.edn"))})))

(deftest ^:kernel the-till-of-the-tutorial-is-proven
  (let [{:keys [exit lines bundle]} (shop identity)]
    (is (= 0 exit))
    (is (= (first (shown "the end of the till run")) (vec (take-last 2 lines))))
    (is (= :proven (get-in bundle [:machines :till/till :invariants
                                   :till/never-below-zero :status])))
    (is (= :model-checked (get-in bundle [:laws :till/never-below-zero :status])))))

(deftest ^:kernel the-old-mistake-in-the-till-is-found
  (let [{:keys [exit lines bundle]}
        (shop #(str/replace-first % "[:max 0 [:- [:get [:var :state] :to-pay] 10]]"
                                  "[:- [:get [:var :state] :to-pay] 10]"))]
    (is (= 1 exit))
    (is (= (first (shown "the end of the broken till run")) (vec (take-last 1 lines))))
    (is (= {:to-pay -3 :coupons 0}
           (:hive-domain/state
            (last (get-in bundle [:laws :till/never-below-zero :refuted
                                  :counterexample :states])))))))
