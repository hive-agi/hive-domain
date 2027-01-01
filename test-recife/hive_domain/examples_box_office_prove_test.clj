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
   Answers `{:exit :lines :summary :bundle}`."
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
       :lines (str/split-lines output)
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
  (let [{:keys [exit lines summary bundle]} (proved identity)]
    (is (= 0 exit))
    (is (= (first (shown "the end of the run")) (vec (take-last 2 lines))))
    (is (= {:recife {:status :ran}} (:tools bundle)))
    (is (= [] (evidence/audit bundle)))
    (is (seq (shown "the summary")))
    (doseq [block (shown "the summary")]
      (is (= summary block)))))

(deftest ^:kernel a-false-law-fails-with-its-counterexample
  (let [{:keys [exit lines summary bundle]} (proved with-false-law)
        [failed open] (take-last 2 lines)]
    (is (= 1 exit))
    (is (str/starts-with? failed "FAILED box-office: failures"))
    (testing "the law nobody could prove is named after the failure"
      (is (= (last (first (shown "the end of the run"))) open)))
    (testing "the counterexample is the way from five free seats to none"
      (is (= [5 4 3 2 1 0]
             (map (comp :free :hive-domain/state)
                  (get-in bundle [:laws :tickets/never-sold-out :refuted
                                  :counterexample :states])))))
    (testing "the proof of the other law does not assume the false one"
      (is (= #{:tickets/seats-add-up}
             (into #{}
                   (mapcat #(get-in bundle [:certificates % :assumes]))
                   (get-in bundle [:machines :tickets/box-office :invariants
                                   :tickets/seats-add-up :obligations])))))
    (is (seq (shown "the summary with the false law")))
    (doseq [block (shown "the summary with the false law")]
      (is (= summary block)))))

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
  (let [{:keys [exit lines bundle]} (shop identity)
        law (get-in bundle [:laws :till/never-below-zero])]
    (is (= 0 exit))
    (is (= (first (shown "the end of the till run")) (vec (take-last 2 lines))))
    (is (= :proven (get-in bundle [:machines :till/till :invariants
                                   :till/never-below-zero :status])))
    (testing "the law has the status of its machine, and keeps what the model checker found"
      (is (= :proven (:status law)))
      (is (= :till/till (get-in law [:model-checked :machine])))
      (is (not (contains? law :certificate))))))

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

(deftest ^:kernel a-required-proof-is-met-by-the-proof-on-the-machine
  ;; doc/reference.md says so under "Exit status". The type allows numbers below
  ;; zero, so no proof over every value of the type exists.
  (let [requiring (fn [level]
                    (shop #(str/replace-first % "{:kind   :invariant"
                                              (str "{:kind   :invariant\n     :assurance " level))))
        {:keys [exit bundle]} (requiring :proven)]
    (is (= 0 exit))
    (is (every? #(= :pass (:verdict %)) (:assurance bundle)))
    (testing "the law cannot stand without the machine row it rests on"
      (is (= :unsupported
             (evidence/run-verdict
              (assoc-in bundle [:machines :till/till :invariants :till/never-below-zero]
                        {:kind :invariant :status :unproven})))))
    (testing "a proof meets the weaker requirement too"
      (is (= 0 (:exit (requiring :model-checked)))))))

(defn- with-second-rule
  "`source` of the till with the second rule of the tutorial added to the laws
   and the machine. Its ids are `:open-till/..`: the kernel keeps the theorems of
   a JVM by name, and beside a second rule the step of the first one is another
   theorem than the one the tests above prove."
  [source]
  (-> source
      (str/replace-first "   {:till/never-below-zero"
                         (str "   {" (str/trim (str/join "\n" (first (shown "the second rule"))))
                              "\n    :till/never-below-zero"))
      (str/replace-first ":invariants [:till/never-below-zero]"
                         ":invariants [:till/never-below-zero :till/coupon-pays-all]")
      (str/replace ":till/" ":open-till/")))

(deftest ^:kernel a-verified-run-may-hold-open-invariants
  (let [ending (fn [subject {:keys [lines]}]
                 (let [block (first (shown subject))]
                   (is (= block (mapv #(str/replace % ":open-till/" ":till/")
                                      (take-last (count block) lines))))))
        run (shop with-second-rule)
        entry #(get-in (:bundle run) [:machines :open-till/till :invariants %])]
    (is (= 0 (:exit run)))
    (ending "the end of the run with an open rule" run)
    (testing "the model checker accepts the second rule, and the first is proven without it"
      (is (= [:proven :model-checked]
             (map (comp :status entry) [:open-till/never-below-zero :open-till/coupon-pays-all]))))
    (testing "a required proof fails the run, a required model check does not"
      (let [requiring (fn [level]
                        (shop #(str/replace-first
                                (with-second-rule %)
                                ":open-till/coupon-pays-all\n    {:kind"
                                (str ":open-till/coupon-pays-all\n    {:assurance " level " :kind"))))
            proof (requiring :proven)]
        (is (= 1 (:exit proof)))
        (is (= :below-assurance (evidence/run-verdict (:bundle proof))))
        (ending "the end of the run that requires a proof" proof)
        (is (= 0 (:exit (requiring :model-checked))))))))
