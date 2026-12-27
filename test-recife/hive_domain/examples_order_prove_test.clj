(ns hive-domain.examples-order-prove-test
  "The `prove` task on `examples/order`, with the real kernel and the real model
   checker. It starts from the `.proto` file and runs on a copy. The blocks the
   README marks with `prove: ...` must be what the runs say. Needs the aliases
   :test, :test-tla, :test-kernel and :recife-test and a directory classes/; a
   missing tool is a failure here, never a skip."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.evidence :as evidence]
            [hive-domain.examples-order-test :as order]
            [hive-domain.examples.evidence :as example-evidence]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- proved
  "Run `gen` and `prove` on a copy of the example whose `.proto` text went through
   `edit`. Answers `{:exit :last-line :bundle}`."
  [edit]
  (let [root (order/project edit)]
    (is (= 0 (:exit (order/run root "gen"))))
    (assoc (order/run root "prove")
           :bundle (evidence/read (io/file root "order" "src" "order.evidence.edn")))))

(def ^:private false-promise
  "Every open order ends. Nobody has to pay, so this is false."
  (str "  option (hive.domain.v1.law) =\n"
       "    \"{:id :order/open-order-ends :kind :leads-to :params {:state :order.v1/order}\"\n"
       "    \" :when [:= [:get [:var :state] :status] :open]\"\n"
       "    \" :assert [:not= [:get [:var :state] :status] :open]}\";\n"
       "  option (hive.domain.v1.machine_liveness) = \":order/open-order-ends\";\n\n"))

(defn- before
  "A function that puts `text` before the first `anchor` of a source."
  [anchor text]
  (fn [source]
    (assert (str/includes? source anchor))
    (str/replace-first source anchor (str text anchor))))

(defn- without-law
  "`source` without the law that a cancelled order holds no money."
  [source]
  (let [start (str/index-of source "  // Safety: a cancelled order holds no money.")
        end (str/index-of source "  // Safety: no order goes out before")]
    (str (subs source 0 start) (subs source end))))

(defn- says-what-the-readme-shows []
  (let [{:keys [exit last-line bundle]} (proved identity)]
    (is (= 0 exit))
    (is (= "OK 1 module(s) verified" last-line))
    (is (= [] (evidence/audit bundle)))
    (is (= (order/shown "prove" "the order") (vec (example-evidence/summary bundle))))))

(defn- refuses-a-promise-nobody-can-keep []
  (let [{:keys [exit last-line bundle]} (proved (before "  rpc Pay(" false-promise))]
    (is (= 1 exit))
    (is (= (order/shown "prove" "the false promise") [last-line]))
    (testing "the model checker shows an order that stays open, not paid in full"
      (let [states (map :hive-domain/state
                        (get-in bundle [:model-checks :order.v1/orders
                                        :counterexample :states]))]
        (is (= #{:open} (set (map :status states))))
        (is (< (:paid (last states)) 20))))))

(defn- refuses-a-condition-no-law-explains []
  (let [{:keys [exit bundle]} (proved without-law)]
    (is (= 1 exit))
    (is (= #{:order.v1/cancel :order.v1/pay}
           (set (for [{:keys [reason subject]} (:failures bundle)
                      :when (= :mutant-survived reason)]
                  (:transition subject)))))))

;; One test, in this order. The kernel keeps every theorem of a JVM by its name,
;; and another set of laws states other theorems under the same names. So the run
;; that must be proven comes first.
(deftest ^:kernel prove-on-the-order
  (testing "the example as it is" (says-what-the-readme-shows))
  (testing "a false liveness law" (refuses-a-promise-nobody-can-keep))
  (testing "a guard without a reason" (refuses-a-condition-no-law-explains)))
