(ns hive-domain.evidence-live-test
  "An evidence bundle over the REAL hive-ansatz ports and Ansatz kernel: prove,
   write, read and verify. Without hive-ansatz and the kernel on the classpath
   the test says it measured nothing; see `proof-ansatz-live-test` for how to
   put them there. A theorem name is installed in the kernel environment of the
   JVM, so each run proves under fresh ids."
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.proof :as proof]
            [hive-domain.workspace :as workspace]
            [hive-domain.kernel-skip :as kernel])
  (:import [java.io File]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- spec
  "A machine under ids unique to `run`: `:conserved` is inductive, `:low` is
   not, and a liveness law rides along."
  [run]
  (let [id (fn [label] (keyword (str "bundle" run) label))
        n [:get [:var :state] :n]
        m [:get [:var :state] :m]
        by [:get [:var :input] :by]]
    {:domain/id (id "v1")
     :domain/version "0.1.0"
     :types {(id "state") [:map {:closed true}
                           [:n [:int {:min 0 :max 3}]]
                           [:m [:int {:min 0 :max 3}]]]
             (id "input") [:map {:closed true} [:by [:int {:min 1 :max 1}]]]}
     :operations {}
     :laws {(id "conserved") {:kind :invariant
                              :params {:state (id "state")}
                              :assert [:= [:+ n m] 3]
                              :targets #{:ansatz}}
            (id "low") {:kind :invariant
                        :params {:state (id "state")}
                        :assert [:<= n 2]
                        :targets #{:ansatz}}
            ;; no invariant of the machine: a plain law its type implies
            (id "floor") {:kind :invariant
                          :params {:state (id "state")}
                          :assert [:>= n 0]
                          :targets #{:ansatz}}
            (id "drained") {:kind :liveness
                            :params {:state (id "state")}
                            :assert [:= m 0]
                            :targets #{:recife}}}
     :machines {(id "machine")
                {:state (id "state")
                 :initial {:n 0 :m 3}
                 :commands {}
                 :invariants [(id "conserved") (id "low")]
                 :liveness [(id "drained")]
                 ;; every unit moved: m = 0 is the declared end
                 :terminal [:= m 0]
                 :transitions
                 {(id "move") {:id (id "move")
                               :state (id "state")
                               :input (id "input")
                               :input-domain [{:by 1}]
                               :guard [:> m 0]
                               :updates {:n [:+ n by] :m [:- m by]}}}}}
     :ids {:machine (id "machine") :conserved (id "conserved")
           :low (id "low") :drained (id "drained")}}))

(deftest ^:kernel a-bundle-is-proven-written-read-and-verified-by-the-kernel
  (let [store (.toFile (Files/createTempDirectory "hive-domain-evidence-live"
                                                  (make-array FileAttribute 0)))
        ports (workspace/ansatz-ports store)]
    (if-not ports
      (kernel/skip! "the live evidence bundle was not measured")
      (let [{:keys [ids] :as full} (spec (System/nanoTime))
            domain-spec (dissoc full :ids)
            artifact (domain/compile-domain domain-spec)
            backend (proof/ansatz-backend ports)
            proven (proof/prove! artifact backend)
            bundle (evidence/bundle proven {:module "live"
                                            :versions (workspace/tool-versions)})
            file (io/file store "live.evidence.edn")
            {:keys [machine conserved low drained]} ids
            invariants (get-in bundle [:machines machine :invariants])]
        (testing "the bundle conforms and every status is backed by its data"
          (is (nil? (evidence/explain bundle)) (pr-str (evidence/explain bundle)))
          (is (= [] (evidence/audit bundle))))
        (testing "the inductive invariant is proven by kernel certificates that do
                  not assume the one a step breaks"
          (is (= :proven (get-in invariants [conserved :status])))
          (is (= #{conserved}
                 (into #{} (mapcat #(get-in bundle [:certificates % :assumes]))
                       (get-in invariants [conserved :obligations]))))
          (testing "and so is its law entry, without a certificate: over arbitrary
                    states it is not provable"
            (is (= {:kind :invariant :status :proven}
                   (get-in bundle [:laws conserved])))))
        (testing "the invariant a step breaks is not proven, and liveness never is"
          (is (= :unproven (get-in invariants [low :status])))
          (is (= :open (get-in bundle [:inductive machine low :status])))
          (is (= :unproven (get-in bundle [:laws drained :status]))))
        (testing "it round-trips through its file"
          (is (= (.getCanonicalPath file) (evidence/write! file bundle)))
          (is (= bundle (evidence/read file))))
        (let [stored (evidence/read file)]
          (testing "a stored bundle verifies through the kernel without search"
            (let [result (evidence/verify artifact backend stored)]
              (is (true? (:ok? result)) (pr-str (dissoc result :certificates)))
              (is (= :verified (:reason result)))
              (is (seq (:certificates result)))
              (is (every? #{:valid} (vals (:certificates result))))))
          (testing "a changed spec makes it stale"
            (is (= :stale
                   (evidence/status
                    (assoc-in domain-spec [:laws low :assert]
                              [:<= [:get [:var :state] :n] 3])
                    stored))))
          (testing "a tampered certificate fails verification"
            ;; `floor` and `conserved` are stamped :proven by theirs, so the stamp
            ;; is unsupported; the one `low` has, on which no stamp rests, fails
            ;; on replay
            (doseq [[id reason] [[(keyword (namespace machine) "floor") :unsupported]
                                 [(first (get-in invariants [conserved :obligations]))
                                  :unsupported]
                                 [(first (filter (:certificates stored)
                                                 (get-in invariants [low :obligations])))
                                  :certificate-failed]]
                    :let [tampered (assoc-in stored [:certificates id :prop]
                                             '(= Int 1 1))
                          result (evidence/verify artifact backend tampered)]]
              (is (= [] (evidence/audit tampered)) "the bundle alone cannot tell")
              (is (false? (:ok? result)))
              (is (= reason (:reason result)))
              (is (= {id :stale} (:failed result)))))
          (testing "a changed artifact no longer verifies"
            (let [id (first (keys (:certificates stored)))
                  address (get-in stored [:certificates id :artifact])
                  ^File artifact-file (io/file store
                                               (str (subs address 7) ".cbor"))]
              (spit artifact-file "x" :append true)
              (let [result (evidence/verify artifact backend stored)]
                (is (false? (:ok? result)))
                (is (contains? (:failed result) id))))))))))
