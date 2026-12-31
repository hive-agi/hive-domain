(ns hive-domain.evidence-one-status-test
  "An invariant that machines list has one status in a bundle: the weakest its
   machines reach. The counter runs 0, 1, 2 and stops, so `cap` (n <= 2) is
   inductive on it and false of the state n = 3 its type allows."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.joint-induction-test :as joint-test]
            [hive-domain.proof :as proof]
            [hive-domain.workspace :as workspace]
            [hive-domain.failure :as failure]
            [clojure.string :as str]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private n [:get [:var :state] :n])

(defn- capped
  "The counter that stops at 2, with `cap` requiring `assurance`."
  [assurance]
  (-> (#'joint-test/counter "one" {"cap" [:<= n 2]} {"up" [[:< n 2] [:+ n 1]]})
      (assoc-in [:machines :one/machine :terminal] [:= n 2])
      (assoc-in [:laws :one/cap :assurance] assurance)))

(defn- run-of [spec]
  (#'joint-test/pipeline spec @#'joint-test/oracle))

(deftest an-invariant-proven-by-induction-meets-a-requirement-of-proven
  (let [{:keys [bundle statuses audit verdict]} (run-of (capped :proven))]
    (is (= {:one/cap :proven} statuses))
    (is (= :proven (get-in bundle [:laws :one/cap :status])))
    (is (= [] audit))
    (is (= :verified verdict))
    (is (= 0 (#'workspace/prove-exit [{:verdict verdict}])))))

(defn- on-two-machines
  "`capped`, listed by a second machine that climbs to 3, where `cap` is false."
  [assurance]
  (let [spec (capped assurance)
        machine (get-in spec [:machines :one/machine])
        climb (assoc (get-in machine [:transitions :one/up]) :id :one/climb :guard [:< n 3])]
    (assoc-in spec [:machines :one/other]
              (assoc machine :terminal [:= n 3] :transitions {:one/climb climb}))))

(deftest the-weakest-machine-decides
  (let [{:keys [bundle audit verdict]} (run-of (on-two-machines :proven))]
    (is (= [:proven :unproven]
           (map #(get-in bundle [:machines % :invariants :one/cap :status])
                [:one/machine :one/other])))
    (is (= :unproven (get-in bundle [:laws :one/cap :status])))
    (is (= [] audit))
    (is (= :below-assurance verdict))
    (is (= [{:law :one/cap :reason :kernel-refused :machines [:one/other]}]
           (evidence/without-evidence bundle)))))

(deftest a-refutation-on-one-machine-fails-the-law
  (let [spec (on-two-machines :tested)
        artifact (domain/compile-domain spec)
        bundle (evidence/bundle (proof/prove! artifact (#'joint-test/oracle artifact))
                                {:module "one"
                                 :model-checks {:one/other {:verdict :violated :laws [:one/cap]
                                                            :violated [:one/cap]}}})]
    (is (= :failed (get-in bundle [:laws :one/cap :status])))
    (is (= [] (evidence/audit bundle)))
    (is (= :failures (evidence/run-verdict spec bundle)))))

(deftest an-edited-status-is-refused
  (let [spec (on-two-machines :tested)
        {:keys [bundle]} (run-of spec)
        law [:laws :one/cap :status]
        row [:machines :one/other :invariants :one/cap :status]]
    (doseq [[edited paths] [[(assoc-in bundle law :proven) [(pop law)]]
                            [(assoc-in bundle row :proven) [(pop row)]]
                            [(-> bundle (assoc-in law :proven) (assoc-in row :proven))
                             [(pop law) (pop row)]]]]
      (is (= (set paths) (set (map :path (evidence/audit edited)))))
      (is (= :unsupported (evidence/run-verdict edited)))
      (is (= :unsupported (evidence/run-verdict spec edited)))))
  (testing "a row written under the older rule is refused by name"
    (is (= [{:path [:laws :one/cap] :claimed :unproven :supported :proven}]
           (evidence/audit (assoc-in (:bundle (run-of (capped :tested)))
                                     [:laws :one/cap :status] :unproven))))))

(deftest a-certificate-named-by-a-listed-law-still-has-to-state-it
  (let [spec (assoc-in (capped :proven) [:laws :one/cap :assert] [:<= n 3])
        {:keys [bundle verdict]} (run-of spec)
        forged (assoc-in bundle [:certificates :one/cap :prop] '(<= Int 0 0))]
    (is (= :one/cap (get-in bundle [:laws :one/cap :certificate])))
    (is (= :verified verdict))
    (is (contains? (set (map :path (evidence/declaration-mismatches spec forged)))
                   [:laws :one/cap]))
    (is (= :unsupported (evidence/run-verdict spec forged)))))

(deftest induction-on-a-machine-proves-nothing-of-an-operation
  (let [{:keys [bundle]} (run-of (capped :tested))
        spec {:operations {:one/op {:methods [{:law :one/cap}]}}}]
    (is (= :proven (get-in bundle [:laws :one/cap :status])))
    (is (= :unproven (#'evidence/operation-status spec bundle :one/op)))))

(defn- with-plain-law
  "`capped` with one more invariant law, which no machine lists."
  [assertion]
  (assoc-in (capped :proven) [:laws :one/plain]
            {:kind :invariant :params {:state :one/state}
             :assert assertion :targets #{:ansatz}}))

(deftest a-plain-law-the-kernel-did-not-prove-leaves-a-trace
  (doseq [[assertion reason failure] [[[:<= n 2] :kernel-refused :kernel-refused]
                                      [[:<= [:* n n] 9] :nonlinear-product :not-lowerable]]
          :let [{:keys [bundle audit verdict]} (run-of (with-plain-law assertion))]]
    (testing reason
      (is (= {:kind :invariant :status :unproven :reason reason}
             (get-in bundle [:laws :one/plain])))
      (is (= [{:subject {:law :one/plain} :reason failure}] (:failures bundle)))
      (is (= [{:law :one/plain :reason reason}] (evidence/without-evidence bundle)))
      (is (= [] audit))
      (is (= :verified verdict) "an open law alone fails no run"))))

(deftest a-refuted-plain-law-fails-the-run
  (let [artifact (assoc (domain/compile-domain (with-plain-law [:<= n 2]))
                        :proofs {:one/plain {:law :one/plain :status :refuted}})
        bundle (evidence/bundle artifact {:module "one"})]
    (is (= [{:subject {:law :one/plain} :reason :refuted}] (failure/failures bundle)))
    (is (= :failures (evidence/run-verdict bundle)))
    (is (= 1 (#'workspace/prove-exit [{:verdict (evidence/run-verdict bundle)}])))))

(deftest the-last-lines-name-each-law-without-evidence
  (let [result {:module "one" :verdict :verified :invariants [:proven]
                :without-evidence [{:law :one/cap :reason :kernel-refused
                                    :machines [:one/other]}
                                   {:law :one/plain :reason :nonlinear-product}]}
        lines (str/split-lines (with-out-str (#'workspace/print-prove-verdict [result])))]
    (is (= ["OK 1 module(s) verified"
            "NO EVIDENCE one: :one/cap on :one/other :kernel-refused"
            "NO EVIDENCE one: :one/plain :nonlinear-product"]
           lines))
    (is (= 0 (#'workspace/prove-exit [result])))))
