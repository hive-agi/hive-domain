(ns hive-domain.liveness-ownership-test
  (:require [clojure.edn :as edn]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.kernel-skip :as skip]
            [hive-domain.liveness-test :refer [tank machine law move entry m n]]
            [hive-domain.lower.inductive :as inductive]
            [hive-domain.lower.liveness :as liveness]
            [hive-domain.proof :as proof]
            [hive-domain.tools :as tools]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn with-kernel [f]
  (let [dir (.toFile (java.nio.file.Files/createTempDirectory
                      "liveness-ownership" (make-array java.nio.file.attribute.FileAttribute 0)))]
    (if-let [ports (tools/ansatz-ports dir)]
      (f (proof/ansatz-backend ports) dir)
      (skip/skip! "liveness ownership and fair cycles"))))

(defn bundle [artifact backend]
  (evidence/bundle (proof/prove! artifact backend) {:module "ownership"}))

(defn relation [claim] {:kind :relation :params {} :assert claim :targets #{:ansatz}})

(defn- duplicate-id [f]
  (try (f) nil
       (catch clojure.lang.ExceptionInfo e (:error (ex-data e)))))

(deftest ^:kernel collision-does-not-certify-a-false-source-law
  (with-kernel
    (fn [backend _]
      (let [legacy :wf1/rank_4_12_tank.machine_4_23_tank.eventually-drained_0
            rank (liveness/obligation-id machine law 0)
            spec (assoc-in tank [:laws legacy] (assoc (relation false) :assurance :proven))
            compiled (domain/compile-domain spec)
            b (bundle compiled backend)
            duplicate :hive-domain.lower.obligation-id/duplicate
            ind-path [:machines machine :ansatz :obligations]]
        (is (= :unproven (get-in b [:laws legacy :status])))
        (is (= :proven (get-in b [:laws law :status])))
        (is (= :below-assurance (:reason (evidence/verify compiled backend b))))
        (is (not (:valid? (domain/check (assoc-in tank [:laws rank] (relation false))))))
        (testing "a hostile/custom lowering cannot bypass the collision check"
          (let [ob (get-in compiled (conj ind-path rank))
                collided (assoc-in compiled (conj ind-path legacy) (assoc ob :law legacy))
                other (assoc-in compiled [:machines :tank/other :ansatz :obligations rank]
                                (assoc ob :machine :tank/other))]
            (is (= duplicate (duplicate-id #(proof/prove! collided backend))))
            (is (= duplicate (duplicate-id #(proof/reverify collided backend (:certificates b)))))
            (is (= duplicate (duplicate-id #(proof/prove! other backend))))
            (with-redefs [liveness/obligations (fn [& _]
                                                {(inductive/obligation-id machine :tank/conserved ["init"]) ob})]
              (is (= duplicate (duplicate-id #(domain/compile-domain tank)))))))
        (testing "a genuine proof result filed under another subject is not stamped"
          (let [art (proof/prove! compiled backend)
                wrong (get-in art [:proofs rank])
                rebound (evidence/bundle (assoc-in art [:proofs legacy] wrong) {:module "wrong"})]
            (is (= :unproven (get-in rebound [:laws legacy :status])))
            (is (not (contains? (:certificates rebound) legacy)))))))))

(deftest ^:kernel replay-binds-law-rows-to-their-own-kind-and-certificate
  (with-kernel
    (fn [backend _]
      (let [compiled (domain/compile-domain (-> tank
                                                (assoc-in [:laws law :assert] false)
                                                (assoc-in [:laws :tank/true] (relation true))
                                                (assoc-in [:laws :tank/false] (relation false))))
            b (bundle compiled backend)
            swapped {:status :proven :kind :relation :certificate :tank/true}]
        (is (= :unproven (get-in b (conj entry :status))))
        (is (= :valid (get-in (evidence/verify compiled backend b) [:certificates :tank/true])))
        (doseq [id [law :tank/false]]
          (let [bad (assoc-in b [:laws id] swapped)]
            (is (seq (evidence/audit bad)))
            (is (= :unsupported (:reason (evidence/verify compiled backend bad))))))
        ;; With no spec, the reported kind of a non-proven law is unknowable.
        (let [wrong-kind (assoc-in b [:laws law :kind] :relation)]
          (is (= :unsupported (:reason (evidence/verify compiled backend wrong-kind)))))
        (let [deleted (update b :laws dissoc law)]
          (is (= :unsupported (:reason (evidence/verify compiled backend deleted)))))))))

(deftest ^:kernel law-ranking-needs-every-declaring-machine
  (with-kernel
    (fn [backend _]
      (let [other :tank/other
            compiled (domain/compile-domain
                      (assoc-in tank [:machines other] (get-in tank [:machines machine])))
            b (bundle compiled backend)
            owns-one (get-in b (conj entry :obligations))
            missing-one (-> b (update-in [:ranking law] dissoc other)
                            (assoc-in [:laws law :obligations] owns-one)
                            (update :machines dissoc other))]
        (is (= :proven (get-in b [:laws law :status])))
        (is (:ok? (evidence/verify compiled backend b)))
        (is (= :unsupported (:reason (evidence/verify compiled backend missing-one))))))))

(deftest ^:kernel imported-and-tampered-proofs-require-replay
  (with-kernel
    (fn [backend dir]
      (let [compiled (domain/compile-domain tank)
            b (bundle compiled backend)
            id (first (get-in b (conj entry :obligations)))
            file (evidence/write! (java.io.File. dir "proof.edn") b)
            stored (evidence/read file)
            tampered (assoc-in stored [:certificates id :prop] '(= Int 1 1))]
        (is (= :verified (evidence/run-verdict compiled b)))
        (is (= b stored))
        (is (= :replay-required (evidence/run-verdict compiled stored)))
        (is (= :replay-required (evidence/run-verdict (with-meta stored (meta b)))))
        (is (:ok? (evidence/verify compiled backend stored)))
        (is (empty? (evidence/audit tampered)))
        (is (= :replay-required (evidence/run-verdict tampered)))
        (is (= :unsupported (evidence/run-verdict compiled tampered)))
        (let [{:keys [reason failed]} (evidence/verify compiled backend tampered)]
          (is (= [:unsupported {id :stale}] [reason failed])))
        (let [legacy (-> (edn/read-string (slurp file))
                         (assoc :bundle/version 1)
                         (assoc-in (conj entry :obligations) [:wf1/old]))]
          (spit file (pr-str legacy))
          (is (= :stale (evidence/status (:domain compiled) (evidence/read file))))
          (is (= :stale (:reason (evidence/verify compiled backend (evidence/read file)))))
          (is (= :assurance-stale (evidence/run-verdict (evidence/read file)))))))))

(deftest ^:kernel leaving-p-without-reaching-q-cannot-prove-response
  (with-kernel
    (fn [backend _]
      (let [step (get-in tank move)
            spec (-> tank
                     (update-in [:laws law] assoc :kind :leads-to :when [:and [:= n 0] [:> m 0]]
                                :helpful #{:tank/move})
                     (assoc-in [:machines machine :invariants] [])
                     (assoc-in move (assoc step :fairness :weak :guard [:and [:= n 0] [:> m 0]]
                                           :updates {:n 1 :m [:- m 1]}))
                     (assoc-in [:machines machine :transitions :tank/trap]
                               (assoc step :id :tank/trap :guard [:> n 0] :updates {:n [:- 3 n]})))
            compiled (domain/compile-domain spec)
            art (proof/prove! compiled backend)
            b (evidence/bundle art {:module "escape"})]
        (is (= :unproven (get-in b (conj entry :status))))
        (is (= :unproven (get-in b [:laws law :status])))
        (is (some #(and (= :ranking-progress (:kind %))
                        (some? (:counterexample %)))
                  (vals (:proofs art))))))))
