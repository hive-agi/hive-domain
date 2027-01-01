(ns hive-domain.lowering-version-test
  "Evidence made under another reading of the laws is stale, whatever it says.
   The old bundle here is what the lowering before version 2 wrote for a law
   that is false at 0.5: a :proven stamp, a certificate, no version."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.evidence.monotone :as monotone]
            [hive-domain.lower.version :as version]
            [hive-domain.machine :as machine]
            [hive-domain.proof :as proof]
            [hive-domain.evidence-test :as tank]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- declaration
  "The identity function on `schema`, whose law is false between 0 and 1."
  [schema]
  {:operation :old/op
   :expr [:var :input]
   :domain {:domain/id :old/v1 :domain/version "1.0.0"
            :types {:old/num schema}
            :operations {:old/op {:input :old/num :output :old/num :law :old/law}}
            :laws {:old/law {:kind :relation :targets #{:ansatz}
                             :assert [:or [:<= [:var :output] 0] [:>= [:var :output] 1]]}}
            :machines {}}})

(def ^:private believing
  {:prove (fn [lowered] (assoc (select-keys lowered [:theorem :params :prop :tactics])
                               :status :proven))
   :verify (constantly true)})

(defn- proved
  [schema]
  (let [spec (machine/declaration-spec (declaration schema))
        artifact (domain/compile-domain spec)]
    {:spec spec
     :artifact artifact
     :bundle (evidence/bundle (proof/prove! artifact believing) {:module "old"})}))

(def ^:private double-schema [:or :int :double])

(defn- old-bundle
  "The bundle of the double law as the old lowering wrote it."
  []
  (let [{:keys [spec artifact]} (proved double-schema)
        certificates (:certificates (:bundle (proved :int)))
        fresh (evidence/bundle artifact {:module "old"})]
    {:spec spec
     :artifact artifact
     :bundle (-> fresh
                 (dissoc :lowering/version)
                 (assoc :certificates certificates)
                 (update-in [:laws :old/law] assoc :status :proven :certificate :old/law))}))

(deftest a-false-law-of-an-old-bundle-is-never-current
  (let [{:keys [spec artifact bundle]} (old-bundle)]
    (is (evidence/valid? bundle) "it can still be read")
    (is (= [] (evidence/audit bundle)) "and is consistent in itself")
    (doseq [[label b] {"no version" bundle
                       "an older version" (assoc bundle :lowering/version (dec version/lowering))
                       "a newer version" (assoc bundle :lowering/version (inc version/lowering))}]
      (testing label
        (is (= :stale (evidence/status spec b)))
        (is (= :assurance-stale (evidence/run-verdict b)))
        (is (= :assurance-stale (evidence/run-verdict spec b)))
        (is (= [false :stale] ((juxt :ok? :reason) (evidence/verify artifact believing b))))
        (let [stamp (machine/proof-stamp (declaration double-schema) b)]
          (is (= :stale (:hive.proof/currency stamp)))
          (is (= :unproven (get-in stamp [:laws :old/law :status]))))))))

(deftest evidence-of-lowering-version-two-is-stale
  ;; Version 2 stamped laws under the wrong binding or type of a parameter.
  (let [{:keys [spec artifact bundle]} (proved :int)]
    (is (= 4 version/lowering))
    (is (= :current (evidence/status spec bundle)))
    (doseq [old [(dissoc bundle :lowering/version) (assoc bundle :lowering/version 2)]]
      (is (= :stale (evidence/status spec old)))
      (is (= [false :stale] ((juxt :ok? :reason) (evidence/verify artifact believing old))))
      (is (= :assurance-stale (evidence/run-verdict old))))))

(deftest a-bundle-that-differs-only-in-lowering-version-three-is-stale
  ;; Version 3 proved a step law over a narrower type than the machine's.
  (let [{:keys [spec bundle]} (proved :int)
        old (assoc bundle :lowering/version 3)]
    (is (= :verified (evidence/run-verdict bundle) (evidence/run-verdict spec bundle)))
    (is (= (dissoc bundle :lowering/version) (dissoc old :lowering/version)))
    (is (= :stale (evidence/status spec old)))
    (is (= :assurance-stale (evidence/run-verdict old) (evidence/run-verdict spec old)))))

(deftest a-model-checked-temporal-law-of-a-version-one-bundle-is-stale
  ;; 0.5.3 and older wrote bundle version 1, and their model check could pass a
  ;; false temporal law of a machine with fair moves.
  (let [spec (domain/normalize tank/spec)
        artifact (domain/compile-domain spec)
        machine (key (first (:machines artifact)))
        checked {:verdict :ok :distinct-states 4
                 :laws (get-in spec [:machines machine :liveness])}
        bundle (evidence/bundle artifact {:module "tank" :model-checks {machine checked}})
        old (assoc bundle :bundle/version 1)]
    (is (= [:model-checked] (map :status (vals (get-in old [:machines machine :liveness])))))
    (is (= [:current :stale] (map #(evidence/status spec %) [bundle old])))
    (is (= :assurance-stale (evidence/run-verdict old) (evidence/run-verdict spec old)))))

(deftest a-fresh-bundle-and-its-stamp-carry-the-version
  (let [{:keys [spec bundle]} (proved :int)
        stamp (machine/proof-stamp (declaration :int) bundle)]
    (is (= version/lowering (:lowering/version bundle)))
    (is (= :current (evidence/status spec bundle)))
    (is (= :verified (evidence/run-verdict spec bundle)))
    (is (= [:current version/lowering :proven]
           [(:hive.proof/currency stamp) (:lowering/version stamp)
            (get-in stamp [:laws :old/law :status])]))))

(def ^:private probe nil)

(deftest a-compiled-stamp-of-another-version-reads-missing
  (let [{:keys [bundle]} (proved :int)
        stamp (machine/proof-stamp (declaration :int) bundle)
        read-as (fn [stamp]
                  (alter-meta! #'probe assoc :hive/proof stamp)
                  (try (machine/layer-stamp #'probe)
                       (finally (alter-meta! #'probe dissoc :hive/proof))))]
    (is (= stamp (read-as stamp)))
    (is (= {:hive.proof/currency :missing :declaration-hash (:declaration-hash stamp)}
           (read-as (dissoc stamp :lowering/version))))))

(deftest a-corrected-stamp-is-not-a-loss
  (let [{old :bundle} (old-bundle)
        now (:bundle (proved double-schema))]
    (is (= :unproven (get-in now [:laws :old/law :status])))
    (testing "the old proof is set aside by name, and nobody needs a waiver"
      (let [{:keys [ok? lost justified]} (monotone/compare-bundles old now [])]
        (is (true? ok?))
        (is (= [] lost))
        (is (= [[:old/law :proven :unproven monotone/older-lowering]]
               (map (juxt :law :was :now :reason) justified)))))
    (testing "under one version it is a loss"
      (is (= [:old/law]
             (map :law (monotone/regressions (assoc old :lowering/version version/lowering)
                                             now [])))))
    (testing "what was tested as well must still be"
      (let [tested (assoc-in old [:laws :old/law :tested] {:seeds [1] :trials 5})]
        (is (= [[:old/law :tested :unproven]]
               (map (juxt :law :was :now) (monotone/regressions tested now []))))))
    (testing "and a subject that is gone is a loss"
      (is (= [[:old/law :absent]]
             (map (juxt :law :now)
                  (monotone/regressions old (update now :laws dissoc :old/law) [])))))))
