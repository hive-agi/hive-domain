(ns hive-domain.liveness-refusal-test
  "What may not make a temporal law `:proven`: a variant that does not fall or
   falls below its bound, a premise that never holds, a fairness nobody named,
   and the certificates of another law, machine or spec."
  (:require [clojure.edn :as edn]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.evidence-test :as fixture]
            [hive-domain.liveness-ownership-test :refer [with-kernel]]
            [hive-domain.liveness-test :as ranking :refer [tank machine law move entry m]]
            [hive-domain.lower.liveness :as liveness]
            [hive-domain.machine :as machine]
            [hive-domain.premise :as premise]
            [hive-domain.proof :as proof]
            [hive-domain.examples.evidence :as example]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- believer
  "A backend that proves every theorem but those whose name is in `refused`."
  ([] (believer #{}))
  ([refused]
   {:prove (fn [{:keys [theorem] :as lowered}]
             (if (refused theorem)
               {:status :refused :reason :kernel-refused :error "no"}
               (assoc (select-keys lowered [:theorem :params :prop :tactics])
                      :status :proven :artifact "believed")))
    :verify (constantly true)}))

(defn- proven-bundle
  [compiled backend]
  (evidence/bundle (proof/prove! compiled backend) {:module "refusal"}))

(defn- statuses [bundle]
  [(get-in bundle [:laws law :status]) (get-in bundle (conj entry :status))])

(defn- witnessed [strength]
  (assoc-in (#'ranking/countdown 1 :leads-to) (conj move :fairness) strength))

;; --- the variant ------------------------------------------------------------------

(def ^:private obligations-path [:machines machine :ansatz :obligations])

(defn- without-enumeration
  "`compiled` as if no state had refuted a ranking obligation, so that the
   prover alone judges it."
  [compiled]
  (update-in compiled obligations-path update-vals
             #(cond-> % (:counterexample %)
                      (-> (dissoc :counterexample) (assoc :status :ready-to-lower)))))

(deftest ^:kernel the-kernel-refuses-a-wrong-ranking-variant
  (with-kernel
    (fn [backend _]
      (doseq [[why variant kind] [["it never changes" 2 :ranking-progress]
                                  ["it rises" [:- 3 m] :ranking-progress]
                                  ["it falls below its bound" [:- m 2] :ranking-bounded]]]
        (testing why
          (let [compiled (domain/compile-domain (assoc-in tank [:laws law :variant] variant))
                ranks (filter (comp :liveness val) (get-in compiled obligations-path))
                wrong (set (keep (fn [[id ob]] (when (:counterexample ob) id)) ranks))
                proofs (:proofs (proof/prove! (without-enumeration compiled) backend))
                bundle (proven-bundle (without-enumeration compiled) backend)
                claimed (-> bundle
                            (assoc-in [:laws law :status] :proven)
                            (assoc-in (conj entry :status) :proven))]
            (is (= #{kind} (set (map (comp :kind (into {} ranks)) wrong))))
            (is (= #{[:rejected :kernel-refused]}
                   (set (map (comp (juxt :status :reason) proofs) wrong))))
            (is (= #{:proven} (set (map (comp :status proofs) (remove wrong (map key ranks))))))
            (is (= [:unproven :unproven] (statuses bundle)
                   (statuses (proven-bundle compiled backend))))
            (is (= 2 (count (evidence/audit claimed))))
            (is (= :unsupported (:reason (evidence/verify compiled backend claimed)))))))
      (testing "at its bound it is accepted"
        (let [compiled (domain/compile-domain (assoc-in tank [:laws law :variant] [:- m 1]))
              bundle (proven-bundle compiled backend)]
          (is (= [:proven :proven] (statuses bundle)))
          (is (= {machine {:strength :weak :of :next}}
                 (get-in bundle (conj entry :assumes-fairness))))
          (is (:ok? (evidence/verify compiled backend bundle))))))))

(deftest a-state-that-is-not-all-integers-is-refused
  (let [spec (-> tank
                 (update-in [:types :tank/state] conj [:on :boolean])
                 (assoc-in [:machines machine :initial :on] false))
        reasons (->> (domain/compile-domain spec) proof/machine-obligations vals
                     (filter :liveness) (map (juxt :status :reason)))]
    (is (= [[:unsupported :not-an-integer-box]] reasons))))

(deftest a-transition-without-a-guard-is-never-a-witness
  (let [{:keys [domain laws] :as compiled} (domain/compile-domain tank)
        guardless (-> (get-in domain [:machines machine])
                      (assoc :transitions (get-in compiled [:machines machine :transitions]))
                      (update-in [:transitions :tank/move] dissoc :guard))
        enabled (->> (liveness/obligations domain machine guardless laws) vals
                     (filter #(= :ranking-enabled (:kind %))) first)]
    (is (some? enabled))
    (is (not= :ready-to-lower (:status enabled)))))

;; --- the premise ------------------------------------------------------------------

(def ^:private empty-premise
  (update-in tank [:laws law] assoc :kind :leads-to :when [:and [:<= m 1] [:> m 1]]))

(deftest a-response-to-what-never-happens-is-not-proven
  (let [compiled (domain/compile-domain empty-premise)
        bundle (proven-bundle compiled (believer))]
    (is (contains? (:vacuous-premises bundle) law))
    (is (= [:unproven :unproven] (statuses bundle)))
    (is (= [] (evidence/audit bundle)))
    (testing "nor by a bundle whose maker did not look at the premise"
      (let [careless (with-redefs [premise/withhold-inductive (fn [_ _ projection] projection)]
                       (domain/compile-domain empty-premise))
            claimed (proven-bundle careless (believer))]
        (is (= [:proven :proven] (statuses claimed)))
        (is (= #{[:laws law] entry}
               (set (map :path (evidence/declaration-mismatches empty-premise claimed)))))
        (is (false? (:ok? (evidence/verify compiled (believer) claimed))))))))

;; --- the retry --------------------------------------------------------------------

(deftest the-retry-says-nothing-of-a-ranking-obligation
  (let [proved (proof/prove! (domain/compile-domain tank) (believer fixture/low-theorems)
                             {:retry-limit 0})
        stopped (filter :retry-stopped (vals (:proofs proved)))]
    (is (= #{:tank/conserved} (set (map :invariant stopped))))))

;; --- the fairness -----------------------------------------------------------------

(deftest a-proven-temporal-law-names-the-fairness-it-assumes
  (doseq [[spec fairness] [[tank {:strength :weak :of :next}]
                           [(witnessed :weak) {:strength :weak :of :tank/move}]
                           [(witnessed :strong) {:strength :strong :of :tank/move}]]
          :let [compiled (domain/compile-domain spec)
                bundle (proven-bundle compiled (believer))
                rows [[:laws law] entry]
                refused (fn [edited] (:reason (evidence/verify compiled (believer) edited)))]]
    (testing (pr-str fairness)
      (is (= [:proven :proven] (statuses bundle)))
      (is (= :verified (evidence/run-verdict spec bundle)))
      (is (= {machine fairness}
             (get-in (machine/proof-stamp {:domain spec :machine machine} bundle)
                     [:liveness law :assumes-fairness])))
      (doseq [row rows
              :let [path (conj row :assumes-fairness)]]
        (is (= {machine fairness} (get-in bundle path)))
        (testing "a row that does not name it is not proven, with a spec or without"
          (doseq [edited [(update-in bundle row dissoc :assumes-fairness)
                          (assoc-in bundle path {:tank/other fairness})]]
            (is (= [row] (map :path (evidence/audit edited))))
            (is (= :unsupported (refused edited)))))
        (testing "one that names another is refused against the spec"
          (let [edited (assoc-in bundle path {machine {:strength :strong :of :tank/other}})]
            (is (= [row] (map :path (evidence/declaration-mismatches spec edited))))
            (is (= :unsupported (refused edited)))))))))

(deftest an-unproven-temporal-law-claims-no-fairness
  (let [bundle (proven-bundle (domain/compile-domain fixture/spec) (believer))]
    (is (= [:unproven :unproven] (statuses bundle)))
    (is (not (contains? (get-in bundle entry) :assumes-fairness)))))

(deftest the-example-that-reads-a-bundle-names-the-fairness
  (let [bundle (proven-bundle (domain/compile-domain (witnessed :strong)) (believer))]
    (is (some #{(str "eventually-drained: proven, 7 proofs checked by the kernel, "
                     "assuming strong fairness of :tank/move on :tank/machine")}
              (example/summary bundle)))))

;; --- the certificates -------------------------------------------------------------

(def ^:private again :tank/drained-again)
(def ^:private twin :tank/twin)

(def ^:private two-of-each
  "Two laws that say the same, on two machines that are the same."
  (let [spec (-> tank
                 (assoc-in [:laws again] (get-in tank [:laws law]))
                 (assoc-in [:machines machine :liveness] [law again]))]
    (assoc-in spec [:machines twin] (get-in spec [:machines machine]))))

(deftest a-ranking-certificate-counts-for-its-own-row-alone
  (let [compiled (domain/compile-domain two-of-each)
        bundle (proven-bundle compiled (believer))
        id (fn [machine-id law-id] (liveness/obligation-id machine-id law-id 1))
        own (id machine law)
        refused? (fn [edited]
                   (and (= :unsupported (evidence/run-verdict two-of-each edited))
                        (false? (:ok? (evidence/verify compiled (believer) edited)))))]
    (is (= :verified (evidence/run-verdict two-of-each bundle)))
    (doseq [[label other] {"another law" (id machine again) "another machine" (id twin law)}
            relabelled? [false true]
            :let [taken (cond-> (get-in bundle [:certificates other])
                          relabelled? (assoc :law-id own))]]
      (testing [label relabelled?]
        (is (refused? (assoc-in bundle [:certificates own] taken)))))
    (doseq [[label edit] {"reordered" (comp vec reverse) "repeated" #(conj % (first %))
                          "cut short" pop}]
      (testing label
        (is (refused? (update-in bundle (conj entry :obligations) edit)))))
    (testing "an equal copy was not made here"
      (is (= :replay-required
             (evidence/run-verdict two-of-each (edn/read-string (pr-str bundle))))))
    (testing "a bundle of another version of the spec"
      (let [next-spec (assoc two-of-each :domain/version "0.2.0")]
        (is (= :assurance-stale (evidence/run-verdict next-spec bundle)))
        (is (= :stale (:reason (evidence/verify (domain/compile-domain next-spec)
                                                (believer) bundle))))))))
