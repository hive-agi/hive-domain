(ns hive-domain.bootstrap-test
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.bootstrap :as boot]
            [hive-domain.bootstrap.decisions :as decisions]
            [hive-domain.evidence :as evidence]
            [hive-domain.proof :as proof]
            [hive-domain.refine.lower :as lower]
            [hive-domain.tools :as tools]
            [hive-domain.kernel-skip :as kernel]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- old-currency [present? schema-valid? hash-matches?]
  (cond (not present?) :missing
        (not schema-valid?) :stale
        (not hash-matches?) :stale
        :else :current))

(defn- old-status [spec bundle]
  (cond (nil? bundle) :missing
        (not (evidence/valid? bundle)) :stale
        (not= (evidence/spec-hash spec) (:spec-hash bundle)) :stale
        :else :current))

(defn- compile-decision
  [sym d opts]
  (try
    (binding [*ns* (the-ns 'hive-domain.bootstrap-test)]
      (eval (list 'hive-domain.refine.lower/defrefined sym (:triple d) opts)))
    {:function (ns-resolve 'hive-domain.bootstrap-test sym)}
    (catch clojure.lang.Compiler$CompilerException e
      (merge {:message (ex-message (.getCause e))} (ex-data (.getCause e))))
    (catch clojure.lang.ExceptionInfo e (ex-data e))))

(deftest all-finite-inputs-equal-the-old-decisions
  (testing "all 25 rank pairs, including the unknown rank -1"
    (let [values (:values (boot/decision :stamp-below?))]
      (is (= 25 (* (count (:reached values)) (count (:required values)))))
      (doseq [reached (:reached values) required (:required values)]
        (is (= (< reached required) (decisions/stamp-below? reached required))
            (pr-str [reached required])))))
  (testing "all 8 presence/schema/hash truth triples, including unreachable ones"
    (let [values (:values (boot/decision :bundle-currency))]
      (is (= 8 (* (count (:present? values)) (count (:schema-valid? values))
                  (count (:hash-matches? values)))))
      (doseq [present? (:present? values) valid? (:schema-valid? values)
              equal? (:hash-matches? values)]
        (is (= (old-currency present? valid? equal?)
               (decisions/bundle-currency equal? present? valid?))
            (pr-str [present? valid? equal?]))))))

(deftest currency-adapter-preserves-old-status-and-short-circuiting
  (let [id :bundle-currency
        spec (:domain (boot/decision id))
        bundle (boot/read-bundle id)
        bundles [nil bundle {} (assoc bundle :bundle/version 99)
                 (dissoc bundle :spec-hash)
                 (assoc bundle :spec-hash (evidence/sha256 "different spec"))]
        specs [spec (assoc spec :domain/version "changed")]]
    (doseq [s specs b bundles]
      (is (= (old-status s b) (evidence/status s b))))
    (testing "a bad spec is not inspected when the bundle is missing or invalid"
      (doseq [b [nil {} (assoc bundle :bundle/version 99)]]
        (is (= (old-status nil b) (evidence/status nil b)))))))

(deftest stamp-adapters-keep-every-status-class
  (let [levels (conj lower/stamp-levels :unknown)]
    (doseq [reached levels required levels]
      (is (= (< (get lower/rank reached -1) (get lower/rank required -1))
             (decisions/stamp-below? (get lower/rank reached -1)
                                     (get lower/rank required -1))))))
  (testing "assurance uses zero for failed/unproven/unknown, not the refinement default -1"
    (let [statuses [:failed :unproven :tested :model-checked :proven :unknown]
          ranks {:failed 0 :unproven 0 :tested 1 :model-checked 2 :proven 3}]
      (doseq [reached statuses required [nil :tested :model-checked :proven]]
        (is (= (if (and required (< (get ranks reached 0) (get ranks required 0)))
                 :fail :pass)
               (:verdict (#'evidence/row :current :law {:law :test/law} required reached)))))
      (is (= :stale (:verdict (#'evidence/row :stale :law {:law :test/law} :tested :proven)))))))

(deftest bundles-bind-every-condition-to-the-current-tree
  (doseq [id (keys (boot/trees))]
    (let [d (boot/decision id)
          bundle (boot/read-bundle id)
          ids (set (keys (boot/obligations d)))]
      (is (seq ids))
      (is (evidence/valid? bundle))
      (is (= :current (evidence/status (:domain d) bundle)))
      (is (empty? (evidence/audit bundle)))
      (is (= ids (set (keys (:certificates bundle))) (set (keys (:laws bundle)))))
      (is (every? #(= :proven (:status %)) (vals (:laws bundle))))))
  (is (= 8 (reduce + (map #(count (:certificates (boot/read-bundle %))) (keys (boot/trees)))))))

(deftest defective-twins-are-refused-at-compile
  (doseq [[id replacement] [[:stamp-below? {:below? false}]
                            [:bundle-currency {:currency :current}]]]
    (let [d (boot/decision id)
          mutant (assoc-in d [:triple :stmt 1 1 1] replacement)
          result (compile-decision (gensym "defective") mutant (boot/options d))]
      (is (= :refine-lower/refuted (:reason result)) (pr-str result))
      (is (= :refine/s.1.assign (:obligation result)))
      (is (map? (:counterexample result)))
      (is (nil? (:function result))))))

(deftest absent-stale-and-insufficient-bundles-refuse
  (doseq [id (keys (boot/trees))]
    (let [d (boot/decision id)
          opts (boot/options d)
          attempts [[d (assoc opts :bundle nil) :refine-lower/obligation-below-stamp]
                    [d (assoc-in opts [:domain :domain/version] "changed-tree") :refine-lower/stamps-stale]
                    [d (update opts :bundle dissoc :certificates) :refine-lower/stamps-stale]]]
      (doseq [[tree options reason] attempts]
        (is (= reason (:reason (compile-decision (gensym "refused") tree options))))))))

(deftest ^:kernel generated-source-is-exactly-todays-defrefined-output
  (if (lower/rules-artifact-present?)
    (do
      (is (= (slurp boot/generated-file) (boot/generated-source)))
      (doseq [id (keys (boot/trees))]
        (let [d (boot/decision id)
              sym (gensym "compiled")
              {:keys [function] :as result} (compile-decision sym d (boot/options d))]
          (is (some? function) (pr-str result))
          (is (every? #(and (= :proven (:status %)) (= :proof (:rules %)))
                      (vals (lower/stamps function))))
          (when function
            (if (= :stamp-below? id)
              (doseq [a (range -1 4) b (range -1 4)]
                (is (= (< a b) (function a b))))
              (doseq [p [false true] v [false true] h [false true]]
                (is (= (old-currency p v h) (function h p v)))))))))
    (kernel/skip! "the bootstrap generated source was not compiled")))

(deftest ^:kernel every-stored-certificate-is-rechecked-against-todays-statement
  (if-let [ports (tools/ansatz-ports boot/certificate-dir)]
    (let [backend (proof/ansatz-backend ports)
          certificates (mapcat #(vals (:certificates (boot/read-bundle %))) (keys (boot/trees)))]
      (is (= 8 (count certificates) (count (set (map :artifact certificates)))
             (count (set (map :theorem certificates)))))
      (doseq [id (keys (boot/trees))]
        (let [checked (boot/check-certificates backend id)]
          (is (= (set (keys (boot/obligations (boot/decision id)))) (set (keys checked))))
          (is (every? #{:valid} (vals checked)) (pr-str checked)))))
    (kernel/skip! "the bootstrap kernel certificates were not rechecked")))
