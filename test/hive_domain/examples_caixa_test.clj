(ns hive-domain.examples-caixa-test
  "The caixa example without the kernel: every obligation lowers, the
   evaluator agrees with the proofs on every reachable state, the double post
   is reachable in the defective machine, and the record `defmachine` emits
   steps exactly like `transition/step`. The kernel verdicts are in
   `examples-caixa-live-test`."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.examples.caixa :as caixa]
            [hive-domain.expr :as expr]
            [hive-domain.lower.ansatz :as lower]
            [hive-domain.machine :as machine]
            [hive-domain.proof :as proof]
            [hive-domain.refused-machine :as refused]
            [hive-domain.transition :as transition]
            [hive-domain.lower.version :as version])
  (:import [java.io StringWriter]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private machine-id :caixa/machine)

(defn- id [label] (keyword "caixa" label))

(defn- initial-of [artifact]
  (get-in artifact [:domain :machines machine-id :initial]))

(defn- reachable
  "Every state reachable from the initial state of `artifact`'s machine,
   stepping with `transition/step`, and the steps taken as
   `[state transition-id input next]`."
  [artifact]
  (let [initial (initial-of artifact)
        {:keys [transitions]} (get-in artifact [:machines machine-id])]
    (loop [seen #{initial} frontier [initial] steps []]
      (if (empty? frontier)
        {:states seen :steps steps}
        (let [moves (for [state frontier
                          [transition-id declaration] transitions
                          input (:input-domain declaration)
                          :let [next-state (transition/step declaration state input)]
                          :when next-state]
                      [state transition-id input next-state])
              fresh (distinct (remove seen (map peek moves)))]
          (recur (into seen fresh) (vec fresh) (into steps moves)))))))

(defn- holds? [spec law state]
  (boolean (expr/evaluate (get-in spec [:laws law :assert]) {:state state})))

(defn- applied-is-final? [[state _ _ next-state]]
  (every? (fn [r]
            (let [a (keyword (str "applied-" r))
                  t (keyword (str "total-" r))]
              (or (zero? (get state a))
                  (and (= (get state a) (get next-state a))
                       (= (get state t) (get next-state t))))))
          caixa/request-ids))

(deftest every-obligation-of-the-example-lowers-to-the-kernel-fragment
  (doseq [[spec compile] [[(caixa/spec) domain/compile-domain]
                          [(caixa/defective-spec) refused/exits-only]]
          :let [artifact (compile spec)]]
    (testing "the inductive obligations: 11 invariants x (init + 13 steps)"
      (let [declared (proof/machine-obligations artifact)]
        (is (= 154 (count declared)))
        (is (every? #{:lowered} (map (comp :status lower/lower) (vals declared))))))
    (testing "the plain laws: 11 invariants and 47 step laws; liveness is not one"
      (let [declared (proof/obligations artifact)]
        (is (= 58 (count declared)))
        (is (= 47 (count (caixa/step-laws spec machine-id))))
        (is (not (contains? declared (id "eventually-closed"))))
        (is (every? #{:lowered} (map (comp :status lower/lower) (vals declared))))))))

(deftest the-declared-state-domain-is-the-set-the-invariants-allow
  (let [spec (caixa/spec)
        domain (get-in spec [:machines machine-id :state-domain])]
    (is (= 18 (count domain)))
    (is (= (set domain)
           (set (caixa/invariant-states (domain/normalize spec) machine-id))))))

(deftest the-correct-machine-keeps-every-law-on-every-reachable-state
  (let [spec (caixa/spec)
        {:keys [states steps]} (reachable (domain/compile-domain spec))]
    (is (= 18 (count states)) "every state the invariants allow is reachable")
    (doseq [law (map id caixa/invariant-labels)
            state states]
      (is (holds? spec law state) (pr-str [law state])))
    (testing "an applied request id is never posted again"
      (is (every? applied-is-final? steps)))
    (testing "the balance never decreases"
      (is (every? (fn [[state _ _ next-state]] (>= (:balance next-state) (:balance state)))
                  steps)))
    (testing "a replay and a rejected request change nothing"
      (is (every? (fn [[state transition-id _ next-state]]
                    (or (not (#{(id "replay-r1") (id "replay-r2") (id "reject-closed")}
                              transition-id))
                        (= state next-state)))
                  steps)))
    (testing "a closed register takes no movement"
      (is (every? (fn [[state transition-id _ _]]
                    (or (= :open (:status state))
                        (not (#{(id "apply-r1") (id "apply-r2")} transition-id))))
                  steps)))))

(deftest the-defective-apply-posts-a-request-twice
  (let [spec (caixa/defective-spec)
        artifact (refused/exits-only spec)
        transitions (get-in artifact [:machines machine-id :transitions])
        step (fn [state label input]
               (transition/step (get transitions (id label)) state input))
        once (step (initial-of artifact) "apply-r1" {:amount 1})
        twice (step once "apply-r1" {:amount 1})]
    (testing "the reachable counterexample: apply-r1, then apply-r1 again"
      (is (= {:status :open :applied-1 2 :total-1 2 :applied-2 0 :total-2 0
              :balance 2 :balance-at-close 0}
             twice))
      (is (not (holds? spec (id "applied-once-1") twice)))
      (is (holds? spec (id "balance-is-applied-total") twice)
          "the books still add up: a balance check alone does not find it"))
    (testing "the evaluator finds the broken step only at apply"
      (is (= #{(id "apply-r1") (id "apply-r2")}
             (set (map second (remove applied-is-final?
                                      (:steps (reachable artifact))))))))))

(def ^:private admit-every-theorem
  ;; A backend held to the `proof/attempt` contract: the certificate names the
  ;; lowered theorem and proposition, and the verifier answers exactly true.
  {:prove (fn [lowered] (assoc (select-keys lowered [:theorem :params :prop]) :status :proven))
   :verify (constantly true)})

(def ^:private pinned-stamps
  "Canonical SHA-256 of the caixa stamps `machine/proof-stamp` answers, without
   their `:lowering/version`: with a bundle that admits every obligation, and
   with no bundle. Both cover the declaration, `:terminal` and the step laws
   `:checked-on` their transition included. The first also covers the
   obligation ids: it was 442018a4... until lowering version 2 made them
   injective, and nothing else in the stamp changed."
  {:current "sha256:cf9e48df8b16e8d57f79ada13820519b476c6eede573c1fcdc3edfa4267b8265"
   :missing "sha256:77bbc36543e8fbe9a55b6a001ff919638c123a794f36bca0ce7b0ff40da4ee7c"})

(defn- stamp-digest [stamp]
  (evidence/sha256 (evidence/canonical-form stamp)))

(deftest the-caixa-stamp-value-is-pinned
  (let [declaration {:domain (caixa/spec) :machine machine-id}
        artifact (domain/compile-domain (machine/declaration-spec declaration))
        bundle (evidence/bundle (proof/prove! artifact admit-every-theorem) {:module "caixa"})
        current (machine/proof-stamp declaration bundle)
        missing (machine/proof-stamp declaration nil)
        digest #(stamp-digest (dissoc % :lowering/version))]
    (is (= :current (:hive.proof/currency current)))
    (is (= [version/lowering version/lowering] (map :lowering/version [current missing]))
        "the version is held beside the pin, so raising it leaves the digests alone")
    (is (= (:current pinned-stamps) (digest current)))
    (is (= (:missing pinned-stamps) (digest missing)))
    (is (= current (:stamp (machine/expansion 'CaixaPinned declaration bundle))))))

(deftest the-emitted-record-steps-like-the-model
  (let [declaration {:domain (caixa/spec) :machine machine-id}
        stderr (StringWriter.)]
    (binding [*ns* (the-ns 'hive-domain.examples-caixa-test)
              *err* stderr]
      (eval (list 'hive-domain.machine/defmachine 'CaixaUnit declaration)))
    (is (re-find #"WARNING:.*missing.*CaixaUnit" (str stderr)))
    (let [resolve* #(ns-resolve 'hive-domain.examples-caixa-test %)
          construct (resolve* '->CaixaUnit)
          artifact (domain/compile-domain (machine/declaration-spec declaration))
          initial (initial-of artifact)
          {:keys [transitions state-domain]} (get-in artifact [:machines machine-id])
          stamp (machine/layer-stamp construct)]
      (is (= initial (:state ((resolve* 'initial-CaixaUnit)))))
      (testing "without evidence nothing is claimed"
        (is (= :missing (:hive.proof/currency stamp)))
        (is (every? #{:unproven} (map :status (vals (:invariants stamp)))))
        (is (= :unproven (get-in stamp [:liveness (id "eventually-closed") :status]))))
      (doseq [[transition-id declaration] transitions
              state (conj state-domain
                          (assoc initial :applied-1 2 :total-1 2 :balance 2))
              input (conj (:input-domain declaration) {:amount 9})
              :let [method (resolve* (symbol (name transition-id)))]]
        (is (= (transition/step declaration state input)
               (method (construct state) input))
            (pr-str [transition-id state input]))))))
