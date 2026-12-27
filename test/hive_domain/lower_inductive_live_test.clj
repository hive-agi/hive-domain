(ns hive-domain.lower-inductive-live-test
  "Machine invariants that use the widened operators (`:if`, `:min`, `:max`,
   chained comparisons) against the REAL Ansatz kernel: per operator, one
   inductive invariant is proven, and one that is not inductive is refused
   with the transition and input that break it.

   Each invariant is the only invariant of its machine, so no other
   invariant is a hypothesis of its steps. The backend's `:verify` re-proves
   the certified statement under a fresh name, so a certificate counts only
   after a second kernel check. Without hive-ansatz and the kernel on the
   classpath the tests print SKIP."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.lowering-agreement.tools :as tools]
            [hive-domain.proof :as proof]
            [hive-domain.kernel-skip :as kernel]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private n [:get [:var :state] :n])
(def ^:private m [:get [:var :state] :m])
(def ^:private by [:get [:var :input] :by])

(def transitions
  "`wrap` adds the input to `n` and wraps to 0 at 4 (`:if`); `cap` adds 2 to
   `m`, capped at 4 (`:min`); `floor` takes 1 from `m`, floored at 1
   (`:max`)."
  {:w/wrap {:id :w/wrap :state :w/state :input :w/input
            :input-domain [{:by 1} {:by 2}]
            :guard true
            :updates {:n [:if [:< [:+ n by] 4] [:+ n by] 0]}}
   :w/cap {:id :w/cap :state :w/state :input :w/input
           :input-domain [{:by 1}]
           :guard true
           :updates {:m [:min [:+ m 2] 4]}}
   :w/floor {:id :w/floor :state :w/state :input :w/input
             :input-domain [{:by 1}]
             :guard [:> m 0]
             :updates {:m [:max [:- m 1] 1]}}})

(defn- spec
  "A domain whose one machine holds the one invariant `assert`, under ids
   unique to `run`."
  [run assert]
  (let [id (fn [label] (keyword (str "widen" run) label))]
    {:domain/id (id "v1")
     :domain/version "1.0.0"
     :types {:w/state {:schema [:map {:closed true}
                                [:n [:int {:min 0 :max 5}]]
                                [:m [:int {:min 0 :max 5}]]]}
             :w/input {:schema [:map {:closed true} [:by [:int {:min 1 :max 2}]]]}}
     :operations {}
     :laws {(id "inv") {:kind :invariant :params {:state :w/state}
                        :assert assert :targets #{:ansatz}}}
     :machines {(id "machine") {:state :w/state
                                :initial {:n 0 :m 0}
                                :commands {}
                                :invariants [(id "inv")]
                                :liveness []
                                :transitions transitions}}}))

(defn- backend
  "`{:prove :verify}` over the live kernel; `:verify` re-proves the
   certified statement under a fresh theorem name."
  [kernel]
  (let [prove (:prove kernel)
        fresh (atom 0)]
    {:prove (fn [{:keys [theorem params prop tactics] :as lowered}]
              (if-let [message (prove theorem params prop tactics)]
                {:status :error :error (str message)}
                (assoc (select-keys lowered [:theorem :params :prop :tactics])
                       :status :proven)))
     :verify (fn [{:keys [theorem params prop tactics]}]
               (nil? (prove (symbol (str theorem "_v" (swap! fresh inc)))
                            params prop tactics)))}))

(defonce ^:private run (System/nanoTime))

(defn- verdict
  "The inductive report of the one invariant of `assert`, proven by the
   live kernel."
  [kernel label assert]
  (let [compiled (domain/compile-domain (spec (str run label) assert))
        report (get-in (proof/prove! compiled (backend kernel))
                       [:report :assurance :inductive])]
    (-> report vals first vals first)))

(defn- failing
  "`[transition input]` of each failing obligation of `verdict`."
  [verdict]
  (set (map (juxt :transition :input) (:failing verdict))))

(defmacro ^:private with-kernel [[kernel] & body]
  `(if-let [~kernel (tools/kernel)]
     (do ~@body)
     (kernel/skip! "the inductive kernel test was not measured")))

(deftest ^:kernel an-if-invariant-is-proven-and-a-broken-one-names-its-step
  (with-kernel [kernel]
    (testing "n stays below 4: wrap returns to 0 instead of reaching 4"
      (is (= {:status :proven :obligations 5}
             (verdict kernel "if-ok" [:= [:if [:< n 4] 1 0] 1]))))
    (testing "n at most 2 is broken by wrap with either input"
      (let [found (verdict kernel "if-bad" [:= [:if [:<= n 2] 1 0] 1])]
        (is (= :open (:status found)))
        (is (= #{[:w/wrap {:by 1}] [:w/wrap {:by 2}]} (failing found)))))))

(deftest ^:kernel a-min-invariant-is-proven-and-a-broken-one-names-its-step
  (with-kernel [kernel]
    (testing "m stays at most 4: cap is capped at 4, floor only lowers it"
      (is (= {:status :proven :obligations 5}
             (verdict kernel "min-ok" [:= [:min m 4] m]))))
    (testing "m at most 2 is broken by cap"
      (let [found (verdict kernel "min-bad" [:= [:min m 2] m])]
        (is (= :open (:status found)))
        (is (= #{[:w/cap {:by 1}]} (failing found)))))))

(deftest ^:kernel a-max-invariant-is-proven-and-a-broken-one-names-its-step
  (with-kernel [kernel]
    (testing "the larger of n and m stays at most 4"
      (is (= {:status :proven :obligations 5}
             (verdict kernel "max-ok" [:<= [:max n m 0] 4]))))
    (testing "the larger of n and m at most 2 is broken by wrap and by cap"
      (let [found (verdict kernel "max-bad" [:<= [:max n m] 2])]
        (is (= :open (:status found)))
        (is (= #{[:w/wrap {:by 1}] [:w/wrap {:by 2}] [:w/cap {:by 1}]}
               (failing found)))))))

(deftest ^:kernel a-chained-invariant-is-proven-and-a-broken-one-names-its-step
  (with-kernel [kernel]
    (testing "0 <= n <= 3 and 0 <= m <= 4, as chains"
      (is (= {:status :proven :obligations 5}
             (verdict kernel "chain-ok" [:and [:<= 0 n 3] [:<= 0 m 4]]))))
    (testing "0 <= m <= 3 is broken by cap"
      (let [found (verdict kernel "chain-bad" [:<= 0 m 3])]
        (is (= :open (:status found)))
        (is (= #{[:w/cap {:by 1}]} (failing found)))))))
