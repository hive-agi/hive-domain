(ns hive-domain.obligation-id-test
  "No obligation may be lost under a derived id. The counterexample has two
   transitions, `:t.a/step` and `:t/a.step`, whose ids were once joined to one
   text: the step that breaks the invariant was replaced by the harmless one,
   never reached the kernel, and the false invariant was stamped :proven."
  (:require [clojure.edn :as edn]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [clojure.test.check :as tc]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.joint-induction-test :as joint]
            [hive-domain.kernel-skip :as kernel]
            [hive-domain.lower.ansatz :as ansatz]
            [hive-domain.lower.inductive :as inductive]
            [hive-domain.lower.obligation-id :as oid]
            [hive-domain.machine :as machine]
            [hive-domain.mutate.redundancy :as redundancy]
            [hive-domain.proof :as proof]
            [hive-domain.workspace :as workspace])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private n [:get [:var :state] :n])

(defn- colliding
  "A counter 0..3 that climbs by `:<run>.a/step` and returns to 0 from 3 by
   `:<run>/a.step`. Its invariant n <= 1 is false at the reachable n = 2."
  [run]
  (let [id #(keyword run %)
        move (fn [transition guard next-n]
               [transition {:id transition :state (id "state") :input (id "input")
                            :input-domain [{:by 1}] :guard guard :updates {:n next-n}}])]
    {:domain/id (id "v1")
     :domain/version "1.0.0"
     :types {(id "state") [:map {:closed true} [:n [:int {:min 0 :max 3}]]]
             (id "input") [:map {:closed true} [:by [:int {:min 1 :max 1}]]]}
     :operations {}
     :laws {(id "low") {:kind :invariant :params {:state (id "state")}
                        :assert [:<= n 1] :targets #{:ansatz}}}
     :machines {(id "machine")
                {:state (id "state") :initial {:n 0} :commands {}
                 :invariants [(id "low")] :liveness []
                 :transitions (into {} [(move (keyword (str run ".a") "step") [:< n 3] [:+ n 1])
                                        (move (id "a.step") [:= n 3] 0)])}}}))

(defn- refuses-the-collision!
  [run backend-of]
  (let [spec (colliding run)
        low (keyword run "low")
        {:keys [report statuses verdict artifact backend bundle]}
        (#'joint/pipeline spec backend-of)]
    (is (= 3 (count (proof/machine-obligations artifact))) "init and both steps")
    (is (= {:status :open :obligations 3} (dissoc (get report low) :failing)))
    (is (= [(keyword (str run ".a") "step")] (map :transition (get-in report [low :failing]))))
    (is (= {low :unproven} statuses))
    (is (not= :verified verdict))
    (is (false? (:ok? (evidence/verify artifact backend bundle))))))

(deftest a-step-is-not-lost-under-the-id-of-another
  (refuses-the-collision! "t" (deref #'joint/oracle)))

(deftest ^:kernel the-kernel-is-asked-both-steps
  (let [store (.toFile (Files/createTempDirectory "hive-domain-id"
                                                  (make-array FileAttribute 0)))]
    (if-let [ports (workspace/ansatz-ports store)]
      (refuses-the-collision! (str "t" (System/nanoTime))
                              (constantly (proof/ansatz-backend ports)))
      (kernel/skip! "the colliding transition ids were not measured"))))

;; --- the encoding ------------------------------------------------------------

(def ^:private gen-text
  "Short text over the separators and the escape character of the encoding, so
   that two draws often differ in a separator alone."
  (gen/fmap str/join (gen/vector (gen/elements [\a \b \x \X \k \q \s \. \/ \- \_ \1 \2 \é]) 1 4)))

(def ^:private gen-keyword
  (gen/one-of [(gen/fmap (fn [[a b]] (keyword a b)) (gen/tuple gen-text gen-text))
               (gen/fmap #(keyword nil %) gen-text)]))

(def ^:private gen-subject
  "`[machine law transition index]`."
  (gen/tuple gen-keyword gen-keyword gen-keyword (gen/choose 1 12)))

(defn- step-id [[machine law transition index]]
  (inductive/obligation-id machine law ["step" transition index]))

(defn- regrouped
  "The keywords whose namespace and name spell the text of `k` cut elsewhere:
   what a joined text confuses."
  [k]
  (let [text (str/replace (subs (str k) 1) "/" ".")]
    (for [i (range 1 (dec (count text))) :when (= \. (nth text i))]
      (keyword (subs text 0 i) (subs text (inc i))))))

(deftest distinct-subjects-have-distinct-ids
  (let [result (tc/quick-check
                2000
                (prop/for-all [subjects (gen/vector gen-subject 2 12)]
                  (let [subjects (distinct (mapcat (fn [[m l t i :as subject]]
                                                     (into [subject]
                                                           (concat (map #(vector m l % i) (regrouped t))
                                                                   (map #(vector m % t i) (regrouped l))
                                                                   (map #(vector % l t i) (regrouped m)))))
                                                   subjects))
                        ids (map step-id subjects)]
                    (and (= (count subjects) (count (set ids)))
                         (= (count subjects) (count (set (map ansatz/theorem-symbol ids))))
                         (= ids (edn/read-string (pr-str ids))))))
                :seed 20261222)]
    (is (true? (:pass? result)) (pr-str (:shrunk result)))))

(deftest the-reported-collisions-are-distinct
  (testing "two invariants"
    (is (not= (step-id [:x/m :x/i :c/d.step.e.f 1])
              (step-id [:x/m :x/i.step.c.d :e/f 1]))))
  (testing "two machines"
    (is (not= (step-id [:m/p.q :x/i :x/t 1])
              (step-id [:m.p/q :x/i :x/t 1])))))

(deftest an-initial-and-a-step-id-never-meet
  (is (not= (inductive/obligation-id :m/m :l/l ["init"])
            (inductive/obligation-id :m/m :l/l ["step" :init/init 1])))
  (testing "a keyword and the text it prints as are different parts"
    (is (not= (oid/machine-id :inductive :m/m :l/l [:a/b])
              (oid/machine-id :inductive :m/m :l/l [":a/b"])))))

;; --- a duplicate id is refused whatever the encoding does -----------------------

(deftest a-duplicate-id-is-refused-and-names-both-sources
  (with-redefs [inductive/obligation-id (fn [_ _ [kind]] (keyword "same" kind))]
    (let [data (try (domain/compile-domain (colliding "dup")) nil
                    (catch clojure.lang.ExceptionInfo e (ex-data e)))]
      (is (= ::oid/duplicate (:error data)))
      (is (= #{:dup.a/step :dup/a.step} (set (map :transition (:owners data))))))))

(deftest a-law-cannot-take-the-id-of-an-obligation
  (let [taken (inductive/obligation-id :t/machine :t/low ["init"])
        spec (assoc-in (colliding "t") [:laws taken]
                       {:kind :invariant :params {:state :t/state}
                        :assert [:<= n 3] :targets #{:ansatz}})
        ;; `check` refuses the id; the proof run refuses it by itself too
        artifact (domain/compile-unchecked (domain/normalize spec))]
    (is (= [:reserved-law-id] (map :reason (:errors (domain/check spec)))))
    (is (= ::oid/duplicate
           (try (proof/prove! artifact (@#'joint/oracle artifact)) nil
                (catch clojure.lang.ExceptionInfo e (:error (ex-data e))))))))

(deftest guard-redundancy-obligations-keep-both-transitions
  (let [artifact (domain/compile-domain (colliding "t"))]
    (is (= #{:t.a/step :t/a.step}
           (set (map :transition (vals (redundancy/obligations artifact :t/machine))))))))

;; --- the evidence side counts for itself ----------------------------------------

(deftest a-bundle-with-fewer-obligations-than-the-spec-is-refused
  (let [spec (-> (colliding "t") (assoc-in [:laws :t/low :assert] [:<= n 3]))
        {:keys [artifact backend bundle statuses]} (#'joint/pipeline spec @#'joint/oracle)
        lost (inductive/obligation-id :t/machine :t/low ["step" :t.a/step 1])
        short (-> bundle
                  (update :certificates dissoc lost)
                  (update-in [:machines :t/machine :invariants :t/low :obligations]
                             #(filterv (complement #{lost}) %)))
        stamp #(:hive.proof/currency (machine/proof-stamp {:domain spec :machine :t/machine} %))]
    (is (= {:t/low :proven} statuses))
    (is (= :current (stamp bundle)))
    (testing "even when the lowering itself loses the row"
      (let [stated inductive/obligations]
        (with-redefs [inductive/obligations (fn [& args] (dissoc (apply stated args) lost))]
          (is (= :unsupported (evidence/run-verdict (:domain artifact) short)))
          (is (false? (:ok? (evidence/verify artifact backend short))))
          (is (= :stale (stamp short))))))))

(deftest evidence-under-the-old-names-is-refused
  (let [spec (-> (colliding "t") (assoc-in [:laws :t/low :assert] [:<= n 3]))
        {:keys [artifact backend bundle]} (#'joint/pipeline spec @#'joint/oracle)
        old (into {} (map-indexed (fn [i id] [id (keyword "t.machine" (str "t.low.old." i))]))
                  (get-in bundle [:machines :t/machine :invariants :t/low :obligations]))
        renamed (-> bundle
                    (update :certificates update-keys #(get old % %))
                    (update-in [:machines :t/machine :invariants :t/low :obligations] #(mapv old %)))
        verified (evidence/verify artifact backend renamed)]
    (is (= :unsupported (evidence/run-verdict (:domain artifact) renamed)))
    (is (= [false :unsupported] ((juxt :ok? :reason) verified)))
    (is (= (zipmap (vals old) (repeat :stale)) (:failed verified)))
    (is (= :stale (:hive.proof/currency
                   (machine/proof-stamp {:domain spec :machine :t/machine} renamed))))))
