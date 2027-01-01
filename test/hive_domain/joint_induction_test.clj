(ns hive-domain.joint-induction-test
  "Sibling invariants may be assumed only as one simultaneous induction. The
   counterexample is a counter 0..3 whose invariant `mid` (n <= 1) is false at
   n = 2, yet every one of its obligations is proven, because its step assumes
   the sibling `low` (n <= 0), which is not inductive."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.test.check.generators :as gen]
            [hive-domain.core :as domain]
            [hive-domain.deadlock :as deadlock]
            [hive-domain.evidence :as evidence]
            [hive-domain.expr :as expr]
            [hive-domain.kernel-skip :as kernel]
            [hive-domain.machine :as machine]
            [hive-domain.proof :as proof]
            [hive-domain.workspace :as workspace]
            [hive-domain.induction :as induction]
            [hive-domain.lower.inductive :as inductive]
            [hive-domain.checker :as checker]
            [hive-domain.checker.ansatz]
            [hive-domain.evidence.joint :as joint]
            [clojure.string :as str]
            [hive-domain.premise :as premise]
            [hive-domain.joint-retry :as joint-retry])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private n [:get [:var :state] :n])

(deftest an-invariant-is-established-only-with-everything-it-assumes
  (let [claim (fn [proven? & assumes] {:proven? proven? :assumes (set assumes)})
        chain {:t/a (claim true :t/b) :t/b (claim true :t/c) :t/c (claim false)
               :t/d (claim true :t/d) :t/e (claim true) :t/f {:proven? true :assumes nil}
               :t/g (claim true :t/f)}]
    (is (= #{:t/d :t/e} (induction/established chain)))
    (testing "the cause is named, not the siblings it brought down"
      (is (= [:t/c] (induction/unproven-assumptions chain :t/a)))
      (is (= [:t/f] (induction/unproven-assumptions chain :t/g))))
    (is (nil? (induction/assumed [[] nil])))
    (is (= #{:t/a :t/b} (induction/assumed [[] [:t/a :t/b]])))))

(defn- counter
  "A counter over 0..3 from 0, under ids in the namespace `run`. `invariants`
   is label -> assertion, `transitions` label -> `[guard next-n]`."
  [run invariants transitions]
  (let [id #(keyword run %)]
    {:domain/id (id "v1")
     :domain/version "1.0.0"
     :types {(id "state") [:map {:closed true} [:n [:int {:min 0 :max 3}]]]
             (id "input") [:map {:closed true} [:by [:int {:min 1 :max 1}]]]}
     :operations {}
     :laws (into {} (map (fn [[label assertion]]
                           [(id label) {:kind :invariant
                                        :params {:state (id "state")}
                                        :assert assertion
                                        :targets #{:ansatz}}]))
                 invariants)
     :machines {(id "machine")
                {:state (id "state")
                 :initial {:n 0}
                 :commands {}
                 :invariants (mapv id (sort (keys invariants)))
                 :liveness []
                 :terminal [:= n 3]
                 :transitions
                 (into {} (map (fn [[label [guard next-n]]]
                                 [(id label) {:id (id label)
                                              :state (id "state")
                                              :input (id "input")
                                              :input-domain [{:by 1}]
                                              :guard guard
                                              :updates {:n next-n}}]))
                       transitions)}}}))

(def ^:private up {"up" [[:< n 3] [:+ n 1]]})
(def ^:private false-pair {"low" [:<= n 0] "mid" [:<= n 1]})
(def ^:private true-pair {"floor" [:>= n 0] "roof" [:<= n 3]})

(defn- holds-at?
  "Truth of the lowered proposition `prop` with its one binder, `state_n`,
   bound to `x`."
  [prop x]
  (letfn [(value [term]
            (cond (symbol? term) x
                  (seq? term) (let [[head a b] term]
                                (({'+ + '- - '* *} head) (value a) (value b)))
                  :else term))]
    (let [[head a b c] prop]
      (case head
        => (or (not (holds-at? a x)) (holds-at? b x))
        And (and (holds-at? a x) (holds-at? b x))
        Or (or (holds-at? a x) (holds-at? b x))
        Not (not (holds-at? a x))
        (({'= = '< < '<= <= '> > '>= >=} head) (value b) (value c))))))

(defn- oracle
  "A backend that decides the theorem it is GIVEN at every value of the
   counter: what a complete kernel would answer. It takes the artifact the
   live backend is built without."
  [_artifact]
  {:prove (fn [{:keys [prop] :as lowered}]
            (if (every? #(holds-at? prop %) (range -1 6))
              (assoc (select-keys lowered [:theorem :params :prop :tactics])
                     :status :proven :artifact "sha256:oracle")
              {:status :refused :reason :kernel-refused :error "counterexample"}))
   :verify (fn [_] true)})

(defn- pipeline
  "Compile, prove, bundle, audit and rule on `spec`; `backend-of` answers the
   backend for the compiled artifact."
  [spec backend-of]
  (let [artifact (domain/compile-domain spec)
        backend (backend-of artifact)
        proved (proof/prove! artifact backend)
        bundle (evidence/bundle proved {:module "joint"})]
    {:artifact artifact
     :backend backend
     :bundle bundle
     :report (-> proved (get-in [:report :assurance :inductive]) vals first)
     :statuses (-> bundle :machines vals first :invariants (update-vals :status))
     :audit (evidence/audit bundle)
     :verdict (evidence/run-verdict (:domain artifact) bundle)}))

(defn- refuses-the-counterexample!
  "`invariants` states `low` (n = 0, not inductive) and `mid` (n <= 1, false at
   n = 2, whose step holds only under `low`)."
  [run invariants backend-of]
  (let [low (keyword run "low")
        mid (keyword run "mid")
        {:keys [report statuses audit verdict artifact backend bundle]}
        (pipeline (counter run invariants up) backend-of)]
    (is (= :open (get-in report [low :status])))
    (is (= [(keyword run "up")] (keep :transition (get-in report [low :failing]))))
    (testing "every obligation of mid is proven, and it still is not :proven"
      (is (= {:status :open :obligations 2 :assumes-unproven [low]} (get report mid))))
    (is (= {low :unproven mid :unproven} statuses))
    (is (= [] audit))
    (is (= :nothing-established verdict))
    (is (false? (:ok? (evidence/verify artifact backend bundle))))))

(deftest a-false-invariant-is-not-proven-by-assuming-a-false-sibling
  (refuses-the-counterexample! "joint" false-pair oracle))

(defn- beside-a-vacuous-one
  "A counter whose invariant `good` holds everywhere, beside `vac`, whose
   premise holds nowhere."
  [run]
  (assoc-in (counter run {"good" [:or [:<= n 1] [:> n 1]] "vac" [:<= n 0]} up)
            [:laws (keyword run "vac") :when]
            [:and [:<= n 1] [:not [:<= n 1]]]))

(defn- assumptions-of
  "What the stored certificates of invariant `id` say they assume."
  [bundle id]
  (into #{} (mapcat #(get-in bundle [:certificates % :assumes]))
        (-> bundle :machines vals first :invariants (get id) :obligations)))

(deftest a-vacuous-invariant-is-no-assumed-sibling
  (testing "it holds everywhere, so nothing is proven from it and nothing waits for it"
    (let [{:keys [report statuses audit verdict artifact backend bundle]}
          (pipeline (beside-a-vacuous-one "vac") oracle)]
      (is (= {:status :proven :obligations 2} (:vac/good report)))
      (is (= {:vac/good :proven :vac/vac :unproven} statuses))
      (is (= #{:vac/good} (assumptions-of bundle :vac/good)))
      (is (= [] audit))
      (is (= :verified verdict))
      (is (= {:ok? true :reason :verified}
             (select-keys (evidence/verify artifact backend bundle) [:ok? :reason])))))
  (testing "one nobody could judge is not vacuous: it is assumed and has to be proven"
    (with-redefs [premise/valuation-budget 0]
      (let [{:keys [statuses bundle]} (pipeline (beside-a-vacuous-one "unk") oracle)]
        (is (= {:unk/good :proven :unk/vac :proven} statuses))
        (is (= #{:unk/good :unk/vac} (assumptions-of bundle :unk/good))))
      (let [refusing (fn [artifact]
                       (let [{:keys [prove] :as backend} (oracle artifact)
                             of-vac (into #{} (keep (fn [[id {:keys [invariant]}]]
                                                      (when (= :ref/vac invariant) id)))
                                          (proof/machine-obligations artifact))]
                         (assoc backend :prove #(if (of-vac (:law %))
                                                  {:status :refused :reason :kernel-refused :error "no"}
                                                  (prove %)))))
            {:keys [report bundle]} (pipeline (beside-a-vacuous-one "ref") refusing)]
        (is (= :open (get-in report [:ref/vac :status])))
        (testing "when it is not, the other has to be proven without it"
          (is (= {:status :proven :obligations 2} (:ref/good report)))
          (is (= #{:ref/good} (assumptions-of bundle :ref/good))))))))

(deftest the-entry-and-the-failure-name-the-sibling-not-the-invariant
  (let [{:keys [bundle verdict]} (pipeline (assoc-in (counter "why" false-pair up)
                                                     [:laws :why/other]
                                                     {:kind :invariant :params {:state :why/state}
                                                      :assert [:>= n 0] :targets #{:ansatz}})
                                           oracle)
        entry #(get-in bundle [:machines :why/machine :invariants %])
        reasons (into {} (keep (fn [{:keys [subject reason]}]
                                 (when-not (:transition subject) [(:law subject) reason])))
                      (:failures bundle))]
    (is (= {:status :unproven :reason :assumes-unproven :assumes-unproven [:why/low]}
           (select-keys (entry :why/mid) [:status :reason :assumes-unproven])))
    (is (= {:status :unproven} (select-keys (entry :why/low) [:status :reason :assumes-unproven])))
    (is (= {:why/low :not-inductive :why/mid :assumes-unproven} reasons))
    (is (= :verified verdict) "an open invariant alone does not fail a run, as before")
    (testing "a refuted invariant keeps the refutation as its reason"
      (let [artifact (proof/prove! (domain/compile-domain (counter "ref" false-pair up))
                                   (oracle (domain/compile-domain (counter "ref" false-pair up))))
            refuted (evidence/bundle artifact {:module "joint"
                                               :model-checks {:ref/machine
                                                              {:verdict :violated :laws [:ref/mid]
                                                               :violated [:ref/mid]}}})]
        (is (= {:status :failed :reason :tlc-violation}
               (select-keys (get-in refuted [:machines :ref/machine :invariants :ref/mid])
                            [:status :reason :assumes-unproven])))))))

(deftest the-last-line-of-prove-counts-the-invariants-not-proven
  (let [last-line (fn [& results]
                    (str/trim (with-out-str (#'workspace/print-prove-verdict results))))
        verified (fn [& statuses] {:module "m" :verdict :verified :invariants statuses})]
    (is (= "OK 2 module(s) verified; 2 of 3 machine invariants not proven"
           (last-line (verified :proven :unproven) (verified :model-checked))))
    (is (= "OK 1 module(s) verified" (last-line (verified :proven))))
    (is (= "OK 1 module(s) verified" (last-line (verified))))))

(deftest prove-prints-which-sibling-keeps-an-invariant-open
  (let [{:keys [bundle]} (pipeline (counter "say" false-pair up) oracle)
        lines (joint/open-lines bundle)]
    (is (= [(str ":say/machine :say/low open: 1 of 2 obligations not proven "
                 "{[:rejected :kernel-refused] 1}")
            (str ":say/machine :say/mid open: own obligations proven, "
                 "but they assume :say/low")]
           lines))
    (let [printed (with-out-str
                    (#'workspace/print-prove-result
                     {:module "say" :file "f" :statuses {} :open lines}))]
      (is (every? #(str/includes? printed %) lines)))
    (testing "nothing is said of a machine whose invariants are proven"
      (is (= [] (joint/open-lines
                 (:bundle (pipeline (counter "quiet" true-pair up) oracle))))))))

(deftest the-checker-names-what-a-part-of-a-machine-assumes
  (let [ask (fn [run invariants wanted]
              (let [artifact (domain/compile-domain (counter run invariants up))
                    {:keys [prove verify]} (oracle artifact)
                    ids (keep (fn [[id {:keys [invariant]}]]
                                (when (contains? (set (map #(keyword run %) wanted)) invariant) id))
                              (proof/machine-obligations artifact))]
                (with-redefs [proof/ansatz-backend (constantly {:prove prove :verify verify})]
                  (checker/check-machine-with {:checker :ansatz :machine artifact
                                               :properties ids :ports {}}))))
        rows (comp set (partial map :verdict) :results)
        summary (juxt :ok? :verdict :assumes-unproven rows)]
    (testing "every obligation of mid holds, and mid is false"
      (is (= [false :not-proven [:part/low] #{:holds}]
             (summary (ask "part" false-pair ["mid"])))))
    (testing "asked with its sibling, the sibling is still the open one"
      (is (= [false :not-proven [:both/low] #{:holds :not-proven}]
             (summary (ask "both" false-pair ["low" "mid"])))))
    (testing "a true invariant asked alone still rests on the one left out"
      (is (= [false :not-proven [:alone/floor] #{:holds}]
             (summary (ask "alone" true-pair ["roof"])))))
    (testing "asked together, nothing is left open"
      (is (= [true :holds nil #{:holds}]
             (summary (ask "whole" true-pair ["floor" "roof"])))))))

(deftest invariants-proven-together-stay-proven
  (let [{:keys [report audit verdict artifact backend bundle]}
        (pipeline (counter "together" true-pair up) oracle)]
    (is (= {:together/floor {:status :proven :obligations 2}
            :together/roof {:status :proven :obligations 2}}
           report))
    (is (= [] audit))
    (is (= :verified verdict))
    (is (true? (:ok? (evidence/verify artifact backend bundle))))))

;; --- stored evidence ---------------------------------------------------------

(defn- antecedents
  "The hypotheses of an `[:implies h [:implies ... goal]]` chain."
  [expression]
  (loop [expression expression found #{}]
    (if (and (vector? expression) (= :implies (first expression)))
      (recur (nth expression 2) (conj found (second expression)))
      found)))

(defn- never-in
  "The quantified claim that `n` is none of `values`."
  [& values]
  [:every [:x [:literal (vec values)]] [:not= n [:var :x]]])

(def ^:private quantified-false-pair
  "`false-pair` over 0..3, each bound as a quantifier."
  {"low" (never-in 1 2 3) "mid" (never-in 2 3)})

(deftest a-quantified-sibling-is-held-to-the-same-rule
  (refuses-the-counterexample! "quantified" quantified-false-pair oracle)
  (testing "an invariant whose body reads its binder gets its init proof"
    (is (= {:quantified/never {:status :proven :obligations 2}}
           (:report (pipeline (counter "quantified" {"never" (never-in 5 7)} up)
                              oracle))))))

(deftest the-recorded-assumptions-are-the-hypotheses-of-the-theorem
  (doseq [[run invariants] {"plain" false-pair
                            "conjunction" {"both" [:and [:>= n 0] [:<= n 3]] "roof" [:<= n 3]}
                            "quantified" quantified-false-pair
                            "whole" {"low" [:<= n 0]
                                     "state" [:= [:var :state] [:literal {:n 0}]]}}
          :let [artifact (domain/compile-domain (counter run invariants up))
                conjuncts #(if (= :and (first %)) (rest %) [%])]
          {:keys [kind law expression assumes]} (vals (proof/machine-obligations artifact))
          :when expression]
    (testing law
      (let [stated (antecedents expression)]
        (is (= (if (= :inductive-init kind)
                 #{}
                 (set (for [[label assertion] invariants
                            :when (every? stated (conjuncts assertion))]
                        (keyword run label))))
               (set assumes)))))))

(defn- stamped-proven
  "`bundle` with `invariant` of `machine` stamped `:proven`, as the rule before
   joint induction stamped it."
  [bundle machine invariant]
  (-> bundle
      (assoc-in [:inductive machine invariant] {:status :proven :obligations 2})
      (assoc-in [:machines machine :invariants invariant :status] :proven)))

(defn- without-record
  "`bundle` in the old shape: no certificate says what it assumed."
  [bundle]
  (update bundle :certificates update-vals #(dissoc % :assumes)))

(defn- refused?
  [{:keys [artifact backend]} bundle]
  (is (evidence/valid? bundle) "refused by the rule, not by the schema")
  (is (= :unsupported (evidence/run-verdict (:domain artifact) bundle)))
  (let [{:keys [ok? reason]} (evidence/verify artifact backend bundle)]
    (is (= [false :unsupported] [ok? reason]))))

(deftest stored-evidence-is-held-to-the-same-rule
  (let [spec (counter "joint" false-pair up)
        {:keys [bundle] :as run} (pipeline spec oracle)
        forged (stamped-proven bundle :joint/machine :joint/mid)
        mid-steps (get-in bundle [:machines :joint/machine :invariants :joint/mid :obligations])]
    (testing "a bundle the old rule wrote"
      (is (= [{:path [:machines :joint/machine :invariants :joint/mid]
               :claimed :proven :supported :unproven}]
             (evidence/audit (without-record forged))))
      (is (= :unsupported (evidence/run-verdict (without-record forged))))
      (refused? run (without-record forged)))
    (testing "a :proven stamp written over an unproven sibling"
      (is (= [:joint/mid] (map (comp peek :path) (evidence/audit forged))))
      (refused? run forged))
    (testing "a record edited to hide the sibling differs from the declaration"
      (let [hidden (reduce (fn [b id] (assoc-in b [:certificates id :assumes] []))
                           forged mid-steps)]
        (refused? run hidden)
        (is (= :stale (:hive.proof/currency
                       (machine/proof-stamp {:domain spec :machine :joint/machine} hidden))))))
    (testing "a sibling stamped :proven without its step"
      (let [init-only (-> forged
                          (stamped-proven :joint/machine :joint/low)
                          (update-in [:machines :joint/machine :invariants :joint/low :obligations]
                                     #(filterv (set (keys (:certificates bundle))) %)))]
        (refused? run init-only)))))

(deftest a-bundle-without-the-record-is-refused-even-when-every-sibling-is-proven
  (let [{:keys [bundle] :as run} (pipeline (counter "together" true-pair up) oracle)]
    (refused? run (without-record bundle))))

(deftest a-shortened-record-is-refused-against-the-theorem-it-is-bound-to
  (let [spec (counter "together" true-pair up)
        {:keys [artifact backend bundle] :as run} (pipeline spec oracle)
        step (inductive/obligation-id :together/machine :together/roof ["step" :together/up 1])
        shortened (assoc-in bundle [:certificates step :assumes] [:together/roof])]
    (is (= [:together/floor :together/roof]
           (get-in bundle [:certificates step :assumes])))
    (testing "the bundle alone is consistent: only the declaration can tell"
      (is (= [] (evidence/audit shortened))))
    (refused? run shortened)
    (is (= {step :stale} (:failed (evidence/verify artifact backend shortened))))
    (is (= :stale (:hive.proof/currency
                   (machine/proof-stamp {:domain spec :machine :together/machine}
                                        shortened))))))

;; --- property ------------------------------------------------------------------

(def ^:private gen-invariant
  "Assertions that hold at n = 0."
  (gen/one-of [(gen/fmap (fn [k] [:<= n k]) (gen/choose 0 3))
               (gen/fmap (fn [k] [:not= n k]) (gen/choose 1 3))
               (gen/fmap (fn [k] [:or [:<= n k] [:= n 3]]) (gen/choose 0 2))]))

(def ^:private gen-transition
  "A guard and a next value inside 0..3."
  (gen/let [low (gen/choose 0 3)
            guard (gen/elements [[:<= n low] [:= n low] [:< n 3]])
            next-n (gen/one-of [(gen/fmap (fn [d] [:min [:+ n d] 3]) (gen/choose 1 2))
                                (gen/choose 0 3)])]
    [guard next-n]))

(def ^:private gen-counter
  (gen/let [invariants (gen/vector gen-invariant 2 4)
            transitions (gen/vector gen-transition 1 3)]
    (counter "generated"
             (into {} (map-indexed (fn [i a] [(str "inv-" i) a])) invariants)
             (into {} (map-indexed (fn [i t] [(str "step-" i) t])) transitions))))

(defn- refuted-by-exploration
  "The invariants false at a reachable state of the compiled machine."
  [artifact]
  (let [states (:states (deadlock/reachable
                         (assoc (get-in artifact [:machines :generated/machine])
                                :initial {:n 0})
                         10))]
    (set (for [[id law] (:laws artifact)
               :when (some #(not (expr/holds? (:expression law) {:state %})) states)]
           id))))

(defn- judged
  "What the rule and exploration say of one generated counter. `:assumed-only`
   are the refuted invariants whose own obligations are all proven: the ones a
   rule that ignores the siblings would stamp."
  [spec]
  (let [artifact (domain/compile-unchecked (domain/normalize spec))
        proved (proof/prove! artifact (oracle artifact))
        report (get-in proved [:report :assurance :inductive :generated/machine])
        refuted (refuted-by-exploration artifact)]
    {:spec spec
     :false-proofs (filter #(= :proven (get-in report [% :status])) refuted)
     :assumed-only (filter #(empty? (get-in report [% :failing])) refuted)
     :proven (count (filter #(= :proven (:status %)) (vals report)))}))

(defn- largest-inductive-set
  "The largest set of the invariants of a counter whose members hold at n = 0
   and are kept by every step from a state where all of them hold, by trying
   every subset at every state of the type."
  [artifact]
  (let [{:keys [transitions]} (get-in artifact [:machines :generated/machine])
        holds? (fn [id x] (expr/holds? (get-in artifact [:laws id :expression])
                                       {:state {:n x}}))
        steps (for [x (range 4)
                    {:keys [guard updates]} (vals transitions)
                    :let [env {:state {:n x} :input {:by 1}}
                          y (expr/evaluate (:n updates) env)]
                    :when (and (expr/holds? guard env) (<= 0 y 3))]
                [x y])
        inductive? (fn [ids]
                     (and (every? #(holds? % 0) ids)
                          (every? (fn [[x y]]
                                    (or (not-every? #(holds? % x) ids)
                                        (every? #(holds? % y) ids)))
                                  steps)))
        subsets (reduce (fn [found id] (into found (map #(conj % id)) found))
                        [#{}] (keys (:laws artifact)))]
    (apply max-key count (filter inductive? subsets))))

(deftest an-invariant-exploration-refutes-is-never-proven
  (let [found (mapv #(judged (gen/generate gen-counter 30 %)) (range 300))]
    (is (= [] (mapv :spec (filter (comp seq :false-proofs) found))))
    (testing "the run is not vacuous"
      (is (<= 20 (count (filter (comp seq :assumed-only) found)))
          "false siblings would have let refuted invariants through")
      (is (<= 20 (count (filter (comp pos? :proven) found)))
          "some invariants are proven"))))

(deftest every-invariant-that-can-be-proven-is
  (let [found (for [seed (range 300)
                    :let [artifact (domain/compile-unchecked
                                    (domain/normalize (gen/generate gen-counter 30 seed)))
                          calls (atom 0)
                          backend (update (oracle artifact) :prove
                                          (fn [prove] (fn [x] (swap! calls inc) (prove x))))
                          report (-> (proof/prove! artifact backend)
                                     (get-in [:report :assurance :inductive :generated/machine]))
                          laws (count (:laws artifact))
                          steps (count (get-in artifact [:machines :generated/machine
                                                         :transitions]))
                          first-round (+ laws (count (proof/machine-obligations artifact)))
                          spent @calls
                          proven #(set (keep (fn [[id row]] (when (= :proven (:status row)) id)) %))
                          once (-> (proof/prove! artifact backend {:retry-limit 0})
                                   (get-in [:report :assurance :inductive :generated/machine]))]]
                {:seed seed
                 :missed? (not= (largest-inductive-set artifact) (proven report))
                 :lost (remove (proven report) (proven once))
                 :false-once (filter (proven once) (refuted-by-exploration artifact))
                 :retries (- spent first-round)
                 :bound (quot (* steps laws (dec laws)) 2)})]
    (is (= [] (map :seed (filter :missed? found))))
    (testing "what one round proves is true, and the retry loses none of it"
      (is (= [] (mapcat :lost found)))
      (is (= [] (mapcat :false-once found))))
    (is (every? #(<= 0 (:retries %) (:bound %)) found))
    (is (<= 20 (count (filter (comp pos? :retries) found))) "some machines need a retry")))

(defn- forgetful
  "The `oracle`, giving up on about one theorem in four that holds, by its name
   and `seed`: a solver may close a step under some hypotheses and run out of
   budget on the same step under fewer."
  [artifact seed]
  (update (oracle artifact) :prove
          (fn [prove]
            (fn [{:keys [theorem] :as lowered}]
              (if (zero? (mod (hash [seed (str theorem)]) 4))
                {:status :error :error "omega work budget exhausted"}
                (prove lowered))))))

(deftest a-solver-that-gives-up-costs-proofs-and-never-soundness
  (let [found (for [seed (range 300)
                    :let [artifact (domain/compile-unchecked
                                    (domain/normalize (gen/generate gen-counter 30 seed)))
                          backend (forgetful artifact seed)
                          run (fn [limit]
                                (let [bundle (evidence/bundle
                                              (proof/prove! artifact backend {:retry-limit limit})
                                              {:module "joint"})]
                                  {:audit (evidence/audit bundle)
                                   :declared (evidence/declaration-mismatches
                                              (:domain artifact) bundle)
                                   :stale (remove #{:valid}
                                                  (vals (proof/reverify artifact backend
                                                                        (:certificates bundle))))
                                   :proven (set (keep (fn [[id {:keys [status]}]]
                                                        (when (= :proven status) id))
                                                      (get-in bundle [:machines :generated/machine
                                                                      :invariants])))}))
                          [once again] (map run [0 1000])
                          refuted (refuted-by-exploration artifact)]]
                {:false-proofs (mapcat #(filter (:proven %) refuted) [once again])
                 :lost (remove (:proven again) (:proven once))
                 :won (remove (:proven once) (:proven again))
                 :unsupported (mapcat (juxt :audit :declared :stale) [once again])})]
    (is (= [] (mapcat :false-proofs found)))
    (is (= [] (mapcat :lost found)))
    (is (every? empty? (mapcat :unsupported found)) "the readers apply the rule prove! does")
    (is (<= 20 (count (mapcat :won found))) "the retry finds proofs")))

(def ^:private waiting-for-low
  "`low` is not inductive; the other two are, without it."
  {"low" [:<= n 0] "floor" [:>= n 0] "roof" [:<= n 3]})

(deftest the-retry-stops-at-its-limit-and-the-bundle-says-so
  (let [artifact (domain/compile-domain (counter "stop" waiting-for-low up))
        calls (atom 0)
        backend (update (oracle artifact) :prove (fn [prove] #(do (swap! calls inc) (prove %))))
        run (fn [limit]
              (reset! calls 0)
              (let [bundle (evidence/bundle (proof/prove! artifact backend {:retry-limit limit})
                                            {:module "joint"})]
                {:calls @calls
                 :bundle bundle
                 :report (get-in bundle [:inductive :stop/machine])}))
        one-round (:calls (run 0))
        why (fn [limit] {:reason :retry-limit :limit limit :spent 0 :needed 2})]
    (testing "a round is started whole or not at all"
      (doseq [limit [0 1]
              :let [{:keys [calls report bundle]} (run limit)]]
        (is (= one-round calls))
        (is (= {:status :open :obligations 2 :assumes-unproven [:stop/low]
                :retry-stopped (why limit)}
               (:stop/floor report) (:stop/roof report)))
        (is (not (contains? (:stop/low report) :retry-stopped)) "it failed by itself")
        (is (= [] (evidence/audit bundle)))
        (is (str/includes? (last (joint/open-lines bundle)) (pr-str (why limit))))))
    (testing "at the attempts it needs it is not stopped"
      (let [{:keys [calls report]} (run 2)]
        (is (= (+ 2 one-round) calls))
        (is (= {:status :proven :obligations 2} (:stop/floor report) (:stop/roof report)))))))

(deftest the-limit-counts-the-attempts-of-every-round
  ;; Each round refutes one more bound: 3, then 2, then 1 attempts.
  (let [bounds (into {} (map (fn [k] [(str "at-most-" k) [:<= n k]])) (range 4))
        artifact (domain/compile-domain (counter "chain" bounds up))
        rows (fn [limit]
               (-> (proof/prove! artifact (oracle artifact) {:retry-limit limit})
                   (get-in [:report :assurance :inductive :chain/machine])))
        stopped (fn [limit] (:retry-stopped (:chain/at-most-3 (rows limit))))]
    (is (= {:reason :retry-limit :limit 4 :spent 3 :needed 2} (stopped 4)))
    (is (= {:reason :retry-limit :limit 5 :spent 5 :needed 1} (stopped 5)))
    (is (= {:chain/at-most-0 :open :chain/at-most-1 :open
            :chain/at-most-2 :open :chain/at-most-3 :proven}
           (update-vals (rows 6) :status)))))

(deftest without-a-limit-the-default-applies
  (let [artifact (domain/compile-domain (counter "default" true-pair up))
        backend (oracle artifact)
        limit-of (fn [& options]
                   (let [seen (atom nil)]
                     (with-redefs [joint-retry/settled (fn [_ _ limit results]
                                                         (reset! seen limit)
                                                         results)]
                       (apply proof/prove! artifact backend options))
                     @seen))]
    (is (= [1000 1000 1000 1000]
           [(limit-of) (limit-of nil) (limit-of {}) (limit-of {:retry-limit nil})]))
    (is (= [0 7] [(limit-of {:retry-limit 0}) (limit-of {:retry-limit 7})]))))

(deftest a-bundle-proven-again-is-held-to-the-hypotheses-it-records
  (let [{:keys [artifact backend bundle audit verdict]}
        (pipeline (counter "again" waiting-for-low up) oracle)
        step (inductive/obligation-id :again/machine :again/roof ["step" :again/up 1])
        verify #(select-keys (evidence/verify artifact backend %) [:ok? :reason])
        recorded #(assoc-in bundle [:certificates step :assumes] %)]
    (is (= [:again/floor :again/roof] (get-in bundle [:certificates step :assumes])))
    (is (= [[] :verified {:ok? true :reason :verified}] [audit verdict (verify bundle)]))
    (testing "a record of other invariants than the theorem was proven from is refused"
      (doseq [other [[] [:again/roof] [:again/roof :again/floor] [:again/unknown]
                     [:again/floor :again/roof :again/unknown]
                     [:again/floor :again/low :again/roof] nil]]
        (testing (pr-str other)
          (is (= :unsupported (evidence/run-verdict (:domain artifact) (recorded other))))
          (is (= {:ok? false :reason :unsupported} (verify (recorded other)))))))))

(deftest a-refused-obligation-is-not-stated-again-for-a-certificate
  (let [obligation {:law :r/step :machine :r/machine :assumes [:r/a :r/b]
                    :status :ready-to-lower}
        again (assoc obligation :assumes [:r/a])
        restate (constantly {:r/step again})
        certificate {:assumes [:r/a]}
        refused (assoc obligation :status :unsupported)]
    (is (= again (inductive/as-assumed restate obligation certificate)))
    (is (= refused (inductive/as-assumed restate refused certificate)))))

(deftest the-retry-and-its-readers-leave-out-the-same-vacuous-invariant
  (let [failing-too (-> (beside-a-vacuous-one "vacuous")
                        (assoc-in [:laws :vacuous/low]
                                  {:kind :invariant :params {:state :vacuous/state}
                                   :assert [:<= n 0] :targets #{:ansatz}})
                        (update-in [:machines :vacuous/machine :invariants] conj :vacuous/low))
        {:keys [statuses audit verdict artifact backend bundle]} (pipeline failing-too oracle)]
    (is (= {:vacuous/good :proven :vacuous/low :unproven :vacuous/vac :unproven} statuses))
    (is (= #{:vacuous/good} (assumptions-of bundle :vacuous/good)))
    (is (= [[] :verified] [audit verdict]))
    (is (= {:ok? true :reason :verified}
           (select-keys (evidence/verify artifact backend bundle) [:ok? :reason])))))

;; --- the real kernel -------------------------------------------------------------

(deftest ^:kernel the-kernel-pipeline-does-not-stamp-the-false-invariant
  (let [store (.toFile (Files/createTempDirectory "hive-domain-joint"
                                                  (make-array FileAttribute 0)))]
    (if-let [ports (workspace/ansatz-ports store)]
      (let [live (constantly (proof/ansatz-backend ports))
            run #(str % (System/nanoTime))]
        (refuses-the-counterexample! (run "joint") false-pair live)
        (testing "with quantified siblings"
          (refuses-the-counterexample! (run "quantified") quantified-false-pair live))
        (testing "a quantified invariant is proven at init and at its step"
          (is (= [{:status :proven :obligations 2}]
                 (vals (:report (pipeline (counter (run "never") {"never" (never-in 5 7)} up)
                                          live)))))))
      (kernel/skip! "the joint induction counterexample was not measured"))))
