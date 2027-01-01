(ns hive-domain.evidence-ownership-test
  "A certificate counts only for the row it was made for. `yes` (n >= 0) and
   `no` (n <= 1, false at n = 2) are plain laws beside a counter 0..3; `floor`
   and `roof` are its invariants. No bundle may end with `no` accepted as
   :proven: not when it is filed under the id of a generated obligation, and
   not when its row or its slot holds the certificate of something else.

   Each case runs on an oracle, and again on the real kernel."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.joint-induction-test :as joint]
            [hive-domain.kernel-skip :as kernel]
            [hive-domain.lower.inductive :as inductive]
            [hive-domain.lower.obligation-id :as oid]
            [hive-domain.machine :as machine]
            [hive-domain.proof :as proof]
            [hive-domain.workspace :as workspace]
            [hive-domain.premise :as premise]
            [hive-domain.evidence.ownership :as ownership]
            [hive-domain.examples.outbound :as outbound]
            [hive-domain.examples.caixa :as caixa]
            [hive-domain.examples.bazaar :as bazaar]
            [hive-domain.examples.parcela :as parcela]
            [hive-domain.examples.todo :as todo])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private n [:get [:var :state] :n])

(def ^:private false-claim [:<= n 1])

(defn- law
  [run kind assertion targets]
  {:kind kind :params {:state (keyword run "state")} :assert assertion :targets targets})

(defn- spec-of
  [run]
  (-> (#'joint/counter run @#'joint/true-pair @#'joint/up)
      (assoc-in [:laws (keyword run "yes")] (law run :invariant [:>= n 0] #{:ansatz}))
      (assoc-in [:laws (keyword run "no")] (law run :invariant false-claim #{:ansatz}))
      (assoc-in [:laws (keyword run "drained")] (law run :liveness [:= n 0] #{:recife}))))

(defn- case-of
  "The proven counter under ids in `run`, and what the cases address in it."
  [run backend-of]
  (let [id #(keyword run %)
        spec (spec-of run)]
    (merge (#'joint/pipeline spec backend-of)
           {:spec spec :yes (id "yes") :no (id "no") :drained (id "drained")
            :machine (id "machine") :floor (id "floor") :roof (id "roof")})))

(defn- with-kernel
  "`f` of a run id no earlier run used and the backend of the real kernel, which
   keeps every theorem name for the life of the JVM."
  [f]
  (let [store (.toFile (Files/createTempDirectory "hive-domain-ownership"
                                                  (make-array FileAttribute 0)))]
    (if-let [ports (workspace/ansatz-ports store)]
      (f (str "own" (System/nanoTime)) (constantly (proof/ansatz-backend ports)))
      (kernel/skip! "the ownership of certificates was not measured"))))

(defn- refused!
  "Every way to rule on `bundle` with its spec at hand refuses it."
  [{:keys [spec machine artifact backend]} bundle]
  (is (evidence/valid? bundle) "refused by the rule, not by the schema")
  (is (= :unsupported (evidence/run-verdict (:domain artifact) bundle)))
  (is (= [false :unsupported]
         ((juxt :ok? :reason) (evidence/verify artifact backend bundle))))
  (is (= :stale (:hive.proof/currency
                 (machine/proof-stamp {:domain spec :machine machine} bundle)))))

(defn- refused-alone!
  "`refused!`, and the bundle alone tells as well."
  [run bundle]
  (is (seq (evidence/audit bundle)))
  (is (= :unsupported (evidence/run-verdict bundle)))
  (refused! run bundle))

(deftest an-open-row-that-names-the-certificate-of-another-law-is-refused
  ;; Its status claims nothing, so only the reference itself can tell.
  (let [{:keys [bundle yes no]} (case-of "ownopen" @#'joint/oracle)
        named (assoc-in bundle [:laws no :certificate] yes)]
    (is (= [] (evidence/audit bundle)))
    (is (= :unproven (get-in named [:laws no :status])))
    (is (= [{:path [:laws no] :claimed :unproven :supported :unproven}]
           (evidence/audit named)))
    (is (= :unsupported (evidence/run-verdict named)))))

;; --- the id of an obligation ---------------------------------------------------

(defn- outcome
  "What a run over `spec`, which no check has passed, ends with for law `id`:
   its status and the verdict of `verify`, or the error that stopped the run."
  [spec backend-of id]
  (try (let [artifact (domain/compile-unchecked (domain/normalize spec))
             backend (backend-of artifact)
             bundle (evidence/bundle (proof/prove! artifact backend) {:module "own"})]
         {:status (get-in bundle [:laws id :status])
          :ok? (:ok? (evidence/verify artifact backend bundle))})
       (catch clojure.lang.ExceptionInfo e {:error (:error (ex-data e))})))

(defn- a-taken-id-certifies-nothing!
  [run backend-of]
  (doseq [[suffix targets] {"a" #{:ansatz} "s" #{:sample} "m" #{:stateful :recife}}
          :let [run (str run suffix)
                taken (inductive/obligation-id (keyword run "machine") (keyword run "floor")
                                               ["init"])
                spec (assoc-in (spec-of run) [:laws taken]
                               (law run :invariant false-claim targets))]]
    (testing (str "a false law with the targets " targets)
      (is (= {:error ::oid/duplicate} (outcome spec backend-of taken)))
      (is (= [{:kind :law :subject [:law taken] :reason :reserved-law-id}]
             (:errors (domain/check spec)))))))

(deftest a-law-under-the-id-of-an-obligation-is-refused
  (a-taken-id-certifies-nothing! "own" @#'joint/oracle))

(deftest ^:kernel the-kernel-certifies-no-law-under-the-id-of-an-obligation
  (with-kernel a-taken-id-certifies-nothing!))

(defn- a-misfiled-result-stamps-nothing!
  [run backend-of]
  (let [artifact (domain/compile-domain (spec-of run))
        proved (proof/prove! artifact (backend-of artifact))
        [yes no] (map #(keyword run %) ["yes" "no"])
        init (inductive/obligation-id (keyword run "machine") (keyword run "floor") ["init"])]
    (doseq [source [yes init]
            :let [filed (assoc-in proved [:proofs no] (get-in proved [:proofs source]))
                  bundle (evidence/bundle filed {:module "own"})]]
      (testing (str "the result of " source)
        (is (= :proven (get-in proved [:proofs source :status])))
        (is (= {:status :unproven :kind :invariant} (get-in bundle [:laws no])))
        (is (contains? (:certificates bundle) source))
        (is (not (contains? (:certificates bundle) no)))))))

(deftest a-result-of-another-subject-stamps-no-law
  (a-misfiled-result-stamps-nothing! "own" @#'joint/oracle))

(deftest ^:kernel a-kernel-result-of-another-subject-stamps-no-law
  (with-kernel a-misfiled-result-stamps-nothing!))

;; --- the row of a law ------------------------------------------------------------

(defn- an-honest-bundle-verifies!
  [{:keys [spec machine artifact backend bundle audit verdict yes no drained floor roof]}]
  (is (= [] audit))
  (is (= :verified verdict (evidence/run-verdict bundle)))
  (is (= [true :verified] ((juxt :ok? :reason) (evidence/verify artifact backend bundle))))
  (is (= :current (:hive.proof/currency
                   (machine/proof-stamp {:domain spec :machine machine} bundle))))
  (is (= {yes :proven no :unproven drained :unproven}
         (update-vals (select-keys (:laws bundle) [yes no drained]) :status)))
  (is (= {floor :proven roof :proven}
         (update-vals (get-in bundle [:machines machine :invariants]) :status))))

(defn- no-row-borrows-a-certificate!
  [run backend-of]
  (let [{:keys [bundle artifact backend yes no drained] :as found} (case-of run backend-of)]
    (testing "the bundle as it was written"
      (an-honest-bundle-verifies! found))
    (doseq [[id kind] {no :invariant drained :invariant}
            borrowed (keys (:certificates bundle))]
      (testing (str id " names the certificate of " borrowed)
        (refused-alone! found (assoc-in bundle [:laws id]
                                        {:status :proven :kind kind :certificate borrowed}))))
    (testing "a proven law names another law's certificate"
      (refused-alone! found (assoc-in bundle [:laws yes :certificate]
                                      (first (remove #{yes} (keys (:certificates bundle)))))))
    (testing "another law's certificate under the law's own id"
      (let [copied (-> bundle
                       (assoc-in [:certificates no] (get-in bundle [:certificates yes]))
                       (assoc-in [:laws no] {:status :proven :kind :invariant :certificate no}))]
        (is (= [] (evidence/audit copied)) "only the declaration can tell")
        (refused! found copied)
        (is (= {no :stale} (:failed (evidence/verify artifact backend copied))))))
    (testing "a liveness law with a copied certificate and the kind of another law"
      (refused! found (-> bundle
                          (assoc-in [:certificates drained] (get-in bundle [:certificates yes]))
                          (assoc-in [:laws drained] {:status :proven :kind :invariant
                                                     :certificate drained}))))))

(deftest no-law-row-borrows-a-certificate
  (no-row-borrows-a-certificate! "own" @#'joint/oracle))

(deftest ^:kernel no-law-row-borrows-a-kernel-certificate
  (with-kernel no-row-borrows-a-certificate!))

;; --- the rows of a bundle are the subjects of its spec ---------------------------

(deftest a-machine-row-owns-the-obligations-it-lists
  (let [{:keys [bundle machine floor roof] :as run} (case-of "own" @#'joint/oracle)
        row #(vector :machines machine :invariants % :obligations)]
    (refused-alone! run (assoc-in bundle (row roof) (get-in bundle (row floor))))))

(deftest a-law-row-under-the-id-of-an-obligation-owns-nothing
  (let [{:keys [bundle machine floor] :as run} (case-of "own" @#'joint/oracle)
        init (inductive/obligation-id machine floor ["init"])]
    (is (contains? (:certificates bundle) init))
    (refused-alone! run (assoc-in bundle [:laws init]
                                  {:status :proven :kind :invariant :certificate init}))))

(deftest a-vacuous-law-is-not-proven-by-its-own-theorem
  (let [spec (assoc-in (spec-of "own") [:laws :own/yes :when] [:and [:<= n 1] [:not [:<= n 1]]])
        artifact (domain/compile-domain spec)
        ;; the bundle of a compiler that does not look at premises
        blind (with-redefs [premise/withhold-law (fn [_ compiled] compiled)]
                (:bundle (#'joint/pipeline spec @#'joint/oracle)))]
    (is (= [:own/yes] (get-in artifact [:report :vacuous-premises])))
    (is (= :proven (get-in blind [:laws :own/yes :status])))
    (is (= [] (evidence/audit blind)) "only the declaration can tell")
    (refused! {:spec spec :machine :own/machine :artifact artifact
               :backend (@#'joint/oracle artifact)}
              blind)))

(deftest the-theorem-asked-of-a-certificate-is-the-one-compilation-states
  (doseq [[label spec] {"counter" (spec-of "own")
                        "vacuous" (assoc-in (spec-of "own") [:laws :own/yes :when]
                                            [:and [:<= n 1] [:not [:<= n 1]]])
                        "bazaar" bazaar/spec "outbound" outbound/spec "todo" (todo/spec)
                        "parcela" (parcela/spec) "caixa" (caixa/spec)}
          :let [{:keys [domain laws]} (domain/compile-domain spec)
                premises (delay (premise/report domain))]
          [id law] laws]
    (testing (str label " " id)
      (is (= (proof/obligation law)
             (#'ownership/law-obligation domain premises id (get-in domain [:laws id])))))))

(deftest a-bundle-has-the-rows-of-its-spec-and-no-other
  (let [{:keys [bundle machine floor no drained] :as run} (case-of "own" @#'joint/oracle)
        paths #(set (map :path (evidence/declaration-mismatches (:spec run) %)))]
    (is (= #{} (paths bundle)))
    (doseq [[label path edited]
            [["a law without a row" [:laws no] (update bundle :laws dissoc no)]
             ["a machine without its rows" [:machines machine :invariants floor]
              (update bundle :machines dissoc machine)]
             ["an invariant without a row" [:machines machine :invariants floor]
              (update-in bundle [:machines machine :invariants] dissoc floor)]
             ["a row no law declares" [:laws :own/invented]
              (assoc-in bundle [:laws :own/invented] {:status :unproven :kind :relation})]
             ["a row of another kind" [:laws drained]
              (assoc-in bundle [:laws drained :kind] :relation)]]]
      (testing label
        (is (contains? (paths edited) path))
        (refused! run edited)))))

(deftest a-row-of-kind-missing-is-not-an-absent-row
  (let [{:keys [bundle spec]} (case-of "own" @#'joint/oracle)
        invented (assoc-in bundle [:laws :own/invented] {:status :unproven :kind :missing})
        missing (update bundle :laws dissoc :own/no)
        absent (update bundle :machines dissoc :own/machine)
        declared-missing-kind (-> spec
                                  (assoc-in [:laws :own/invented]
                                            {:kind :missing :params {:state :own/state}
                                             :assert false-claim :targets #{:sample}}))]
    (testing "a row no law declares is reported whatever kind it carries"
      (is (= [{:path [:laws :own/invented] :claimed :missing :supported nil}]
             (evidence/declaration-mismatches spec invented))))
    (testing "a declared row the bundle lacks names no kind on the claimed side"
      (is (= [{:path [:laws :own/no] :claimed nil :supported :invariant}]
             (evidence/declaration-mismatches spec missing))))
    (testing "a machine the bundle lacks is reported, its rows included"
      (is (= #{[:machines :own/machine :invariants :own/floor]
               [:machines :own/machine :invariants :own/roof]}
             (set (map :path (evidence/declaration-mismatches spec absent))))
          "the machine itself is not a row")
      (is (every? #(nil? (:claimed %)) (evidence/declaration-mismatches spec absent))))
    (testing "a law the spec declares of kind :missing is not satisfied by no row"
      (is (= [{:path [:laws :own/invented] :claimed nil :supported :missing}]
             (evidence/declaration-mismatches declared-missing-kind bundle))))))

(deftest a-row-without-a-kind-is-never-proven
  (let [{:keys [bundle machine yes drained]} (case-of "own" @#'joint/oracle)
        stripped (-> bundle
                     (assoc-in [:certificates drained] (get-in bundle [:certificates yes]))
                     (update-in [:laws drained]
                                (fn [entry]
                                  (-> entry
                                      (dissoc :kind)
                                      (assoc :status :proven :certificate drained)))))
        unproven-without-kind (update-in bundle [:laws yes] dissoc :kind)]
    (testing "a row without a kind is a row the schema admits"
      (is (evidence/valid? stripped)))
    (testing "a liveness law whose row lost its kind is not proven by the bundle"
      (is (= [{:path [:laws drained] :claimed :proven :supported :unproven}]
             (evidence/audit stripped)))
      (is (= :unsupported (evidence/run-verdict stripped))))
    (testing "a law of the honest bundle that lost its kind is not proven either"
      (is (= [{:path [:laws yes] :claimed :proven :supported :unproven}]
             (evidence/audit unproven-without-kind))))
    (testing "a machine row takes its kind from its bucket, not from the entry"
      (is (= [] (evidence/audit (update-in bundle [:machines machine :invariants :own/floor]
                                           dissoc :kind)))))))

;; --- an independent review, tests 1 to 4 -----------------

(defn- twin-spec
  "The counter with a second machine `twin` of its own id and the same
   invariants, liveness law and transition as `machine`."
  [run]
  (let [base (#'joint/counter run @#'joint/true-pair @#'joint/up)
        machine (keyword run "machine")
        twin (keyword run "twin")
        declared (assoc (get-in base [:machines machine]) :liveness [(keyword run "drained")])]
    (-> base
        (assoc-in [:laws (keyword run "yes")] (law run :invariant [:>= n 0] #{:ansatz}))
        (assoc-in [:laws (keyword run "no")] (law run :invariant false-claim #{:ansatz}))
        (assoc-in [:laws (keyword run "drained")] (law run :liveness [:= n 0] #{:recife}))
        (assoc-in [:machines machine] declared)
        (assoc-in [:machines twin] declared))))

(deftest a-machine-row-names-only-obligations-of-its-own-machine
  (let [run (twin-spec "own")
        {:keys [artifact bundle]} (#'joint/pipeline run @#'joint/oracle)
        machine :own/machine
        twin :own/twin]
    (is (= :verified (evidence/run-verdict artifact bundle)))
    (testing "a row of one machine naming the obligations of its twin is refused"
      (let [swapped (assoc-in bundle
                              [:machines machine :invariants :own/floor :obligations]
                              (get-in bundle [:machines twin :invariants :own/floor :obligations]))]
        (is (seq (evidence/audit swapped)))
        (is (= :unsupported (evidence/run-verdict artifact swapped)))
        (is (= :unsupported (evidence/run-verdict swapped)))
        (is (= [[:machines machine :invariants :own/floor]]
               (mapv :path (evidence/declaration-mismatches run swapped))))))))

(deftest a-reserved-law-id-is-refused-that-collides-with-nothing
  (let [n [:get [:var :state] :n]
        reserved (keyword "hive-domain.obligation.usermade" "init")
        spec (assoc-in (twin-spec "own") [:laws reserved]
                       (law "own" :invariant [:>= n 0] #{:sample :ansatz}))]
    (is (= [{:kind :law :subject [:law reserved] :reason :reserved-law-id}]
           (:errors (domain/check spec))))
    (is (false? (:valid? (domain/check spec))))
    (is (empty? (filter #(oid/owned-by? % :inductive :own/machine :own/floor) [reserved]))
        "the id is not one any machine produces, so `check` is the one that refuses it")
    (is (= :reserved-law-id (-> (domain/check spec) :errors first :reason)))))

(defn- a-foreign-result-on-a-machine-slot-stamps-nothing!
  [run backend-of]
  (let [machine (keyword run "machine")
        floor (keyword run "floor")
        spec (spec-of run)
        artifact (domain/compile-domain spec)
        backend (backend-of artifact)
        proved (proof/prove! artifact backend)
        honest (evidence/bundle proved {:module "own"})
        init (first (get-in honest [:machines machine :invariants floor :obligations]))
        yes (get-in proved [:proofs (keyword run "yes")])
        filed (assoc-in proved [:proofs init] yes)
        bundle (evidence/bundle filed {:module "own"})]
    (testing "the plain law's result, filed under the slot of a machine obligation"
      (is (= :proven (:status yes)))
      (is (not (contains? (:certificates bundle) init)) "the foreign result is not indexed")
      (is (= (remove #{init} (get-in honest [:machines machine :invariants floor :obligations]))
             (get-in bundle [:machines machine :invariants floor :obligations]))
          "the row no longer lists the slot the foreign result took")
      (is (= [] (evidence/audit bundle)) "the bundle alone cannot tell: what is listed is proven")
      (is (= :unsupported (evidence/run-verdict artifact bundle)))
      (is (= [[:machines machine :invariants floor]]
             (mapv :path (evidence/declaration-mismatches spec bundle)))))))

(deftest a-foreign-result-takes-no-machine-obligation-slot
  (a-foreign-result-on-a-machine-slot-stamps-nothing! "own" @#'joint/oracle))

(deftest ^:kernel a-kernel-foreign-result-takes-no-machine-obligation-slot
  (with-kernel a-foreign-result-on-a-machine-slot-stamps-nothing!))

(deftest the-rows-of-a-bundle-are-exactly-the-rows-of-its-spec
  (let [run (twin-spec "own")
        {:keys [artifact bundle]} (#'joint/pipeline run @#'joint/oracle)
        machine :own/machine
        paths #(set (map :path (evidence/declaration-mismatches run %)))]
    (is (= #{} (paths bundle)))
    (doseq [[label edited expected]
            [["an extra machine" (assoc-in bundle [:machines :own/extra]
                                           (get-in bundle [:machines machine]))
              #{[:machines :own/extra :invariants :own/floor]
                [:machines :own/extra :invariants :own/roof]
                [:machines :own/extra :liveness :own/drained]}]
             ["an extra invariant"
              (assoc-in bundle [:machines machine :invariants :own/extra]
                        {:status :unproven :kind :invariant})
              #{[:machines machine :invariants :own/extra]}]
             ["an extra liveness row"
              (assoc-in bundle [:machines machine :liveness :own/other]
                        {:status :unproven :kind :liveness})
              #{[:machines machine :liveness :own/other]}]
             ["a missing liveness row"
              (update-in bundle [:machines machine :liveness] dissoc :own/drained)
              #{[:machines machine :liveness :own/drained]}]
             ["a law row of kind :missing"
              (assoc-in bundle [:laws :own/invented] {:status :unproven :kind :missing})
              #{[:laws :own/invented]}]
             ["a law row without a kind"
              (assoc-in bundle [:laws :own/invented] {:status :unproven})
              #{[:laws :own/invented]}]
             ["a machine the bundle lacks"
              (update bundle :machines dissoc machine)
              #{[:machines machine :invariants :own/floor]
                [:machines machine :invariants :own/roof]
                [:machines machine :liveness :own/drained]}]]]
      (testing label
        (is (= expected (paths edited)))
        (is (= :unsupported (evidence/run-verdict artifact edited)))))))
