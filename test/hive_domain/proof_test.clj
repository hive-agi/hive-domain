(ns hive-domain.proof-test
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.examples.bazaar :as bazaar]
            [hive-domain.proof :as proof]
            [clojure.string :as str]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def provable-law
  "The one bazaar law the kernel proves."
  :bazaar/nonnegative-balance)

(def unsupported-law :bazaar/payment-conserved)

(def refused-by-type
  "Declared ready to lower, refused by the lowering once the schema is known:
   ordering on the encoded enum `:bazaar.parcela/status`."
  [:<= [:get [:var :output] :bazaar.parcela/status] 1])

(def compiled
  "bazaar with `unsupported-law` replaced by `refused-by-type`, so one law is
   proven and one is refused by the lowering."
  (delay (domain/compile-domain
          (assoc-in bazaar/spec [:laws unsupported-law :assert] refused-by-type))))

(defn- backend
  "A stub prover: `prove` answers with `certificate` (a map, or a fn of the
   lowered theorem), `verify` with `verdict`."
  [certificate verdict]
  {:prove (if (fn? certificate) certificate (fn [_] certificate))
   :verify (when (some? verdict) (fn [_] verdict))})

(defn- statement-of
  "A genuine-looking certificate: it names the very theorem it was handed."
  [lowered]
  (assoc (select-keys lowered [:theorem :params :prop :tactics])
         :status :proven))

(deftest obligations-come-from-the-laws-that-declared-them
  (let [declared (proof/obligations @compiled)]
    (is (seq declared))
    (let [one (get declared provable-law)]
      (is (= :ready-to-lower (:status one)))
      (is (= provable-law (:law one)))
      (is (some? (:expression one)))
      (testing "the law's typed parameters travel with it as binders"
        (is (map? (:binders one)))))))

(deftest a-kernel-verified-certificate-is-proven
  (let [result (proof/prove! @compiled (backend statement-of true))
        proof* (get-in result [:proofs provable-law])]
    (is (= :proven (:status proof*)))
    (is (true? (:verified? proof*)))
    (is (= 'bazaar_nonnegative_balance (get-in proof* [:certificate :theorem])))
    (testing "and only then does it reach the assurance report"
      (is (= [provable-law] (get-in result [:report :assurance :proven])))
      (is (= [unsupported-law]
             (get-in result [:report :assurance :proof-obligations]))))))

(deftest the-backend-receives-the-lowered-theorem-not-the-raw-ast
  (let [seen (atom nil)]
    (proof/attempt (backend (fn [lowered] (reset! seen lowered) {:status :error}) true)
                   (get (proof/obligations @compiled) provable-law))
    (is (= :lowered (:status @seen)))
    (is (= '(=> (>= Int state_bazaar_parcela_due_cents 0)
                (=> (<= Int state_bazaar_parcela_due_cents 1000000000000)
                    (=> (>= Int state_bazaar_parcela_paid_cents 0)
                        (=> (<= Int state_bazaar_parcela_paid_cents 1000000000000)
                            (>= Int (- state_bazaar_parcela_due_cents
                                       state_bazaar_parcela_paid_cents)
                                0)))))
           (:prop @seen)))
    (is (= '[(intro h0) (intro h1) (intro h2) (intro h3) (omega)] (:tactics @seen)))
    (is (nil? (:expression @seen)))))

(deftest a-forged-certificate-is-rejected-not-believed
  (testing "the backend claims the theorem but its kernel refuses it"
    (let [result (proof/prove! @compiled (backend statement-of false))]
      (is (= :rejected (get-in result [:proofs provable-law :status])))
      (is (= :kernel-verification-failed
             (get-in result [:proofs provable-law :reason])))
      (is (false? (get-in result [:proofs provable-law :verified?])))
      (is (empty? (get-in result [:report :assurance :proven])))
      (is (= [provable-law] (get-in result [:report :assurance :rejected])))
      (testing "and every obligation stays open"
        (is (= (sort [provable-law unsupported-law])
               (get-in result [:report :assurance :proof-obligations]))))))
  (testing "a truthy-but-not-true verdict is not a verification"
    (let [result (proof/prove! @compiled (backend statement-of {:looks :fine}))]
      (is (= :rejected (get-in result [:proofs provable-law :status])))
      (is (empty? (get-in result [:report :assurance :proven])))))
  (testing "a verifier that throws has verified nothing"
    (let [result (proof/prove! @compiled
                               {:prove statement-of
                                :verify (fn [_] (throw (ex-info "kernel died" {})))})]
      (is (= :kernel-verification-failed
             (get-in result [:proofs provable-law :reason])))
      (is (empty? (get-in result [:report :assurance :proven])))))
  (testing "a backend with no verifier at all cannot prove anything"
    (let [result (proof/prove! @compiled (backend statement-of nil))]
      (is (= :no-verifier (get-in result [:proofs provable-law :reason])))
      (is (empty? (get-in result [:report :assurance :proven]))))))

(deftest a-genuine-certificate-for-another-statement-is-rejected
  (testing "a kernel-valid certificate that proves some OTHER theorem"
    (let [other {:status :proven
                 :theorem 'some_other_theorem
                 :prop '(= Int 1 1)}
          result (proof/prove! @compiled (backend other true))]
      (is (= :certificate-statement-mismatch
             (get-in result [:proofs provable-law :reason])))
      (is (empty? (get-in result [:report :assurance :proven])))))
  (testing "a certificate naming the right theorem but a weaker proposition"
    (let [weaker (fn [lowered] (assoc (statement-of lowered) :prop '(= Int 0 0)))
          result (proof/prove! @compiled (backend weaker true))]
      (is (= :rejected (get-in result [:proofs provable-law :status])))
      (is (empty? (get-in result [:report :assurance :proven])))))
  (testing "a certificate that names no theorem at all"
    (let [result (proof/prove! @compiled (backend {:status :proven} true))]
      (is (= :certificate-statement-mismatch
             (get-in result [:proofs provable-law :reason]))))))

(deftest a-counterexample-refutes-rather-than-proves
  (let [result (proof/prove!
                @compiled
                (backend {:status :refuted
                          :counterexample {:input {:cents -1}}}
                         true))]
    (is (= :refuted (get-in result [:proofs provable-law :status])))
    (is (= {:input {:cents -1}}
           (get-in result [:proofs provable-law :counterexample])))
    (is (empty? (get-in result [:report :assurance :proven])))
    (is (= [provable-law] (get-in result [:report :assurance :refuted])))))

(deftest an-unsupported-obligation-keeps-the-reason-it-was-refused-for
  (let [eight [:<= [:min 1 2 3 4 5 6 7 8] 9]
        compiled (domain/compile-domain
                  (assoc-in bazaar/spec [:laws unsupported-law :assert] eight))
        obligation (get (proof/obligations compiled) unsupported-law)
        result (proof/prove! compiled (backend statement-of true))
        refused (get-in result [:proofs unsupported-law])]
    (is (= :unsupported (:status obligation)))
    (is (= {:reason :too-many-cases :conditional-terms 7 :limit 6}
           (:refusal obligation)))
    (testing "the proof result still says outside the subset, and why"
      (is (= :unsupported (:status refused)))
      (is (= :outside-the-ansatz-subset (:reason refused)))
      (is (= :too-many-cases (get-in refused [:refusal :reason]))))))

(deftest an-unsupported-obligation-is-never-attempted
  (testing "declared outside the subset"
    (let [attempted (atom false)
          result (proof/attempt {:prove (fn [_] (reset! attempted true)
                                          {:status :proven})
                                 :verify (fn [_] true)}
                                {:law :some/law
                                 :status :unsupported
                                 :operators #{:get}})]
      (is (= :unsupported (:status result)))
      (is (= :outside-the-ansatz-subset (:reason result)))
      (is (false? @attempted))))
  (testing "declared ready, but the lowering refuses it"
    (let [attempted (atom false)
          result (proof/prove! @compiled
                               {:prove (fn [_] (reset! attempted true) {:status :proven})
                                :verify (fn [_] true)})
          refused (get-in result [:proofs unsupported-law])]
      (is (= :unsupported (:status refused)))
      (is (= :lowering-refused (:reason refused)))
      (is (= :encoded-path-outside-equality (get-in refused [:refusal :reason])))
      (is (= [unsupported-law]
             (get-in result [:report :assurance :unsupported-proofs])))
      (testing "the prover only ever saw the law that lowered"
        (is (true? @attempted))))
    (let [seen (atom [])]
      (proof/prove! @compiled {:prove (fn [lowered] (swap! seen conj (:law lowered))
                                        {:status :error})
                               :verify (fn [_] true)})
      (is (= [provable-law] @seen)))))

(deftest a-lowering-that-throws-is-a-refusal-not-an-escape
  (let [attempted (atom false)
        result (proof/attempt {:prove (fn [_] (reset! attempted true) {:status :proven})
                               :verify (fn [_] true)}
                              ;; a law id that is not a keyword makes the theorem name throw
                              {:law "not-a-keyword"
                               :status :ready-to-lower
                               :expression [:= [:var :x] 1]})]
    (is (= :unsupported (:status result)))
    (is (= :lowering-refused (:reason result)))
    (is (= :lowering-failed (get-in result [:refusal :reason])))
    (is (false? @attempted))))

(deftest a-prover-that-throws-is-an-error-not-a-proof
  (let [result (proof/prove!
                @compiled
                {:prove (fn [_] (throw (ex-info "kernel died" {})))
                 :verify (fn [_] true)})]
    (is (= :error (get-in result [:proofs provable-law :status])))
    (is (= "kernel died" (get-in result [:proofs provable-law :error])))
    (is (empty? (get-in result [:report :assurance :proven])))))

(deftest an-unrecognized-certificate-shape-is-rejected
  (let [result (proof/prove! @compiled (backend {:status :maybe} true))]
    (is (= :rejected (get-in result [:proofs provable-law :status])))
    (is (= :unrecognized-certificate (get-in result [:proofs provable-law :reason])))
    (is (empty? (get-in result [:report :assurance :proven])))))

(deftest a-kernel-error-is-an-error-never-a-refusal
  ;; Distinguish :error from :refused. A verifier
  ;; that runs out of heap is an :error named :kernel-error (never :rejected,
  ;; never a refusal of the proof); a prover answering a budget message is an
  ;; :error named :solver-budget; a prover that refuses is a :rejected proof.
  (testing "a verifier that exhausts the heap is an error, named"
    (let [result (proof/prove! @compiled
                               {:prove statement-of
                                :verify (fn [_] (throw (OutOfMemoryError. "Java heap space")))})]
      (is (= :error (get-in result [:proofs provable-law :status])))
      (is (= :kernel-error (get-in result [:proofs provable-law :reason])))
      (is (= :out-of-memory (get-in result [:proofs provable-law :cause])))
      (is (= "JVM heap" (get-in result [:proofs provable-law :resource])))
      (is (re-find #"-Xmx" (get-in result [:proofs provable-law :limit])))
      (is (re-find #"raise" (get-in result [:proofs provable-law :raise])))
      (is (empty? (get-in result [:report :assurance :proven])))
      (is (empty? (get-in result [:report :assurance :rejected]))
          "an error is never a rejected proof")))
  (testing "a verifier that hits a timeout is an error named :timeout"
    (let [result (proof/prove! @compiled
                               {:prove statement-of
                                :verify (fn [_] (throw (java.util.concurrent.TimeoutException.
                                                        "timed out after 30000 ms")))})]
      (is (= :error (get-in result [:proofs provable-law :status])))
      (is (= :timeout (get-in result [:proofs provable-law :reason])))
      (is (= "wall-clock time" (get-in result [:proofs provable-law :resource])))))
  (testing "a prover answering a budget message is an error, not a refusal"
    (let [result (proof/prove! @compiled
                               (proof/ansatz-backend
                                {:prover (fn [_ _ _ _]
                                           "Tactic error: omega work budget exhausted (1000000)")
                                 :persist (fn [_] nil)
                                 :verify-artifact (fn [& _] true)}))]
      (is (= :error (get-in result [:proofs provable-law :status])))
      (is (= :solver-budget (get-in result [:proofs provable-law :reason])))
      (is (empty? (get-in result [:report :assurance :rejected])))))
  (testing "the artifact gate's named resource refusal, passed through by
            ansatz-backend, is an error, never a rejection (review hd1216)"
    (let [exhausted {:reason :artifact-resource-exhausted :cause :out-of-memory
                     :failure :kernel-error :resource "JVM heap"
                     :limit "-Xmx 2048 MiB" :raise "raise -Xmx" :message "out-of-memory"}
          result (proof/prove! @compiled
                               (proof/ansatz-backend
                                {:prover (fn [_ _ _ _] nil)
                                 :persist (fn [_] "sha256:00")
                                 :verify-artifact (fn [& _] exhausted)}))]
      (is (= :error (get-in result [:proofs provable-law :status])))
      (is (= :kernel-error (get-in result [:proofs provable-law :reason])))
      (is (= :out-of-memory (get-in result [:proofs provable-law :cause])))
      (is (empty? (get-in result [:report :assurance :rejected])))))
  (testing "an honest refusal stays a rejection with its reason"
    (let [result (proof/prove! @compiled (backend statement-of false))]
      (is (= :rejected (get-in result [:proofs provable-law :status])))
      (is (= :kernel-verification-failed
             (get-in result [:proofs provable-law :reason])))
      (is (= [provable-law] (get-in result [:report :assurance :rejected]))))))

;; -----------------------------------------------------------------------------
;; The hive-ansatz adapter: ports as plain functions, a fake kernel behind them.
;; -----------------------------------------------------------------------------

(defn- fake-kernel
  "A kernel double: `accepts?` decides the proof, `store` is the artifact store
   (address -> theorem) a re-verification reads back."
  [{:keys [accepts? persists? store]}]
  {:prover (fn [_theorem _params _prop _tactics]
             (when-not accepts? "omega failed"))
   :persist (fn [{:keys [theorem params prop]}]
              (when persists?
                (let [address (str "sha256:" (apply str (repeat 64 "a")))]
                  (swap! store assoc address {:theorem theorem :type [params prop]})
                  address)))
   :verify-artifact (fn [address theorem params prop]
                      (let [{stored :theorem type :type} (get @store address)]
                        (cond (not= theorem stored) false
                              (not= [params prop] type) :artifact-statement-mismatch
                              :else true)))})

(deftest the-ansatz-backend-proves-only-what-a-stored-artifact-re-verifies
  (let [store (atom {})
        backend* (proof/ansatz-backend
                  (fake-kernel {:accepts? true :persists? true :store store}))
        result (proof/prove! @compiled backend*)
        certificate (get-in result [:proofs provable-law :certificate])]
    (is (= [provable-law] (get-in result [:report :assurance :proven])))
    (testing "the certificate is hive-ansatz's ArtifactRef plus its statement"
      (is (= provable-law (:law-id certificate)))
      (is (= :ansatz (:prover certificate)))
      (is (str/starts-with? (:artifact certificate) "sha256:"))
      (is (= (+ 7 64) (count (:artifact certificate))))
      (is (contains? @store (:artifact certificate)))
      (is (= 'bazaar_nonnegative_balance (:theorem certificate)))
      (is (= '[(intro h0) (intro h1) (intro h2) (intro h3) (omega)] (:tactics certificate))))
    (testing "the unsupported law was never sent to the kernel"
      (is (= unsupported-law
             (first (get-in result [:report :assurance :unsupported-proofs])))))))

(deftest one-artifact-cited-for-another-statement-is-refused
  (let [store (atom {})
        backend* (proof/ansatz-backend
                  (fake-kernel {:accepts? true :persists? true :store store}))
        certificate (get-in (proof/prove! @compiled backend*)
                            [:proofs provable-law :certificate])
        other (assoc certificate :prop '(>= Int state_bazaar_parcela_due_cents 0))
        elsewhere (str "sha256:" (apply str (repeat 64 "c")))]
    (testing "the certificate whose :prop the artifact stores verifies"
      (is (true? ((:verify backend*) certificate))))
    (testing "a second certificate citing the same artifact with another :prop does not"
      (is (= (:artifact certificate) (:artifact other)))
      (is (= :artifact-statement-mismatch ((:verify backend*) other))))
    (testing "attempt refuses it with that named reason, never a throw"
      (let [result (proof/attempt {:prove (fn [lowered]
                                            (assoc other :params (:params lowered)
                                                   :prop (:prop lowered)))
                                   ;; the artifact cites a statement the lowering does not
                                   :verify (fn [c] ((:verify backend*) (assoc c :prop (:prop other))))}
                                  (get (proof/obligations @compiled) provable-law))]
        (is (= :rejected (:status result)))
        (is (= :artifact-statement-mismatch (:reason result)))))
    (testing "an edited address and a certificate with no artifact are refused"
      (is (false? ((:verify backend*) (assoc certificate :artifact elsewhere))))
      (is (= :artifact-missing ((:verify backend*) (dissoc certificate :artifact)))))))

(deftest a-certificate-with-other-params-than-the-lowering-is-not-bound
  (let [obligation (get (proof/obligations @compiled) provable-law)
        lowered (#'proof/lowering obligation)
        extra (into (vec (:params lowered)) '[zz :- Int])
        address (str "sha256:" (apply str (repeat 64 "d")))
        ;; the artifact states exactly the certificate's own (wider) params
        store (atom {address {:theorem (:theorem lowered) :type [extra (:prop lowered)]}})
        backend* (proof/ansatz-backend
                  (assoc (fake-kernel {:accepts? true :persists? true :store store})
                         :persist (fn [_] address)))
        wider (fn [l] (assoc (statement-of l) :params extra :artifact address
                             :law-id provable-law :prover :ansatz))
        certificate (wider lowered)]
    (testing "the artifact does verify the certificate it was made for"
      (is (true? ((:verify backend*) certificate))))
    (testing "attempt does not stamp it proven"
      (let [result (proof/attempt {:prove wider :verify (:verify backend*)} obligation)]
        (is (not= :proven (:status result)))
        (is (= :certificate-statement-mismatch (:reason result)))))
    (testing "reverify does not call it valid"
      (is (= {provable-law :stale}
             (proof/reverify @compiled backend* {provable-law certificate}))))))

(deftest a-kernel-rejection-is-a-refusal-not-an-error
  ;; A prover's rejection message is a
  ;; REFUSAL of the proof (:rejected, reason :kernel-refused); only a
  ;; resource stop (heap, budget, timeout) is an :error.
  (let [result (proof/prove! @compiled
                             (proof/ansatz-backend
                              (fake-kernel {:accepts? false :persists? true
                                            :store (atom {})})))]
    (is (= :rejected (get-in result [:proofs provable-law :status])))
    (is (= :kernel-refused (get-in result [:proofs provable-law :reason])))
    (is (= "omega failed"
           (get-in result [:proofs provable-law :certificate :error])))
    (is (empty? (get-in result [:report :assurance :proven])))))

(deftest the-ansatz-backend-forged-artifacts-are-rejected
  (testing "the store holds a different theorem under the address"
    (let [store (atom {})
          kernel (fake-kernel {:accepts? true :persists? true :store store})
          forged (assoc kernel :persist
                        (fn [_]
                          (let [address (str "sha256:" (apply str (repeat 64 "b")))]
                            (swap! store assoc address {:theorem 'something_else})
                            address)))
          result (proof/prove! @compiled (proof/ansatz-backend forged))]
      (is (= :kernel-verification-failed
             (get-in result [:proofs provable-law :reason])))
      (is (empty? (get-in result [:report :assurance :proven])))))
  (testing "an accepted proof that stored nothing is an error, not a proof"
    (let [result (proof/prove! @compiled
                               (proof/ansatz-backend
                                (fake-kernel {:accepts? true :persists? false
                                              :store (atom {})})))]
      (is (= :error (get-in result [:proofs provable-law :status])))
      (is (empty? (get-in result [:report :assurance :proven]))))))

;; -----------------------------------------------------------------------------
;; Certificate persistence: only verified proofs are indexed, and a stored
;; certificate is re-checked, never trusted.
;; -----------------------------------------------------------------------------

(defn- temp-index-path []
  (str (java.nio.file.Files/createTempDirectory
        "hive-domain-proof" (make-array java.nio.file.attribute.FileAttribute 0))
       "/certificates.edn"))

(deftest only-verified-proofs-enter-the-certificate-index
  (let [good (proof/prove! @compiled (backend statement-of true))
        forged (proof/prove! @compiled (backend statement-of false))
        refuted (proof/prove! @compiled (backend {:status :refuted} true))]
    (is (= [provable-law] (keys (proof/certificate-index good))))
    (is (empty? (proof/certificate-index forged)))
    (is (empty? (proof/certificate-index refuted)))))

(deftest a-stored-certificate-round-trips-and-is-reverified
  (let [store (atom {})
        backend* (proof/ansatz-backend
                  (fake-kernel {:accepts? true :persists? true :store store}))
        index (proof/certificate-index (proof/prove! @compiled backend*))
        path (temp-index-path)]
    (is (= path (proof/write-index! path index)))
    (let [loaded (proof/read-index path)]
      (is (= index loaded))
      (testing "the same kernel still verifies it"
        (is (= {provable-law :valid} (proof/reverify @compiled backend* loaded))))
      (testing "a kernel that lost the artifact makes it invalid"
        (let [amnesiac (proof/ansatz-backend
                        (fake-kernel {:accepts? true :persists? true
                                      :store (atom {})}))]
          (is (= {provable-law :invalid}
                 (proof/reverify @compiled amnesiac loaded)))))
      (testing "a certificate for a law that no longer exists is stale"
        (is (= {:gone/law :stale}
               (proof/reverify @compiled backend*
                               {:gone/law (get loaded provable-law)}))))
      (testing "a certificate whose statement drifted from the law is stale"
        (is (= {provable-law :stale}
               (proof/reverify @compiled backend*
                               {provable-law (assoc (get loaded provable-law)
                                                    :prop '(= Int 1 1))})))))))

(deftest a-missing-index-reads-as-empty
  (is (= {} (proof/read-index (str (temp-index-path) ".absent")))))
