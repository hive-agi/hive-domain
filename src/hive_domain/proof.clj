(ns hive-domain.proof
  "Discharge a domain's proof obligations through an injected backend.

   A certificate is admitted to `:proven` ONLY after the backend's kernel
   re-verifies it. A backend that asserts a theorem it cannot check, or that
   offers no verifier at all, is rejected rather than believed."
  (:require [hive-domain.lower.ansatz :as ansatz]
            [hive-domain.resource :as resource]
            [clojure.edn :as edn]
            [hive-domain.induction :as induction]
            [hive-domain.lower.obligation-id :as oid]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn obligation
  "The proof obligation `compiled-law` carries, or nil when it carries none.

   `:binders` are the law's typed parameters; `:expression` is the portable AST
   a backend lowers into its own term language."
  [compiled-law]
  (when-let [{:keys [status operators] :as ansatz} (:ansatz compiled-law)]
    (cond-> {:law (:id compiled-law)
             :kind (:kind compiled-law)
             :status status
             :binders (:params compiled-law)
             :bounds (:bounds ansatz)
             :operators operators
             :expression (:obligation ansatz)}
      (seq (:encodings ansatz)) (assoc :encodings (:encodings ansatz))
      (:refusal ansatz) (assoc :refusal (:refusal ansatz)))))

(defn obligations
  "Every proof obligation in a compiled artifact, by law id."
  [artifact]
  (into {}
        (keep (fn [[id law]]
                (when-let [declared (obligation law)] [id declared])))
        (:laws artifact)))

(defn machine-obligations
  "Every inductive obligation in a compiled artifact, by obligation id: for
   each invariant of a machine with declared transitions, the initial state and
   one step per transition and input."
  [artifact]
  (oid/distinct-index (sorted-map)
                      (mapcat (fn [[_ machine]] (get-in machine [:ansatz :obligations]))
                              (:machines artifact))))

(defn- every-obligation
  "The laws' and the machines' obligations by id. Throws when two have one id,
   and when a machine's has the id of any law, one without an obligation
   included: a result under that id would be read as the law's."
  [artifact]
  (let [generated (machine-obligations artifact)
        laws (into {} (map (fn [[id law]] [id {:law id :kind (:kind law)}])) (:laws artifact))]
    (oid/distinct-index laws generated)
    (into (obligations artifact) generated)))

(defn- rejected
  "The result of an obligation the kernel refused, or whose certificate does
   not discharge it. Carries a TOP-LEVEL `:error`: the
   prover's own rejection message when it gave one, which stays on the
   certificate as well, else the named reason as text. A caller that reads
   `:error` never loses the words that said what failed."
  [obligation reason certificate]
  {:law (:law obligation)
   :status :rejected
   :reason reason
   :certificate certificate
   :verified? false
   :error (str (or (:error certificate) (name reason)))})

(defn- lowering
  "`obligation` lowered into `prove-theorem` arguments, or a refusal map.

   Only an obligation declared `:ready-to-lower` is lowered at all; a lowering
   that throws is a refusal, never an escape."
  [obligation]
  (if (not= :ready-to-lower (:status obligation))
    ;; An obligation refused where it was stated keeps the reason it was given.
    (merge {:reason :outside-the-ansatz-subset}
           (select-keys obligation [:reason :part :paths :law-kind :value :members
                                    :refusal])
           {:status :unsupported})
    (try (ansatz/lower obligation)
         (catch Throwable error
           {:status :unsupported
            :reason :lowering-failed
            :error (ex-message error)}))))

(defn- unsupported
  [obligation refusal]
  (cond-> {:law (:law obligation)
           :status :unsupported
           :reason :outside-the-ansatz-subset
           :operators (:operators obligation)}
    (:refusal refusal) (assoc :refusal (:refusal refusal))
    (not= :outside-the-ansatz-subset (:reason refusal))
    (assoc :reason :lowering-refused
           :refusal (dissoc refusal :status :law))))

(defn- states-the-lowered-theorem?
  "True when `certificate` names exactly the theorem, the parameters and the
   proposition `lowered` asked for. A certificate that names neither is not
   bound to this law; one with other `:params`, even an extra unused binder,
   states another theorem."
  [lowered certificate]
  (and (some? (:theorem certificate))
       (= (:theorem lowered) (:theorem certificate))
       (= (:params lowered) (:params certificate))
       (= (:prop lowered) (:prop certificate))))

(defn- kernel-verdict
  "What `verify` answers for `certificate`; a verifier that throws has not
   verified anything. `{::resource failure}` when the check ran out of a
   resource (heap, stack, budget, time): the kernel did not judge the
   certificate, so it is an error and never a refusal of the proof."
  [verify certificate]
  (try (let [verdict (verify certificate)]
         ;; `tools/artifact-verdict`'s named resource refusal, which
         ;; `ansatz-backend` passes through: the kernel reached no verdict
         (if (and (map? verdict) (= :artifact-resource-exhausted (:reason verdict)))
           {::resource verdict}
           verdict))
       (catch Throwable t
         (if-let [failure (resource/classify t)]
           {::resource failure}
           false))))

(defn- refusal-reason
  "The reason a verdict other than `true` refuses a certificate: the named
   reason a verifier answered (an artifact check names what failed), else
   `:kernel-verification-failed`."
  [verdict]
  (if (keyword? verdict) verdict :kernel-verification-failed))

(defn- error-outcome
  "The result of an obligation whose check gave no verdict: `:status :error`,
   never `:rejected` and never a refutation. `failure` is the named resource
   failure when the check ran out of one (heap, stack, budget, time), nil
   otherwise; `message` the throw's or the prover's own message. Carries the
   closed-set `:reason` (`:kernel-error`, `:solver-budget`, `:timeout`) and,
   for a resource failure, the cause, the limit hit and what to raise."
  [obligation failure message]
  (cond-> {:law (:law obligation)
           :status :error
           :error (or (:message failure) message)
           :reason (if failure (resource/reason-of failure) :kernel-error)}
    failure (merge (select-keys failure [:cause :resource :limit :raise]))))

(defn- certificate-failure
  "The named resource failure an `:error` certificate carries: the one the
   prover's outcome attached as data (`::resource`), else the one its message
   names in the prover's own phrasing; nil when it names none."
  [certificate]
  (or (::resource certificate)
      (resource/classify-message (:error certificate))))

(defn- verified-outcome
  "The rule `attempt` applies to a `:proven` certificate: `:proven` only when it
   states the lowered theorem and `verify` answers exactly `true`; `:rejected`
   with the named reason when the verifier refuses it; `:error` when the
   verifier ran out of a resource and reached no verdict."
  [obligation lowered certificate verify]
  (cond
    (not (states-the-lowered-theorem? lowered certificate))
    (rejected obligation :certificate-statement-mismatch certificate)

    (nil? verify) (rejected obligation :no-verifier certificate)

    :else
    (let [verdict (kernel-verdict verify certificate)]
      (cond
        (true? verdict)
        {:law (:law obligation)
         :status :proven
         :certificate certificate
         :verified? true}

        (and (map? verdict) (::resource verdict))
        (error-outcome obligation (::resource verdict) nil)

        :else (rejected obligation (refusal-reason verdict) certificate)))))

(defn attempt
  "Run one obligation through `backend` and rule on what comes back.

   `backend` is `{:prove f :verify g}`. The obligation is lowered first and `f`
   receives the LOWERED theorem (`:theorem :params :prop :tactics`), never the
   raw AST; an obligation the lowering refuses is `:unsupported` and `f` is
   never called. Only a certificate whose `:status` is `:proven`, that names the
   theorem and proposition that were lowered, AND for which `g` returns exactly
   `true` is admitted.

   A RESOURCE stop is never a refusal of the proof: a prover or a verifier
   that runs out of heap, stack, solver budget or wall-clock time answers
   `:status :error`, with `:reason` one of `:kernel-error`, `:solver-budget`
   or `:timeout` and, for a named resource failure, the `:cause`, the
   `:resource`, the `:limit` hit and what to `:raise` (see
   `hive-domain.resource`). A certificate the kernel refused is
   `:status :rejected` with its reason and keeps the prover's own message as a
   top-level `:error`. Both stay not-proven."
  [{:keys [prove verify]} obligation]
  (let [lowered (lowering obligation)]
    (if (not= :lowered (:status lowered))
      (unsupported obligation lowered)
      (let [{::keys [raised] :as certificate}
            (try (prove lowered)
                 (catch Throwable error {::raised error}))]
        (if raised
          (error-outcome obligation (resource/classify raised) (ex-message raised))
          (case (:status certificate)
            :proven (verified-outcome obligation lowered certificate verify)
            :refused (rejected obligation (if (keyword? (:reason certificate))
                                            (:reason certificate)
                                            :kernel-refused)
                             certificate)
            :refuted {:law (:law obligation)
                      :status :refuted
                      :counterexample (:counterexample certificate)}
            :error (error-outcome obligation (certificate-failure certificate)
                                  (:error certificate))
            (rejected obligation :unrecognized-certificate certificate)))))))

(def ^:private inductive-keys
  "What an inductive obligation's result keeps of the obligation it answers."
  [:machine :invariant :kind :transition :input :assumes])

(defn- discharged
  "`result` under the subject of the inductive obligation `declared`, its
   certificate recording what the obligation assumed; a law's result as is."
  [{:keys [machine assumes] :as declared} result]
  (cond-> result
    machine (->> (merge (select-keys declared inductive-keys)))
    (and assumes (:certificate result)) (assoc-in [:certificate :assumes] assumes)))

(defn discharge
  "Attempt every obligation in `artifact` through `backend`, by obligation id:
   a law id, or the id of one inductive obligation of a machine invariant. The
   result of an inductive obligation also names its `:machine`, `:invariant`,
   `:kind`, the invariants it `:assumes` and, for a step, its `:transition`
   and `:input`; its certificate records `:assumes` too, so stored evidence
   says what each proof rests on.

   With `keep?`, only the obligations for which `(keep? id obligation)` is
   true are attempted; the others never reach `backend`."
  ([artifact backend]
   (discharge artifact backend (constantly true)))
  ([artifact backend keep?]
   (into {}
         (comp (filter (fn [[id declared]] (keep? id declared)))
               (map (fn [[id declared]]
                      [id (discharged declared (attempt backend declared))])))
         (every-obligation artifact))))

(defn- laws-with-status
  [results status]
  (->> results vals (filter #(= status (:status %))) (map :law) sort vec))

(defn- failing-obligations
  [found]
  (->> found
       (remove #(= :proven (:status %)))
       (sort-by (comp str :law))
       (mapv #(select-keys % [:law :kind :transition :input :status :reason]))))

(defn- machine-report
  "Invariant id -> report, from `found`, the results of one machine by
   invariant."
  [found]
  (let [claims (update-vals found (fn [results]
                                    {:proven? (empty? (failing-obligations results))
                                     :assumes (induction/assumed (map :assumes results))}))
        established (induction/established claims)]
    (into {}
          (map (fn [[invariant results]]
                 (let [failing (failing-obligations results)
                       open (induction/unproven-assumptions claims invariant)]
                   [invariant
                    (cond-> {:status (if (established invariant) :proven :open)
                             :obligations (count results)}
                      (seq failing) (assoc :failing failing)
                      (and (empty? failing) (seq open)) (assoc :assumes-unproven open))])))
          found)))

(defn inductive-report
  "Machine id -> invariant id -> whether `results` prove the invariant
   inductive. An invariant is `:proven` only when its initial obligation and
   every step are, and every invariant those steps assume is `:proven` in the
   same report (`hive-domain.induction/established`). Otherwise it is `:open`:
   `:failing` lists each obligation that is not proven, with the transition and
   input of a step; when every one is, `:assumes-unproven` names the assumed
   invariants that are not. This is a claim about every reachable state of the
   declared transitions and says nothing of liveness."
  [results]
  (into (sorted-map)
        (map (fn [[machine found]]
               [machine (machine-report (group-by :invariant found))]))
        (->> results vals (filter :machine) (group-by :machine))))

(defn assurance
  "`artifact`'s assurance report recomputed from `results`.

   `:proven` carries only kernel-verified laws; everything a backend claimed but
   could not discharge stays in an open bucket. The law buckets hold laws
   alone. When a machine has inductive obligations, `:inductive` is their
   `inductive-report`."
  [artifact all-results]
  (let [results (into {} (remove (comp :machine val)) all-results)
        inductive (inductive-report all-results)]
    (cond-> (merge (get-in artifact [:report :assurance])
                   {:proven (laws-with-status results :proven)
                    :refuted (laws-with-status results :refuted)
                    :rejected (laws-with-status results :rejected)
                    :unsupported-proofs (laws-with-status results :unsupported)
                    :proof-obligations (->> results
                                            vals
                                            (remove #(= :proven (:status %)))
                                            (map :law)
                                            sort
                                            vec)})
      (seq inductive) (assoc :inductive inductive))))

(defn prove!
  "Discharge `artifact`'s obligations and return it with `:proofs` attached and
   its assurance report recomputed."
  [artifact backend]
  (let [results (discharge artifact backend)]
    (-> artifact
        (assoc :proofs results)
        (assoc-in [:report :assurance] (assurance artifact results)))))

(defn certificate-index
  "The persistable certificate index of `artifact`'s proofs: obligation id ->
   the certificate, for kernel-VERIFIED proofs only, each under the obligation
   its result names as `:law`. Refuted, rejected, errored and unsupported
   results never enter the index."
  [artifact]
  (into (sorted-map)
        (keep (fn [[id {:keys [law status verified? certificate]}]]
                (when (and (= id law) (= :proven status) (true? verified?))
                  [id certificate])))
        (:proofs artifact)))

(defn write-index!
  "Persist `index` (see `certificate-index`) as EDN at `path`. Returns `path`."
  [path index]
  (let [file (java.io.File. ^String path)]
    (some-> (.getParentFile file) .mkdirs)
    (spit file (pr-str (into (sorted-map) index)))
    path))

(defn read-index
  "The certificate index stored at `path`, or {} when there is none."
  [path]
  (let [file (java.io.File. ^String path)]
    (if (.exists file)
      (edn/read-string (slurp file))
      {})))

(defn states-obligation?
  "True when `certificate` states exactly the theorem `obligation` lowers to
   today and records exactly the invariants that theorem assumes. The kernel is
   not asked."
  [obligation certificate]
  (let [lowered (some-> obligation lowering)]
    (and (= :lowered (:status lowered))
         (states-the-lowered-theorem? lowered certificate)
         (= (:assumes obligation) (:assumes certificate)))))

(defn reverify
  "Re-check every certificate of a stored `index` against `backend`'s kernel
   and `artifact`'s CURRENT obligations. A certificate is `:valid` only when
   the law is still an obligation, it still states the theorem lowering
   produces today and records the invariants that theorem assumes
   (`states-obligation?`), and the kernel verifies it; otherwise it is `:stale`
   (the law changed or vanished, or the record of its assumptions is missing
   or differs) or `:invalid` (the kernel refused it)."
  [artifact backend index]
  (let [declared (every-obligation artifact)
        verify (:verify backend)]
    (into (sorted-map)
          (map (fn [[id certificate]]
                 [id (cond
                       (not (states-obligation? (get declared id) certificate)) :stale
                       (nil? verify) :invalid
                       (true? (kernel-verdict verify certificate)) :valid
                       :else :invalid)]))
          index)))

(defn- prover-outcome
  "The `:prove` result of a prover's rejection `message`: an `:error` carrying
   the named resource failure the message reports (`:cause`, `:resource`,
   `:limit`, `:raise`, under `::resource`), else a `:refused` proof with reason
   `:kernel-refused`. The failure travels as data: `attempt` never re-reads the
   rebuilt message to find it again."
  [message]
  (let [message (str message)]
    (if-let [failure (resource/classify-message message)]
      {:status :error :error message ::resource failure}
      {:status :refused :error message :reason :kernel-refused})))

(defn ansatz-backend
  "A `{:prove :verify}` backend over the ports of hive-ansatz.

   hive-ansatz is not on this classpath; each port is a plain function so the
   caller binds the live ones (`prover` is an `IProver`, the codec and store
   are hive-ansatz's):

     :prover          (fn [theorem params prop tactics]) -> nil when the
                      kernel accepts the proof, else the rejection message.
                      Exactly `hive-ansatz.ports/prove!` on an IProver.
     :persist         (fn [lowered]) -> content address (`sha256:<hex>`) of the
                      artifact holding the proven theorem, or nil.
     :verify-artifact (fn [address theorem params prop]) -> true when the
                      stored artifact holds `theorem`, states exactly `params`
                      and `prop`, and a kernel re-checks it, as
                      `hive-ansatz.persistence/import!` does for every theorem
                      it reads back; else a reason keyword (see
                      `hive-domain.tools/artifact-verdict`).

   The certificate carries hive-ansatz's ArtifactRef keys (`:law-id :theorem
   :artifact :prover`) plus the statement it discharges (`:params :prop
   :tactics`). `:verify` re-checks the STORED artifact, not the prover's say-so,
   and answers false when the certificate carries no artifact."
  [{:keys [prover persist verify-artifact]}]
  {:prove (fn [{:keys [law theorem params prop tactics] :as lowered}]
            (if-let [message (prover theorem params prop tactics)]
              (prover-outcome message)
              (if-let [address (persist lowered)]
                {:status :proven
                 :law-id law
                 :theorem theorem
                 :params params
                 :prop prop
                 :tactics tactics
                 :artifact address
                 :prover :ansatz}
                {:status :error :error "proof accepted but no artifact was stored"})))
   :verify (fn [{:keys [theorem params prop artifact]}]
             (if (nil? artifact)
               :artifact-missing
               (let [verdict (verify-artifact artifact theorem params prop)]
                 ;; a named resource refusal passes through as itself: the
                 ;; kernel reached no verdict, so `attempt` answers :error
                 (if (or (true? verdict) (keyword? verdict)
                         (and (map? verdict) (:reason verdict)))
                   verdict false))))})
