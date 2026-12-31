(ns hive-domain.evidence.ownership
  "Which certificate a law's row of an evidence bundle may rest on, and which
   rows a bundle has.

   A plain law owns one slot of the certificate index: its own id. `owned?`
   says so of a bundle alone. `mismatches` has the spec as well: it states the
   obligation of every law stamped `:proven` again and compares the certificate
   with it, and it compares the rows with the subjects the spec declares. The
   rows of machine invariants are proven by `hive-domain.evidence.joint`."
  (:require [hive-domain.declared :as declared]
            [hive-domain.facet :as facet]
            [hive-domain.lower.obligation-id :as oid]
            [hive-domain.lower.liveness :as liveness]
            [hive-domain.premise :as premise]
            [hive-domain.proof :as proof]
            [hive-domain.state-domain :as state-domain]
            [malli.core :as m]
            [hive-domain.check-machine :as check-machine]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def liveness-kinds
  "Temporal laws need a complete ranking proof, never a single certificate.
   They are the kinds a machine may list under `:liveness`."
  (:liveness check-machine/listed-kinds))

(defn ranking-manifest
  "Law -> machine -> number of concrete moves, for every temporal law with a
   `:variant` declared on a machine's liveness list."
  [spec]
  (reduce (fn [manifest [law machine n]] (assoc-in manifest [law machine] n))
          {}
          (for [[machine {:keys [liveness transitions]}] (:machines spec)
                law liveness
                :when (contains? (get-in spec [:laws law]) :variant)]
            [law machine (reduce + (map (comp count :input-domain val) transitions))])))

(defn ranking-ids
  "The obligation ids a ranking law derives, in fixed manifest order: init,
   bounded, enabled, then closure and progress/preservation per concrete move."
  [manifest law machine]
  (let [counts (get manifest law)]
    (for [[mid n] (sort (if machine (select-keys counts [machine]) counts))
          i (range (+ 3 (* 2 n)))]
      (liveness/obligation-id mid law i))))

(defn- ranking-machines
  "The machines a row of `law-id` speaks for by `manifest`: every one that
   declares it, or `machine-id` alone for its own liveness row."
  [manifest law-id machine-id]
  (cond->> (keys (get manifest law-id))
    machine-id (filter #{machine-id})))

(defn assumed-fairness
  "Machine id -> the fairness (`hive-domain.lower.liveness/Fairness`) the
   ranking proof of `law-id` assumes there, by `spec`, for each machine a row of
   the law (of `machine-id` when given) speaks for by `manifest`."
  [spec manifest law-id machine-id]
  (into (sorted-map)
        (map (fn [id] [id (liveness/fairness (get-in spec [:machines id :transitions])
                                             (get-in spec [:laws law-id :helpful]))]))
        (ranking-machines manifest law-id machine-id)))

(defn names-fairness?
  "True when `entry`, a row of `law-id` (of `machine-id` when given), names a
   fairness for exactly the machines it speaks for. Which one is right only the
   spec says (`assumed-fairness`)."
  [bundle law-id machine-id {:keys [assumes-fairness]}]
  (let [machines (ranking-machines (:ranking bundle) law-id machine-id)]
    (and (seq machines)
         (= (set machines) (set (keys assumes-fairness))))))

(defn fairness-text
  "`assumes-fairness` of a row in words, one per machine: what its proof takes
   for granted."
  [assumes-fairness]
  (vec (for [[machine-id {:keys [strength of]}] (sort-by key assumes-fairness)]
         (str (name strength) " fairness of "
              (if (= :next of) "the moves together" of) " on " machine-id))))

(defn- ranking-row-valid?
  "True when a temporal law's row names no single certificate and, if it lists
   obligations, lists exactly those of the ranking manifest for `law` on
   `machine`."
  [bundle law machine {:keys [certificate obligations]}]
  (and (nil? certificate)
       (or (nil? obligations)
           (= obligations (ranking-ids (:ranking bundle) law machine)))))

(defn- invariant-row-valid?
  "True when a machine invariant's row names no single certificate and only
   inductive obligations of this machine and law."
  [machine law kind {:keys [certificate obligations]}]
  (and (= :invariant kind) (nil? certificate)
       (every? #(oid/owned-by? % :inductive machine law) obligations)))

(defn- plain-row-valid?
  "True when a plain law's row lists no obligations and names at most its own
   certificate slot."
  [law {:keys [certificate obligations]}]
  (and (nil? obligations) (or (nil? certificate) (= law certificate))))

(defn row-valid?
  "True when the proof references `entry`, the row of `kind` for `law` (on
   `machine-id` when a machine row), may name belong to the row's own subject,
   and `law` is not under a generated obligation id."
  [bundle law-id {:keys [machine-id kind entry]}]
  (and (not (oid/generated? law-id))
       (cond
         (liveness-kinds kind) (ranking-row-valid? bundle law-id machine-id entry)
         machine-id (invariant-row-valid? machine-id law-id kind entry)
         :else (plain-row-valid? law-id entry))))

(defn owned?
  "True when the row `entry` of the plain law `law-id` names the law's own slot
   of the certificate index and `bundle` has a certificate there. A law under
   the id of a generated obligation owns none: that slot is the obligation's."
  [bundle law-id entry]
  (and (= law-id (:certificate entry))
       (not (oid/generated? law-id))
       (contains? (:certificates bundle) law-id)))

(defn- law-obligation
  "The obligation compilation states for the law `id` of a normalized `spec`,
   refused when `premises`, a delay, finds the law vacuous; nil for a law that
   does not target the kernel."
  [spec premises id law]
  (when (contains? (:targets law) :ansatz)
    (let [project (:facet/law facet/ansatz)]
      (proof/obligation
       (premise/withhold-law
        @premises
        (merge {:id id :kind (:kind law) :params (:params law)}
               (project {:domain spec :law/id id :law law
                         :expression (:expression (declared/claim law))})))))))

(defn- declared-rows
  "Path -> kind of every row a bundle of the normalized `spec` has."
  [spec]
  (into {}
        (concat (for [[id law] (:laws spec)] [[:laws id] (:kind law)])
                (for [[machine-id machine] (:machines spec)
                      [bucket kind] [[:invariants :invariant] [:liveness :liveness]]
                      id (get machine bucket)]
                  [[:machines machine-id bucket id] kind]))))

(defn- recorded-rows
  "Path -> kind of every row `bundle` has."
  [bundle]
  (into {}
        (concat (for [[id entry] (:laws bundle)] [[:laws id] (:kind entry)])
                (for [[machine-id machine] (:machines bundle)
                      [bucket entries] machine
                      [id entry] entries]
                  [[:machines machine-id bucket id] (:kind entry)]))))

(defn- row-mismatches
  "Every row a bundle has that the spec does not declare, and every row the
   spec declares that the bundle lacks or has of another kind. A row's kind can
   be any keyword, so presence is compared by path and no keyword stands for an
   absent row. `:kind` is optional in the schema: a `nil` is an absent row or a
   row without a kind."
  [spec bundle]
  (let [declared (declared-rows spec)
        recorded (recorded-rows bundle)]
    (for [path (sort-by pr-str (into (set (keys declared)) (keys recorded)))
          :let [claim (when (contains? recorded path) (get recorded path))
                support (when (contains? declared path) (get declared path))]
          :when (or (not= (contains? recorded path) (contains? declared path))
                    (not= claim support))]
      {:path path :claimed claim :supported support})))

(defn- ranking-claims
  "The obligations `spec` compiles on `machine-id`, by id, as
   `hive-domain.facet/ansatz` compiles them: the machine carries its finite
   state domain (as `hive-domain.core/compile-machine` gives it), the laws carry
   their claims with `:kind` (and `:antecedent` for leads-to), the vacuous ones
   are marked by `premises` and their obligations refused. Nil when the machine
   declares no transitions."
  [spec premises machine-id]
  (when-let [machine (get-in spec [:machines machine-id])]
    (when (seq (:transitions machine))
      (let [{:keys [status values]} (state-domain/finite-domain spec (:state machine))
            finite (cond (contains? machine :state-domain)
                         (select-keys machine [:state-domain])
                         (= :derived status) {:state-domain values}
                         :else {})
            machine (-> (merge machine finite)
                        (update :transitions update-vals #(merge finite %)))
            claims (update-vals (:laws spec)
                                (fn [law]
                                  (cond-> (assoc (declared/claim law) :kind (:kind law))
                                    (= :leads-to (:kind law))
                                    (assoc :antecedent (declared/premise law nil)))))
            marked (premise/marked @premises machine-id claims)
            project (:facet/machine facet/ansatz)]
        (->> (project {:domain spec :machine/id machine-id :machine machine
                       :laws marked :operations {}})
             (premise/withhold-inductive @premises machine-id)
             :ansatz :obligations)))))

(defn- certificate-states?
  "True when the certificate under `oid` is that obligation's own and states
   what `ctx`'s spec gives it on `machine-id` for law `law-id` today."
  [{:keys [bundle machine-id law-id by-id]} oid]
  (let [ob (get by-id oid)
        certificate (get-in bundle [:certificates oid])]
    (and (some? ob)
         (some? certificate)
         (= [machine-id law-id] ((juxt :machine :liveness) ob))
         (oid/owned-by? oid :ranking machine-id law-id)
         (contains? #{nil oid} (:law-id certificate))
         (proof/states-obligation? ob certificate))))

(defn- ranking-machine-proven?
  "True when every ranking obligation `ranking-ids` gives for `law-id` on
   `machine-id` has its own certificate stating the obligation `spec` compiles
   for it today."
  [{:keys [spec premises bundle law-id manifest] :as ctx} machine-id]
  (let [ctx (assoc ctx :machine-id machine-id
                   :by-id (ranking-claims spec premises machine-id))]
    (every? #(certificate-states? ctx %)
            (ranking-ids manifest law-id machine-id))))

(defn- ranking-proven?
  "True when the row of temporal law `law-id` stamped `:proven` carries a
   complete ranking proof from `spec`: `entry` names no single certificate, it
   names the fairness `spec` gives, its `:obligations` are the manifest's ids
   for every declaring machine (or just `machine-id` for that machine's own
   liveness row), and each id has its own certificate stating the obligation
   `spec` compiles for it today."
  [{:keys [spec manifest] :as ctx} law-id machine-id entry]
  (let [machines (sort (ranking-machines manifest law-id machine-id))
        ctx (assoc ctx :law-id law-id)]
    (and (nil? (:certificate entry))
         (seq machines)
         (= (:assumes-fairness entry) (assumed-fairness spec manifest law-id machine-id))
         (= (vec (:obligations entry))
            (vec (mapcat #(ranking-ids manifest law-id %) machines)))
         (apply distinct? (:obligations entry))
         (every? #(ranking-machine-proven? ctx %) machines))))

(defn- law-row-mismatch?
  "True when the row of `law`, `id` of `spec`, stamped `:proven`, is not
   supported: a temporal law without a complete ranking proof, or a plain law
   whose own certificate does not state it."
  [{:keys [spec premises bundle] :as ctx} id entry law]
  (if (liveness-kinds (:kind law))
    (not (and (contains? law :variant)
              (ranking-proven? ctx id nil entry)))
    (not (and (owned? bundle id entry)
              (proof/states-obligation?
               (law-obligation spec premises id law)
               (get-in bundle [:certificates id]))))))

(defn- law-certificate-mismatches
  [ctx]
  (for [[id entry] (:laws (:bundle ctx))
        :let [law (get-in (:spec ctx) [:laws id])]
        :when (and law (= :proven (:status entry))
                   (law-row-mismatch? ctx id entry law))]
    {:path [:laws id] :claimed :proven :supported :unproven}))

(defn- machine-liveness-mismatches
  [ctx]
  (for [[machine-id {:keys [liveness]}] (:machines (:bundle ctx))
        [id entry] liveness
        :let [law (get-in (:spec ctx) [:laws id])]
        :when (and law (= :proven (:status entry))
                   (not (and (contains? law :variant)
                             (ranking-proven? ctx id machine-id entry))))]
    {:path [:machines machine-id :liveness id]
     :claimed :proven :supported :unproven}))

(defn- certificate-mismatches
  [spec premises bundle]
  (let [ctx {:spec spec :premises premises :bundle bundle
             :manifest (ranking-manifest spec)}]
    (concat (law-certificate-mismatches ctx)
            (machine-liveness-mismatches ctx))))

(defn mismatches
  "What the rows of `bundle` say that the normalized `spec` does not support, as
   `{:path :claimed :supported}`. A row `spec` declares and `bundle` lacks gives
   `nil` claimed, and one `bundle` has and `spec` does not declare gives `nil`
   supported. One of another kind gives the two kinds, `nil` claimed for a row
   without a kind. A law stamped `:proven` gives the two statuses when its
   certificate is not its own or does not state the theorem `spec` gives the
   law. `premises` is a delay of the spec's `hive-domain.premise/report`."
  [spec premises bundle]
  (vec (concat (row-mismatches spec bundle)
               (certificate-mismatches spec premises bundle))))

(m/=> owned? [:=> [:cat :map :keyword :map] :boolean])
(m/=> mismatches [:=> [:cat :map [:fn delay?] :map]
                  [:vector [:map {:closed true}
                            [:path [:vector :keyword]]
                            [:claimed [:maybe :keyword]]
                            [:supported [:maybe :keyword]]]]])
