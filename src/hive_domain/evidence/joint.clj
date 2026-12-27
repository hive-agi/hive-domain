(ns hive-domain.evidence.joint
  "Joint induction, read back from a stored evidence bundle.

   `established` recomputes from the certificates alone which invariants of a
   machine are proven together. It believes what each certificate says it
   assumed. `mismatches` does not: given the spec, it states every obligation
   again and compares the certificate with the theorem and the assumptions the
   spec gives, so an edited record is found without a kernel."
  (:require [hive-domain.induction :as induction]
            [hive-domain.lower.inductive :as inductive]
            [hive-domain.proof :as proof]
            [clojure.string :as str]
            [hive-domain.declared :as declared]
            [hive-domain.premise :as premise]
            [hive-domain.lower.obligation-id :as oid]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- claim
  "What the row of one invariant claims. Only obligations of this invariant on
   this machine count for it."
  [bundle machine-id invariant-id {:keys [obligations]}]
  (let [certificates (map #(get-in bundle [:certificates %]) obligations)]
    {:proven? (and (boolean (seq obligations))
                   (every? #(oid/owned-by? % :inductive machine-id invariant-id) obligations)
                   (every? some? certificates)
                   (= :proven (get-in bundle [:inductive machine-id invariant-id :status])))
     :assumes (induction/assumed (map :assumes certificates))}))

(defn established
  "The invariants of `machine-id` that the certificates in `bundle` prove as
   one simultaneous induction. An invariant with a certificate that does not
   record what it assumed is not among them."
  [bundle machine-id]
  (induction/established
   (into {}
         (map (fn [[id entry]] [id (claim bundle machine-id id entry)]))
         (get-in bundle [:machines machine-id :invariants]))))

(defn- law-claims
  "Machine id -> the laws of a normalized `spec` as `lower.inductive` reads
   them for that machine, those `premises` finds vacuous marked as compilation
   marks them."
  [spec premises]
  (let [claims (update-vals (:laws spec) #(assoc (declared/claim %) :kind (:kind %)))]
    #(premise/marked premises % claims)))

(defn- obligation-count
  "How many obligations one invariant of `machine-id` has: the initial state and
   a step per transition and declared input. Counted from the declaration, not
   from the lowering, so a row the lowering loses is missed here."
  [spec machine-id]
  (transduce (map (comp count :input-domain val)) + 1
             (get-in spec [:machines machine-id :transitions])))

(defn mismatches
  "Every machine invariant `bundle` stamps `:proven` whose certificates are not
   those of the obligations the normalized `spec` declares, as
   `{:path :claimed :supported}`: fewer or other obligations than the
   transitions and inputs of `spec` give, an obligation without a certificate, a
   certificate for another theorem, or one whose record of the invariants it
   assumed is not what that theorem assumes. `premises` is a delay of the
   spec's `hive-domain.premise/report`."
  [spec premises bundle]
  (vec
   (for [claims-on [(delay (law-claims spec @premises))]
         [machine-id {:keys [invariants]}] (:machines bundle)
         :let [stamped (into #{} (keep (fn [[id entry]]
                                         (when (= :proven (:status entry)) id)))
                             invariants)
               declared (when (seq stamped)
                          (group-by :invariant
                                    (vals (inductive/obligations
                                           (:types spec) machine-id
                                           (get-in spec [:machines machine-id])
                                           (@claims-on machine-id)))))]
         id (sort stamped)
         :let [obligations (get declared id)
               listed (set (get-in invariants [id :obligations]))]
         :when (or (not= (obligation-count spec machine-id)
                         (count obligations)
                         (count listed))
                   (not= (set (map :law obligations)) listed)
                   (not-every? #(proof/states-obligation?
                                 % (get-in bundle [:certificates (:law %)]))
                               obligations))]
     {:path [:machines machine-id :invariants id]
      :claimed :proven :supported :unproven})))

(defn open-lines
  "Why each machine invariant `bundle` could not prove is open, as lines to
   print: first those with an obligation that is not proven, with how many and
   why, then those whose own obligations are all proven, grouped by the
   invariants they assume that are not."
  [bundle]
  (for [[machine-id report] (sort-by key (:inductive bundle))
        :let [open (sort-by key (filter #(= :open (:status (val %))) report))
              {failing true resting false} (group-by (comp boolean seq :failing val) open)]
        line (concat
              (for [[id {:keys [failing obligations]}] failing]
                (str id " open: " (count failing) " of " obligations
                     " obligations not proven "
                     (pr-str (frequencies (map (juxt :status :reason) failing)))))
              (for [[causes group] (sort-by (comp pr-str key)
                                            (group-by (comp :assumes-unproven val) resting))]
                (str (str/join " " (map key group))
                     " open: own obligations proven, but they assume "
                     (str/join " " causes))))]
    (str machine-id " " line)))
