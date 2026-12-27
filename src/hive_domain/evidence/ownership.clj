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
            [hive-domain.premise :as premise]
            [hive-domain.proof :as proof]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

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

(defn- certificate-mismatches
  [spec premises bundle]
  (for [[id entry] (:laws bundle)
        :let [law (get-in spec [:laws id])]
        :when (and law (= :proven (:status entry))
                   (not (and (owned? bundle id entry)
                             (proof/states-obligation?
                              (law-obligation spec premises id law)
                              (get-in bundle [:certificates id])))))]
    {:path [:laws id] :claimed :proven :supported :unproven}))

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
