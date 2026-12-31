(ns hive-domain.refine.certified
  "Whether the certificates of a bundle prove the obligations of a tree. The
   theorem of a certificate is compared with the one the obligation lowers to
   now (`hive-domain.proof/states-obligation?`), so a certificate counts only
   for the tree, the contracts and the types it was proven for."
  (:require [hive-domain.lower.ansatz :as ansatz]
            [hive-domain.proof :as proof]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private says
  "Problem -> what a refusal says of the certificate."
  {:other-tree "proves another condition than the tree states under these :vars"
   :no-theorem "stands for a condition the kernel cannot state under these :vars"
   :other-types "proves the condition for other types than :vars gives"
   :other-statement "was made for another tree, other contracts or other :vars"})

(def ^:private severity [:other-tree :no-theorem :other-types :other-statement])

(defn- below-hypotheses
  "`prop`, then what is left of it without its first hypothesis, and so on."
  [prop]
  (take-while some? (iterate (fn [p] (when (and (seq? p) (= '=> (first p))) (nth p 2))) prop)))

(defn- condition
  "The proposition of a `lowered` theorem without the bounds its types give."
  [{:keys [prop bounds encodings]}]
  (nth (below-hypotheses prop) (+ (reduce + (map count (vals bounds))) (* 2 (count encodings)))))

(defn- difference [obligation certificate]
  (let [lowered (when (= :ready-to-lower (:status obligation)) (ansatz/lower obligation))]
    (cond
      (not= :lowered (:status lowered)) :no-theorem
      (= (:prop lowered) (:prop certificate)) :other-statement
      (some #{(condition lowered)} (below-hypotheses (:prop certificate))) :other-types
      :else :other-tree)))

(defn problem
  "Why `certificates`, obligation id -> certificate, do not count for the
   `obligations` of a tree, as `{:problem kind :obligation id :says text}`, or
   nil. An obligation without a certificate is no problem here."
  [obligations certificates]
  (let [found (for [[id obligation] (sort-by key obligations)
                    :let [certificate (get certificates id)]
                    :when (and certificate
                               (not (proof/states-obligation? obligation certificate)))]
                {:problem (difference obligation certificate) :obligation id})
        worst (some (fn [kind] (first (filter #(= kind (:problem %)) found))) severity)]
    (when worst
      (assoc worst :says (str "the certificate of " (:obligation worst) " "
                              (says (:problem worst)) ": prove it again")))))

(m/=> problem [:=> [:cat [:map-of :qualified-keyword :map] [:maybe :map]]
               [:maybe [:map [:problem :keyword] [:obligation :qualified-keyword]
                        [:says :string]]]])
