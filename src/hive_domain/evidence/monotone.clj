(ns hive-domain.evidence.monotone
  "The monotone gate: what a BASE revision's evidence bundle establishes, a
   CANDIDATE revision's bundle of the same domain may not lose.

   A subject is a law entry, a machine's invariant or liveness entry, or a
   transition's assurance row. It is established at the base when its status
   is `:tested`, `:model-checked` or `:proven`. It regresses when the
   candidate has it weaker, or not at all, by the strength order declared once
   in `hive-domain.evidence/strength`.

   A regression passes only when a WAIVER names it. Waivers are a list the
   caller reads at the base revision (or supplies itself), each row naming the
   law id (or the whole subject) and a non-blank reason. A waiver is never read
   from the candidate: an exemption is held outside the thing judged. Adding a
   subject and strengthening a status always pass.

   A proof or a model check made under an older lowering version
   (`hive-domain.lower.version`) needs no waiver when the candidate, made
   under the current one, does not repeat it: the old lowering could give the
   kernel and the model checker another law than the one declared. What the
   base had tested must still hold.

   The first run has no base: the caller names the base explicitly, and there
   is nothing to compare without one."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [hive-domain.evidence :as evidence]
            [malli.core :as m]
            [malli.error :as me]
            [hive-domain.lower.version :as version]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def Waiver
  "One exemption held at the base: the law id it exempts, or the whole
   subject, and why."
  [:and
   [:map {:closed true}
    [:law {:optional true} :keyword]
    [:subject {:optional true} :map]
    [:reason [:re #"\S"]]]
   [:fn {:error/message "a waiver names a :law or a :subject"}
    #(or (contains? % :law) (contains? % :subject))]])

(def Waivers [:vector Waiver])

(def Regression
  "A subject established at the base that the candidate has weaker or not at
   all. `:now` is `:absent` when the candidate has no such subject; `:reason`
   is present only on a justified one: the waiver's, or `older-lowering`."
  [:map {:closed true}
   [:subject :map]
   [:law {:optional true} :keyword]
   [:was evidence/Status]
   [:now [:or evidence/Status [:= :absent]]]
   [:reason {:optional true} :string]])

(def Comparison
  [:map {:closed true}
   [:ok? :boolean]
   [:lost [:vector Regression]]
   [:justified [:vector Regression]]])

(defn- entry-statuses
  "Subject -> status of every law and machine entry of `bundle`."
  [bundle]
  (merge
   (into {} (map (fn [[id entry]] [{:law id} (:status entry)]))
         (:laws bundle))
   (into {} (for [[machine-id machine] (:machines bundle)
                  bucket [:invariants :liveness]
                  [id entry] (get machine bucket)]
              [{:machine machine-id :law id} (:status entry)]))))

(defn- transition-statuses
  "Subject -> reached status of every transition row `bundle` recorded."
  [bundle]
  (into {} (comp (filter #(= :transition (:kind %)))
                 (map (juxt :subject :reached)))
        (:assurance bundle)))

(defn statuses
  "Subject -> status of every subject `bundle` has evidence about."
  [bundle]
  (merge (entry-statuses bundle) (transition-statuses bundle)))

(defn- established? [status] (pos? (evidence/strength status)))

(defn- regression
  "The regression of `subject` from status `was` to `now`, or nil."
  [subject was now]
  (when (and (established? was)
             (< (evidence/strength now) (evidence/strength was)))
    (cond-> {:subject subject :was was :now (or now :absent)}
      (:law subject) (assoc :law (:law subject)))))

(defn- waiver-of
  "The first of `waivers` that names `subject`: its whole subject, or its law."
  [waivers {:keys [subject law]}]
  (some #(when (if (contains? % :subject)
                 (= subject (:subject %))
                 (and law (= law (:law %))))
           %)
        waivers))

(def older-lowering
  "The `:reason` of a proof or a model check set aside because an older
   lowering version made it."
  "made under an older lowering version")

(defn- tested-beside
  "What `bundle` establishes for `subject` when neither its proof nor its model
   check is counted: the tests, which no lowering made. A transition has only
   the laws checked on it, and each has its own row."
  [bundle {:keys [machine law]}]
  (let [entry (if machine
                (some #(get-in bundle [:machines machine % law]) [:invariants :liveness])
                (get-in bundle [:laws law]))]
    (if (:tested entry) :tested :unproven)))

(defn- lowering-may-explain?
  "Whether a loss may come from the older lowering having been wrong. A subject
   that is gone was not judged again. A law proven before and `:failed` now is
   left to a reader. A law that passed the model checker before may fail it
   now, for the older lowering gave it another law; a transition fails for a
   surviving mutant, which no lowering made."
  [{:keys [subject was now]}]
  (case was
    :proven (not (#{:absent :failed} now))
    :model-checked (and (not= :absent now)
                        (or (not= :failed now) (contains? subject :law)))
    false))

(defn- without-older-lowering
  "`row`, or, when the base proved or model-checked it under an older lowering
   version than the candidate's, what is left to compare: the regression from
   the tests the base had beside it, else `row` with the reason
   `older-lowering`."
  [base candidate {:keys [subject now] :as row}]
  (if (and (version/older? base)
           (version/current? candidate)
           (lowering-may-explain? row))
    (or (regression subject (tested-beside base subject) now)
        (assoc row :reason older-lowering))
    row))

(defn- all-regressions
  [base candidate]
  (let [now (statuses candidate)]
    (->> (statuses base)
         (keep (fn [[subject was]] (regression subject was (get now subject))))
         (map #(without-older-lowering base candidate %))
         (sort-by (comp pr-str :subject))
         vec)))

(defn compare-bundles
  "Compare `candidate` against `base`, both bundles of the same domain, under
   `waivers` (`Waivers`, read at the base). `:justified` are the regressions a
   waiver names, with the waiver's `:reason`, and the proofs of an older
   lowering version, with the reason `older-lowering`; `:lost` are the others;
   `:ok?` is true when nothing is lost. Throws when the two bundles are of
   different domains: they are not two revisions of one thing."
  [base candidate waivers]
  (when (not= (:domain base) (:domain candidate))
    (throw (ex-info "Bundles of different domains are not two revisions"
                    {:error ::different-domains
                     :base (:domain base) :candidate (:domain candidate)})))
  (let [reasoned (fn [row]
                   (let [reason (or (:reason row) (:reason (waiver-of waivers row)))]
                     (cond-> row reason (assoc :reason reason))))
        rows (mapv reasoned (all-regressions base candidate))
        lost (filterv (complement :reason) rows)]
    {:ok? (empty? lost)
     :lost lost
     :justified (filterv :reason rows)}))

(defn regressions
  "The regressions of `candidate` against `base` that no waiver held at the
   base names, as `{:subject :law :was :now}`; empty when the candidate keeps
   everything the base established."
  [base candidate waivers]
  (:lost (compare-bundles base candidate waivers)))

(defn read-waivers
  "The waivers in the EDN file at `path`, which the caller reads at the base
   revision; none when `path` is nil. A file that does not conform throws."
  [path]
  (if path
    (let [waivers (edn/read-string (slurp (io/file path)))]
      (when-not (m/validate Waivers waivers)
        (throw (ex-info "Waivers do not conform"
                        {:error ::invalid-waivers :file (str path)
                         :errors (me/humanize (m/explain Waivers waivers))})))
      waivers)
    []))

(m/=> statuses [:=> [:cat :map] :map])
(m/=> read-waivers [:=> [:cat :any] Waivers])
(m/=> compare-bundles [:=> [:cat :map :map Waivers] Comparison])
(m/=> regressions [:=> [:cat :map :map Waivers] [:vector Regression]])
