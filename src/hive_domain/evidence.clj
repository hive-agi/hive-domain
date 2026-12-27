(ns hive-domain.evidence
  "The evidence bundle: one versioned EDN per module that binds every law and
   machine invariant to the evidence behind its status, and to a hash of the
   DomainSpec the evidence is about.

   Status vocabulary, strongest first:

     :proven         a kernel-checked certificate in the bundle; every state
                     (a machine invariant: initial state and every step)
     :model-checked  a TLC verdict with its distinct-state count; bounded
     :tested         the seeds and trial count of a passing run
     :unproven       none of the above

   A liveness law is never `:proven`. A status is a claim about data in the
   bundle, and `audit` recomputes every one from that data."
  (:refer-clojure :exclude [read])
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.walk :as walk]
            [hive-domain.bootstrap.decisions :as decisions]
            [hive-domain.conformance :as conformance]
            [hive-domain.core :as domain]
            [hive-domain.failure :as failure]
            [hive-domain.fs :as fs]
            [hive-domain.mutate :as mutate]
            [hive-domain.proof :as proof]
            [hive-domain.tools :as tools]
            [malli.core :as m]
            [hive-domain.evidence.joint :as joint]
            [hive-domain.lower.version :as version]
            [hive-domain.premise :as premise]
            [hive-domain.evidence.ownership :as ownership])
  (:import [java.security MessageDigest]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def bundle-version
  "Version of the bundle format; a bundle of another version is stale."
  1)

(def liveness-kinds
  "Law kinds no certificate can discharge."
  #{:liveness :leads-to :always-eventually})

;; -----------------------------------------------------------------------------
;; Schema
;; -----------------------------------------------------------------------------

(def Status [:enum :proven :model-checked :tested :unproven :failed])

(def ModelCheck
  "A model-check verdict from hive-recife. `:distinct-states` is the size of the
   state space an `:ok` verdict covers; `:laws` are the laws the run checked;
   `:options` the recife options the run used and `:bounded?` whether they cut
   the search (a depth or a simulation); a `:violated` verdict names the
   `:violated` laws, the `:unattributed` component names no law owns, and keeps
   the `:counterexample` so it can be replayed."
  [:map {:closed true}
   [:verdict [:enum :ok :violated]]
   [:distinct-states {:optional true} pos-int?]
   [:laws [:vector :keyword]]
   [:bounded? {:optional true} :boolean]
   [:tool {:optional true} [:maybe :string]]
   [:violated {:optional true} [:vector :keyword]]
   [:unattributed {:optional true} [:vector :string]]
   [:options {:optional true} :map]
   [:counterexample {:optional true} :map]
   [:recheck {:optional true} [:map {:closed true}
                               [:verdict [:enum :ok :violated]]
                               [:distinct-states {:optional true} pos-int?]
                               [:laws [:vector :keyword]]
                               [:bounded? {:optional true} :boolean]
                               [:violated {:optional true} [:vector :keyword]]
                               [:unattributed {:optional true} [:vector :string]]
                               [:options {:optional true} :map]
                               [:counterexample {:optional true} :map]]]])

(def Tested
  "A run of a property over seeds."
  [:map {:closed true}
   [:seeds [:vector :int]]
   [:trials pos-int?]])

(def Entry
  [:map {:closed true}
   [:status Status]
   [:kind {:optional true} :keyword]
   [:certificate {:optional true} :keyword]
   [:obligations {:optional true} [:vector :keyword]]
   [:model-checked {:optional true} [:map {:closed true}
                                     [:machine :keyword]
                                     [:distinct-states pos-int?]]]
   [:tested {:optional true} Tested]
   [:proof {:optional true} :map]
   ;; A model-check refutation: where it was found, its replayable
   ;; counterexample, and the stable reason (hive-domain.failure/reasons).
   [:refuted {:optional true} [:map {:closed true}
                               [:machine :keyword]
                               [:counterexample {:optional true} :map]]]
   ;; A violation the machine's spec declares expected (`:expect`), with its
   ;; reason. It never raises the status: a found violation stays :failed.
   [:expected {:optional true} [:map {:closed true} [:reason [:string {:min 1}]]]]
   ;; A reason of `hive-domain.failure/reasons`. :tlc-violation on a
   ;; :refuted entry; on an honest :unproven entry whose check gave no
   ;; verdict, the resource stop (:kernel-error, :solver-budget, :timeout),
   ;; never a refusal of the proof. :assumes-unproven on an invariant whose own
   ;; obligations are all proven, beside the siblings it rests on that are not.
   [:reason {:optional true} :keyword]
   [:assumes-unproven {:optional true} [:vector :keyword]]])

(def AssuranceSubject
  "The subject of one assurance row: exactly the ids the declaration owns, and
   never a run id, a path or a generated name."
  [:map {:closed true}
   [:law {:optional true} :qualified-keyword]
   [:machine {:optional true} :qualified-keyword]
   [:transition {:optional true} :qualified-keyword]
   [:operation {:optional true} :qualified-keyword]])

(def AssuranceRow
  "One line of the assurance report: the subject, what it requires, what the
   bundle reaches for it, and the verdict. `:required` is always present, the
   `:tested` default when the subject declared none."
  [:map {:closed true}
   [:subject AssuranceSubject]
   [:kind [:enum :law :invariant :liveness :transition :operation]]
   [:required [:enum :tested :model-checked :proven]]
   [:declared? :boolean]
   [:reached Status]
   [:verdict [:enum :pass :fail :stale]]])

(def DomainExit
  "One enabled step of the original machine, from a reachable state, whose next
   state leaves the finite state domain. `:next` is the nil the step answered."
  [:map {:closed true}
   [:state :map]
   [:transition :keyword]
   [:input :any]
   [:next nil?]])

(def MutantRefusal
  "Why `mutate/classify` refused to classify a machine's survivors, by name:
   `:hive-domain.mutate/vacuous-original` when the original explores no move
   between distinct states (`:states` reached, `:moves` 0). Every survivor of
   a refused classification stays `:unjustified`, so a refusal is never a
   pass: it says why no survivor was found equivalent."
  [:map {:closed true}
   [:reason [:enum :hive-domain.mutate/vacuous-original]]
   [:states nat-int?]
   [:moves nat-int?]])

(def MutantReport
  "A machine's guard-mutant report. `:refusal` is present only when
   `mutate/classify` refused the classification; a bundle written before it
   existed has none and still conforms."
  [:map {:closed true}
   [:mutants nat-int?]
   [:unjustified [:vector [:map [:transition :keyword] [:dropped :any]]]]
   [:domain-exits {:optional true} [:vector DomainExit]]
   [:equivalent {:optional true}
    [:vector [:map {:closed true}
              [:transition :keyword]
              [:dropped :any]
              [:class [:enum :stutter-only :constant-true-guard]]]]]
   [:negated {:optional true}
    [:map {:closed true}
     [:mutants nat-int?]
     [:unjustified [:vector [:map {:closed true} [:transition :keyword] [:negated :any]]]]
     [:equivalent [:vector [:map {:closed true}
                            [:transition :keyword]
                            [:negated :any]
                            [:class [:enum :stutter-only]]]]]]]
   [:refusal {:optional true} MutantRefusal]])

(def ToolReport
  "Whether a tool ran. `:unavailable` says so, with the reason; it is never a pass."
  [:map {:closed true}
   [:status [:enum :ran :unavailable]]
   [:reason {:optional true} :string]])

(def ^:private stamp-keys
  "The entry keys that name the machine whose run stamped the entry."
  [:model-checked :refuted])

(defn- stamps-own-machine?
  "True when every stamp in `machines` (machine id -> its entries) names the
   machine the entry is filed under."
  [machines]
  (every? (fn [[machine-id {:keys [invariants liveness]}]]
            (every? (fn [entry]
                      (every? #(= machine-id (get-in entry [% :machine]))
                              (filter #(contains? entry %) stamp-keys)))
                    (concat (vals invariants) (vals liveness))))
          machines))

(def Machines
  "Machine id -> its invariant and liveness entries. A `:model-checked` or
   `:refuted` stamp names the machine of its own entry: another machine's run
   is no evidence about this one."
  [:and
   [:map-of :keyword
    [:map {:closed true}
     [:invariants [:map-of :keyword Entry]]
     [:liveness [:map-of :keyword Entry]]]]
   [:fn {:error/message "a :model-checked or :refuted stamp names another machine"}
    stamps-own-machine?]])

(def TlaRefusal
  "A requested TLA+ emission that did not produce a model or a verdict."
  [:map {:closed true}
   [:machine :keyword]
   [:status [:= :unproven]]
   [:reason :keyword]
   [:site :any]
   [:law {:optional true} :keyword]
   [:transition {:optional true} :keyword]
   [:input {:optional true} :any]
   [:field {:optional true} :any]])

(def Bundle
  [:map {:closed true}
   [:bundle/version [:= bundle-version]]
   ;; Absent before it existed: such a bundle conforms and is stale.
   [:lowering/version {:optional true} pos-int?]
   [:module :string]
   [:domain :keyword]
   [:domain-version :string]
   [:spec-hash [:re #"sha256:[0-9a-f]{64}"]]
   [:versions [:map-of :keyword [:maybe :string]]]
   [:laws [:map-of :keyword Entry]]
   [:machines Machines]
   [:inductive [:map-of :keyword [:map-of :keyword :map]]]
   [:certificates [:map-of :keyword :map]]
   [:model-checks [:map-of :keyword ModelCheck]]
   [:mutants [:map-of :keyword MutantReport]]
   [:seeds [:vector :int]]
   ;; Additive, present only when a run recorded them.
   [:conformance {:optional true} [:map-of :keyword conformance/Entry]]
   [:tools {:optional true} [:map-of :keyword ToolReport]]
   [:version-gaps {:optional true} [:map-of :keyword [:map [:reason :string]]]]
   [:tla-refusals {:optional true} [:vector TlaRefusal]]
   ;; Recorded so the bundle alone can be ruled on; recomputed when the spec is at hand.
   [:assurance {:optional true} [:vector AssuranceRow]]
   [:failures {:optional true} [:vector failure/Failure]]])

(defn valid?
  "True when `bundle` conforms to the bundle schema."
  [bundle]
  (m/validate Bundle bundle))

(defn explain
  "Human-readable schema errors of `bundle`, or nil when it conforms."
  [bundle]
  (some-> (m/explain Bundle bundle) :errors
          (->> (mapv (fn [{:keys [in message type schema]}]
                       {:path in
                        :message (or message
                                     (:error/message (m/properties schema))
                                     (str type))})))
          not-empty))

(defn- conforming
  "`bundle` when it conforms to the bundle schema; otherwise throws with the
   schema errors."
  [bundle]
  (when-let [errors (explain bundle)]
    (throw (ex-info "Evidence bundle does not conform"
                    {:error :hive-domain.evidence/invalid :errors errors})))
  bundle)

;; -----------------------------------------------------------------------------
;; Spec hash
;; -----------------------------------------------------------------------------

(defn canonical-form
  "The canonical printed form of `value`: maps and sets are ordered by the
   printed form of their keys and elements, so equal data prints equal text on
   every JVM. Vectors and lists keep their order."
  [value]
  (binding [*print-length* nil *print-level* nil *print-meta* false
            *print-namespace-maps* false]
    (let [by-text #(compare (pr-str %1) (pr-str %2))]
      (pr-str (walk/postwalk
               (fn [x]
                 (cond
                   (map? x) (into (sorted-map-by by-text) x)
                   (set? x) (into (sorted-set-by by-text) x)
                   :else x))
               value)))))

(defn sha256
  "`sha256:<hex>` over the UTF-8 bytes of `text`."
  [^String text]
  (let [digest (.digest (MessageDigest/getInstance "SHA-256")
                        (.getBytes text "UTF-8"))]
    (str "sha256:" (apply str (map #(format "%02x" (bit-and % 0xff)) digest)))))

(defn spec-hash
  "A stable hash of the normalized DomainSpec `spec`: SHA-256 over its
   canonical printed form. Never `clojure.core/hash`, which differs across
   JVMs."
  [spec]
  (sha256 (canonical-form (domain/normalize spec))))

;; -----------------------------------------------------------------------------
;; Status of one item, derived from the data it points at
;; -----------------------------------------------------------------------------

(defn- status-of
  [{:keys [failed? proven? model-checked? tested?]}]
  (cond failed? :failed
        proven? :proven
        model-checked? :model-checked
        tested? :tested
        :else :unproven))

(defn- runs
  "A machine's model-check result and its `:recheck`, the run without the laws
   the first refuted."
  [result]
  (cons result (some-> (:recheck result) list)))

(defn- covering
  "The run of `result` that is `:ok` with a state count, checked `law-id`, and
   explored the whole state space. A bounded run (a depth, a simulation)
   covers nothing: its state count is a sample, and a stamp never claims more
   than was established."
  [result law-id]
  (some (fn [{:keys [verdict laws distinct-states bounded?] :as run}]
          (when (and (= :ok verdict) (pos-int? distinct-states) (not bounded?)
                     (some #{law-id} laws))
            run))
        (runs result)))

(defn- refutation
  "The first violated model-check result (machine id -> result) that names
   `law-id` among its `:violated` laws, as `{:machine :counterexample}`."
  [model-checks law-id]
  (some (fn [[machine result]]
          (some (fn [{:keys [verdict violated counterexample]}]
                  (when (and (= :violated verdict) (some #{law-id} violated))
                    (cond-> {:machine machine}
                      counterexample (assoc :counterexample counterexample))))
                (runs result)))
        model-checks))

(defn- refuted-part
  "The entry keys a model-check refutation of `id` adds: where it was found
   with its replayable counterexample, and the stable reason."
  [model-checks id]
  (when-let [refuted (refutation model-checks id)]
    {:refuted refuted :reason :tlc-violation}))

(defn- covering-checks
  "The `:ok` TLC results (machine id -> result) whose run checked `law-id`."
  [model-checks law-id]
  (into (sorted-map)
        (keep (fn [[machine result]]
                (some->> (covering result law-id) (vector machine))))
        model-checks))

(defn- model-check-ref
  [model-checks law-id]
  (when-let [[machine result] (first (covering-checks model-checks law-id))]
    {:machine machine :distinct-states (:distinct-states result)}))

(defn- tested-ref
  [tests law-id]
  (let [{:keys [seeds trials]} (get tests law-id)]
    (when (and (seq seeds) (pos-int? trials))
      {:seeds (vec seeds) :trials trials})))

(defn- sorted-vec [coll] (vec (sort-by str coll)))

;; -----------------------------------------------------------------------------
;; Recomputing a status from bundle data
;; -----------------------------------------------------------------------------

(defn- model-checked?
  [bundle law-id {:keys [machine distinct-states]}]
  (let [run (some-> (get-in bundle [:model-checks machine]) (covering law-id))]
    (boolean (and run (= distinct-states (:distinct-states run))))))

(defn- tested?
  [{:keys [seeds trials]}]
  (boolean (and (seq seeds) (pos-int? trials))))

(defn- supported-status
  "The strongest status the data of `entry` supports in `bundle`. `subject` is
   `{:law-id :machine-id :kind}`: the law the entry is about, its machine (set
   for a machine entry) and its kind. What a certificate discharges depends on
   the kind, so without one nothing is `:proven`. Only a plain law can lack it:
   its kind is read from the row, where `:kind` is optional, while a machine
   entry has the kind of its bucket. A plain law is `:proven` only by the
   certificate under its own id (`ownership/owned?`). A machine invariant is
   `:proven` only together with every invariant its certificates assume
   (`joint/established`). A `:failed` entry is supported by a violated
   model-check result naming the law."
  [bundle {:keys [law-id machine-id kind]} entry]
  (let [bundle (cond-> bundle
                 machine-id (update :model-checks select-keys [machine-id]))
        proven? (and (some? kind)
                     (not (liveness-kinds kind))
                     (if machine-id
                       (contains? (joint/established bundle machine-id) law-id)
                       (ownership/owned? bundle law-id entry)))]
    (status-of {:failed? (some? (refutation (:model-checks bundle) law-id))
                :proven? proven?
                :model-checked? (some->> (:model-checked entry)
                                         (model-checked? bundle law-id))
                :tested? (some-> (:tested entry) tested?)})))

(defn- entries
  "Every [path law-id machine-id kind entry] in `bundle`."
  [bundle]
  (concat
   (for [[id entry] (:laws bundle)]
     [[:laws id] id nil (:kind entry) entry])
   (for [[machine {:keys [invariants liveness]}] (:machines bundle)
         [bucket kind group] [[:invariants :invariant invariants]
                              [:liveness :liveness liveness]]
         [id entry] group]
     [[:machines machine bucket id] id machine kind entry])))

(defn expectation-mismatches
  "Every machine entry of `bundle` whose `:expected` record differs from the
   `:expect` its machine declares in `spec` (a normalized DomainSpec), as
   `{:path :claimed :supported}`. A bundle cannot expect a violation its spec
   does not, nor drop one its spec declares."
  [spec bundle]
  (vec (for [[machine-id {:keys [invariants liveness]}] (:machines bundle)
             [bucket group] [[:invariants invariants] [:liveness liveness]]
             [id entry] group
             :let [declared (some-> (get-in spec [:machines machine-id :expect id])
                                    (select-keys [:reason]))
                   recorded (:expected entry)]
             :when (not= declared recorded)]
         {:path [:machines machine-id bucket id :expected]
          :claimed recorded :supported declared})))

(defn audit
  "Every status in `bundle` that its own data does not support, as
   `{:path :claimed :supported}`; empty when the bundle is consistent. A status
   is supported only by a certificate (`:proven`), a model-check verdict
   (`:model-checked`, `:failed`) or seeds (`:tested`) stored in the bundle. A
   `:proven` entry whose obligation has no certificate under `:certificates`
   is reported as unsupported, and so is a `:proven` plain law whose row has no
   `:kind`. A machine row is read with the kind of its bucket, whatever its own
   `:kind` says. This reads the bundle alone: no spec, no lowering version, no
   kernel. A row may only name certificates of its own subject, but what stands
   in them is believed: the `:prop`, the `:assumes`, and that an entry lists all
   its `:obligations`. The `:kind` of a plain law is believed too: a row that
   says `:invariant` where the spec declares a `:liveness` law cannot be seen
   here. So an edited or copied certificate, a cut list and a liveness law
   relabelled as an invariant pass. `declaration-mismatches` compares them with
   a spec."
  [bundle]
  (vec (for [[path law-id machine-id kind entry] (entries bundle)
             :let [supported (supported-status bundle
                                               {:law-id law-id :machine-id machine-id
                                                :kind kind}
                                               entry)]
             :when (not= supported (:status entry))]
         {:path path :claimed (:status entry) :supported supported})))

(defn declaration-mismatches
  "What `bundle` says that the DomainSpec `spec` does not support, as
   `{:path :claimed :supported}`: an `:expected` record that differs
   (`expectation-mismatches`), a row that is not a subject of `spec` or is
   missing or of another kind, a `:proven` law whose certificate does not state
   that law (both `ownership/mismatches`), and a `:proven` machine invariant
   whose certificates are not those of the obligations `spec` declares, their
   record of the invariants they assume included (`joint/mismatches`). `audit`
   reads the bundle alone and has to believe that record."
  [spec bundle]
  (let [spec (domain/normalize spec)
        premises (delay (premise/report spec))]
    (-> (expectation-mismatches spec bundle)
        (into (ownership/mismatches spec premises bundle))
        (into (joint/mismatches spec premises bundle)))))

;; -----------------------------------------------------------------------------
;; Required assurance against the level reached
;; -----------------------------------------------------------------------------

(declare status)

(def assurance-levels
  "The levels a subject may require, weakest first. Anything reached that is not
   here (`:unproven`, `:failed`) is no evidence at all."
  [:tested :model-checked :proven])

(def default-assurance
  "The level a subject that declares no `:assurance` is reported against."
  :tested)

(def ^:private assurance-rank
  "Strength of a status for the comparison. `:unproven` and `:failed` rank
   below every requirable level: a failed subject has no evidence either."
  {:failed 0 :unproven 0 :tested 1 :model-checked 2 :proven 3})

(defn- rank [status] (get assurance-rank status 0))

(defn strength
  "The strength of `status` in the one order every comparison of evidence
   uses: `:proven` 3, `:model-checked` 2, `:tested` 1, and 0 for `:unproven`,
   `:failed`, nil (no entry) or anything else. A status of strength 0
   establishes nothing."
  [status]
  (rank status))

(defn- requirement-of
  "The requirement a subject declared, and whether it declared one. Only a
   DECLARED requirement gates: a spec that declares none keeps the behaviour it
   had before `:assurance` existed, and the default is still what the report
   prints for it."
  [declared]
  {:required (or declared default-assurance) :declared? (some? declared)})

(defn- law-status
  "The status `bundle` records for `law-id`, wherever the law is entered: its
   own law entry, or a machine's invariant or liveness entry."
  [bundle law-id]
  (or (get-in bundle [:laws law-id :status])
      (some (fn [[_ machine]]
              (some (fn [[id entry]] (when (= id law-id) (:status entry)))
                    (concat (:invariants machine) (:liveness machine))))
            (:machines bundle))
      :unproven))

(defn- law-ids-checked-on
  "The laws of `spec` that are step properties of transition `transition-id`."
  [spec transition-id]
  (->> (:laws spec)
       (keep (fn [[id law]]
               (when (= transition-id (get-in law [:checked-on :transition])) id)))
       sort))

(defn- operation-law-ids
  "The laws the methods of operation `operation-id` claim."
  [spec operation-id]
  (->> (get-in spec [:operations operation-id :methods])
       (keep :law)
       distinct
       sort))

(defn- strongest
  "The strongest status in `statuses`; `:unproven` when none."
  [statuses]
  (or (->> statuses (sort-by rank) last) :unproven))

(defn- survived-mutant?
  [bundle transition-id]
  (boolean (some (fn [[_ {:keys [unjustified]}]]
                   (some #(= transition-id (:transition %)) unjustified))
                 (:mutants bundle))))

(defn- transition-status
  "What `bundle` establishes about transition `transition-id`: `:failed` when a
   guard mutant survived, else the strongest status of the laws checked on it."
  [spec bundle machine-id transition-id]
  (let [laws (law-ids-checked-on (or spec (:domain bundle)) transition-id)]
    (if (survived-mutant? bundle transition-id)
      :failed
      (strongest (map #(law-status bundle %) laws)))))

(defn- operation-status
  "What `bundle` establishes about operation `operation-id`: the strongest
   status of the laws its methods claim."
  [spec bundle operation-id]
  (strongest (map #(law-status bundle %) (operation-law-ids (or spec (:domain bundle)) operation-id))))

(defn- row
  "One assurance row. `:stale` outranks everything: a bundle that no longer
   describes its spec says nothing about any subject. A subject that declared
   no requirement passes at whatever it reached, so a spec that declares none
   is gated exactly as before `:assurance` existed."
  [currency kind subject required reached]
  (let [{:keys [required declared?]} (requirement-of required)]
    {:subject subject
     :kind kind
     :required required
     :declared? declared?
     :reached reached
     :verdict (cond (not= :current currency) :stale
                    (and declared? (decisions/stamp-below? (rank reached) (rank required))) :fail
                    :else :pass)}))

(defn- subject-rows
  "Every assurance row of `spec` against `bundle`: a law, a machine invariant or
   liveness law, a transition, an operation. A transition row carries the
   transition's own `:assurance` and reaches the strongest status of the step
   laws checked on it (`:failed` when a guard mutant survived), so one step law
   at the required level meets the requirement whatever the others reach."
  [spec bundle currency]
  (let [spec (or spec (:domain bundle) {})]
    (concat
     (for [[id law] (:laws spec)]
       (row currency :law {:law id} (:assurance law) (law-status bundle id)))
     (for [[machine-id machine] (:machines spec)
           [bucket kind group] [[:invariants :invariant (:invariants machine)]
                                [:liveness :liveness (:liveness machine)]]
           id group]
       (row currency kind {:machine machine-id :law id}
            (:assurance (get-in spec [:laws id]))
            (or (get-in bundle [:machines machine-id bucket id :status]) :unproven)))
     (for [[machine-id machine] (:machines spec)
           [transition-id transition] (:transitions machine)]
       (row currency :transition {:machine machine-id :transition transition-id}
            (:assurance transition)
            (transition-status spec bundle machine-id transition-id)))
     (for [[operation-id operation] (:operations spec)]
       (row currency :operation {:operation operation-id}
            (:assurance operation)
            (operation-status spec bundle operation-id))))))

(defn assurance-report
  "Every subject of `artifact-or-spec` that declares an `:assurance`, and every
   subject that does not, against what `bundle` reaches for it: `:rows` (each
   with `:subject`, `:kind`, `:required`, `:declared?`, `:reached` and a
   `:verdict` of `:pass`, `:fail` or `:stale`), the `:below` rows that are
   declared and fail, `:stale?`, and `:ok?`.

   `:required` defaults to `:tested`; a subject that declared none is reported
   but is not gated, so declaring no `:assurance` anywhere behaves exactly as
   before. The rank is `:unproven`/`:failed` < `:tested` < `:model-checked`
   < `:proven`, and a bundle that is not `:current` for the spec makes every row
   `:stale`.

   A machine invariant's row carries the `:assurance` of the law it names and
   is reached by the machine's own entry for it, not by the law's own row. A
   law model-checked on its own machine brings that entry to `:model-checked`
   whatever its `:targets` (`:sample` as `:ansatz`); a model check of the law
   on another machine's run leaves the entry `:unproven`.

   `artifact-or-spec` is a compiled artifact (its `:domain` is the spec), a bare
   DomainSpec, or nil; nil reads the rows `bundle` already carries, which is how
   a bundle alone is ruled on. Pure: nothing here runs a tool."
  [artifact-or-spec bundle]
  (let [bundle (or bundle {})
        spec (or (:domain artifact-or-spec) artifact-or-spec)
        rows (if spec
               (vec (sort-by (comp pr-str :subject) (subject-rows spec bundle
                                                                 (status spec bundle))))
               (vec (sort-by (comp pr-str :subject) (:assurance bundle)))) 
        below (filterv #(and (= :fail (:verdict %)) (:declared? %)) rows)]
    {:rows rows
     :below below
     :stale? (boolean (some #(= :stale (:verdict %)) rows))
     :ok? (and (empty? below) (not-any? #(= :stale (:verdict %)) rows))}))

(defn assurance-failures
  "The assurance rows `bundle` recorded that fail the gate, as stable
   `{:subject :reason}` pairs: `:below-assurance` for a declared requirement the
   bundle does not reach, `:assurance-stale` for a row of a bundle that is no
   longer current for its spec. This is the gate's voice: `prove` prints and
   exits on them."
  [bundle]
  (vec (keep (fn [{:keys [subject required reached verdict]}]
               (case verdict
                 :fail {:subject subject :reason :below-assurance
                        :required required :reached reached}
                 :stale {:subject subject :reason :assurance-stale}
                 nil))
             (:assurance bundle))))

;; -----------------------------------------------------------------------------
;; Building
;; -----------------------------------------------------------------------------

(defn mutant-report
  "The mutant report of `compiled-machine`: how many guard mutants it has, which
   `unjustified` survivors no law refutes (each a `:mutant-survived` failure),
   and, when there are any, the `equivalent` survivors `mutate/classify` found
   equivalent modulo stuttering or a `:constant-true-guard` drop (reported so a
   reader can audit them, never a failure).

   `:domain-exits` is the ORIGINAL machine's own reachable enabled steps that
   leave the finite state domain (`mutate/domain-exits`), each as
   `{:state :transition :input :next}` with the nil `transition/step` answered
   as `:next`; each is a `:domain-exit` failure. The mutant half alone cannot
   say this: no law refutes the original, so a machine whose reachable state
   has no successor would otherwise be reported clean.

   `extras` carries the two optional halves: `:refusal`, when
   `mutate/classify` answered one, recorded under `:refusal`
   (`MutantRefusal`) with its survivors staying in `:unjustified`, each still
   a `:mutant-survived` failure; and `:negated`, the negate half of the report
   (`mutate.negate/negated`). Either nil or absent adds no key."
  ([compiled-machine unjustified]
   (mutant-report compiled-machine unjustified []))
  ([compiled-machine unjustified equivalent]
   (mutant-report compiled-machine unjustified equivalent
                  (:exits (mutate/domain-exits compiled-machine))))
  ([compiled-machine unjustified equivalent domain-exits]
   (mutant-report compiled-machine unjustified equivalent domain-exits nil))
  ([compiled-machine unjustified equivalent domain-exits extras]
   (let [{:keys [refusal negated]} extras]
     (cond-> {:mutants (count (mutate/guard-mutants compiled-machine))
              :unjustified (mapv #(select-keys % [:transition :dropped]) unjustified)
              :domain-exits (mapv #(select-keys % [:state :transition :input :next])
                                  domain-exits)}
       (seq equivalent)
       (assoc :equivalent (mapv #(select-keys % [:transition :dropped :class]) equivalent))
       (some? negated)
       (assoc :negated (select-keys negated [:mutants :unjustified :equivalent]))
       (some? refusal)
       (assoc :refusal (select-keys refusal [:reason :states :moves]))))))

(defn- proven-result?
  "True when `result` is a kernel-checked proof of the obligation `id` itself."
  [id result]
  (boolean (and (= id (:law result))
                (= :proven (:status result)) (true? (:verified? result))
                (some? (:certificate result)))))

(defn- error-reason
  "The reason an obligation whose check gave no verdict is recorded under:
   `:kernel-error`, or the resource reason the result itself carries
   (`:solver-budget`, `:timeout`), from the closed set of
   `hive-domain.failure/reasons`; nil when no result errored. Never a
   refutation."
  [results]
  (some (fn [{:keys [status reason]}]
          (when (= :error status)
            (if (contains? failure/reasons reason) reason :kernel-error)))
        results))

(defn- law-entry
  [artifact model-checks tests [id law]]
  (let [kind (:kind law)
        result (get-in artifact [:proofs id])
        checked (model-check-ref model-checks id)
        tested (tested-ref tests id)
        refuted (refuted-part model-checks id)
        errored (error-reason [result])
        entry (cond-> {:kind kind}
                (and (not (liveness-kinds kind)) (proven-result? id result))
                (assoc :certificate id)
                checked (assoc :model-checked checked)
                tested (assoc :tested tested)
                refuted (merge refuted)
                ;; the proof's check gave no verdict: the entry stays
                ;; :unproven and says why, a resource stop by name
                (and errored (not refuted)) (assoc :reason errored))]
    [id (assoc entry :status
               (status-of {:failed? (some? refuted)
                           :proven? (contains? entry :certificate)
                           :model-checked? (some? checked)
                           :tested? (some? tested)}))]))

(defn- obligation-ids
  [artifact machine-id invariant-id]
  (->> (:proofs artifact)
       (filter (fn [[_ r]] (and (= machine-id (:machine r))
                                (= invariant-id (:invariant r)))))
       (map key)
       sorted-vec))

(defn- invariant-entry
  [artifact {:keys [model-checks tests]} machine-id invariant-id]
  (let [report (get-in artifact [:report :assurance :inductive machine-id
                                 invariant-id])
        ids (obligation-ids artifact machine-id invariant-id)
        inductive? (and (= :proven (:status report))
                        (seq ids)
                        (every? #(proven-result? % (get-in artifact [:proofs %]))
                                ids))
        checked (model-check-ref model-checks invariant-id)
        tested (tested-ref tests invariant-id)
        refuted (refuted-part model-checks invariant-id)
        open (when-not refuted (:assumes-unproven report))
        entry (cond-> {:kind :invariant}
                (seq ids) (assoc :obligations ids)
                (seq open) (assoc :reason :assumes-unproven :assumes-unproven open)
                checked (assoc :model-checked checked)
                tested (assoc :tested tested)
                refuted (merge refuted))]
    (assoc entry :status
           (status-of {:failed? (some? refuted)
                       :proven? (boolean inductive?)
                       :model-checked? (some? checked)
                       :tested? (some? tested)}))))

(defn- liveness-entry
  [model-checks tests id]
  (let [checked (model-check-ref model-checks id)
        tested (tested-ref tests id)
        refuted (refuted-part model-checks id)
        entry (cond-> {:kind :liveness}
                checked (assoc :model-checked checked)
                tested (assoc :tested tested)
                refuted (merge refuted))]
    (assoc entry :status (status-of {:failed? (some? refuted)
                                     :model-checked? (some? checked)
                                     :tested? (some? tested)}))))

(defn- with-expected
  "`entries` (law id -> entry) with the reason `expect` declares for each law
   among them that the machine expects violated."
  [expect entries]
  (reduce-kv (fn [acc id {:keys [reason]}]
               (cond-> acc (contains? acc id) (assoc-in [id :expected] {:reason reason})))
             entries
             expect))

(defn- machine-entries
  "A machine's invariant and liveness entries. Only that machine's own
   model-check result covers or refutes them: a law shared by two machines is
   not checked on one by the other's run. A law vacuous on this machine keeps
   no test here (`hive-domain.premise/tests-on`)."
  [artifact data [machine-id _]]
  (let [declared (get-in artifact [:domain :machines machine-id])
        {:keys [model-checks tests] :as data}
        (-> data
            (update :model-checks select-keys [machine-id])
            (update :tests #(premise/tests-on artifact machine-id %)))]
    [machine-id
     {:invariants (with-expected (:expect declared)
                    (into (sorted-map)
                          (map (fn [id] [id (invariant-entry artifact data machine-id id)]))
                          (:invariants declared)))
      :liveness (with-expected (:expect declared)
                  (into (sorted-map)
                        (map (fn [id] [id (liveness-entry model-checks tests id)]))
                        (:liveness declared)))}]))

(defn- certificates-of
  "Certificates by obligation id, for the proven results only."
  [artifact]
  (into (sorted-map) (proof/certificate-index artifact)))

(defn- base-bundle
  [artifact {:keys [module model-checks mutants tests seeds versions]}]
  (let [model-checks (into (sorted-map) model-checks)
        tests (or tests {})
        domain-spec (:domain artifact)]
    {:bundle/version bundle-version
     :lowering/version version/lowering
     :module (str module)
     :domain (:domain/id domain-spec)
     :domain-version (str (:domain/version domain-spec))
     :spec-hash (spec-hash domain-spec)
     :versions (into (sorted-map) versions)
     :laws (into (sorted-map)
                 (map #(law-entry artifact model-checks tests %))
                 (:laws artifact))
     :machines (into (sorted-map)
                     (map #(machine-entries artifact {:model-checks model-checks :tests tests} %))
                     (:machines artifact))
     :inductive (into (sorted-map) (get-in artifact [:report :assurance :inductive]))
     :certificates (certificates-of artifact)
     :model-checks model-checks
     :mutants (into (sorted-map) mutants)
     :seeds (vec seeds)}))

(defn- with-additions
  "`bundle` plus the optional keys `data` supplies, each only when non-empty."
  [bundle {:keys [conformance tools versions tla-refusals] recorded :failures}]
  (let [gaps (tools/version-gaps versions)
        extended (cond-> bundle
                   (seq conformance) (assoc :conformance (conformance/entries conformance))
                   (seq tools) (assoc :tools (into (sorted-map) tools))
                   (seq gaps) (assoc :version-gaps gaps)
                   (seq tla-refusals) (assoc :tla-refusals (vec tla-refusals))
                   (seq recorded) (assoc :failures (vec recorded)))
        failures (failure/failures extended)]
    (cond-> extended (seq failures) (assoc :failures failures))))

(defn- with-assurance
  "`bundle` with the `:assurance` report of `artifact`'s spec, when the spec has
   any subject at all. Recorded in the bundle so a bundle alone can be ruled
   on; `assurance-report` recomputes it from the spec on `verify`."
  [bundle artifact]
  (let [rows (:rows (assurance-report artifact bundle))]
    (cond-> bundle (seq rows) (assoc :assurance rows))))

(defn bundle
  "The evidence bundle of `artifact`, a compiled artifact after proof/prove!.

   `:module` names the module. Optional data, never searched for:
     `:model-checks` machine id -> `{:verdict :distinct-states :laws}`
     `:mutants`      machine id -> `mutant-report`
     `:tests`        law id -> `{:seeds :trials}`
     `:seeds`        the seeds of the whole run
     `:versions`     tool and kernel versions by keyword; a nil one is
                     recorded under `:version-gaps` with its reason
     `:conformance`  machine id -> a conformance result, as plain data
     `:tools`        tool id -> `{:status :ran|:unavailable :reason}`

   `:assurance` carries the per-subject report of what the spec requires and
   what this bundle reaches (`assurance-report`). `:failures` lists every
   failed or refused entry as a stable `{:subject :reason}` pair
   (`hive-domain.failure`). The hash binds the bundle to `(:domain artifact)`.
   Throws when the result does not conform to `Bundle`."
  [artifact data]
  (let [data (premise/earned artifact data)]
    (conforming
     (with-assurance (with-additions (base-bundle artifact data) data) artifact))))

;; -----------------------------------------------------------------------------
;; Currency and verification
;; -----------------------------------------------------------------------------

(defn status
  "The currency of `bundle` for `spec`: `:missing` when no bundle exists,
   `:stale` when its format version, lowering version or spec hash differs or
   it does not conform to the schema, else `:current`."
  [spec bundle]
  (let [present? (some? bundle)
        schema-valid? (and present? (valid? bundle))
        hash-matches? (and schema-valid? (version/current? bundle)
                           (= (spec-hash spec) (:spec-hash bundle)))]
    (decisions/bundle-currency hash-matches? present? schema-valid?)))

(defn- failed-conformance?
  [bundle]
  (boolean (some #(= :failed (:status %)) (vals (:conformance bundle)))))

(def ^:private open-reasons
  "Failure reasons of an obligation the kernel did not prove: the entry is
   honestly `:unproven`, which a bundle may say, and neither a refutation of
   the model nor a defect of it. `:kernel-error`, `:solver-budget` and
   `:timeout` are the resource stops: the kernel reached NO verdict (it raised,
   or ran out of a budget or of time), so the obligation stays open and is
   never read as a refused proof. Every other reason is a refutation, a run
   that gave no verdict or a tool that did not run, and fails `verify`."
  #{:not-inductive :assumes-unproven :kernel-refused :not-lowerable
    :kernel-error :solver-budget :timeout})

(def ^:private expected-reasons
  "Failure reasons that do not fail `verify`: a violation the spec declares
   expected, with a reason, and that the run found. The law stays `:failed`."
  #{:expected-violation})

(defn- established?
  "True when `bundle` has no entry, or at least one entry is `:proven`,
   `:model-checked` or `:tested`."
  [bundle]
  (let [statuses (map (comp :status peek) (entries bundle))]
    (or (empty? statuses) (boolean (some #{:proven :model-checked :tested} statuses)))))

(defn- verdict-reason
  "The reason `bundle` is not verified, first match wins. A requested TLA+
   emission refusal cannot verify the run, even with other evidence intact."
  [unsupported bad bundle failures assurance]
  (cond (seq unsupported) :unsupported
        (seq bad) :certificate-failed
        (failed-conformance? bundle) :conformance-failed
        (seq (:tla-refusals bundle)) :tla-refused
        (seq (remove (comp (some-fn open-reasons expected-reasons) :reason) failures))
        :failures
        (some #(= :fail (:verdict %)) assurance) :below-assurance
        (some #(= :stale (:verdict %)) assurance) :assurance-stale
        (not (established? bundle)) :nothing-established
        :else :verified))

(defn run-verdict
  "What a freshly written `bundle` establishes, by the rule `verify` applies,
   without re-checking certificates through a kernel: `:verified`, or the
   reason it is not. `:unsupported` (a status its data, or given a `spec` its
   declaration, does not support),
   `:conformance-failed`, `:failures` (a failure other than an open obligation:
   a refuted law, an unjustified surviving mutant, a run with no verdict, an
   unavailable tool), `:below-assurance` (a subject whose declared `:assurance`
   it does not reach), `:assurance-stale` (made under another lowering version,
   or given a `spec` it is not `:current` or `:missing` for) or
   `:nothing-established` (entries, none `:proven`, `:model-checked` or
   `:tested`). Open obligations alone (`:not-inductive`, `:assumes-unproven`,
   `:kernel-refused`, `:not-lowerable`) leave it `:verified`. The `prove` task exits 0 only on
   `:verified`.

   The assurance verdicts are read from `:assurance`, the report `bundle`
   recorded; a subject that declared no requirement never fails. Given `spec`,
   the report is recomputed from it, and a bundle that is not `:current` for
   that spec answers `:assurance-stale` before any row is read.

   TRUST: this is for a bundle the same process has just built. No certificate
   is checked, so it never says that an imported bundle is proven: a bundle read
   from a file, or received, needs `verify`, which replays every certificate
   through the kernel. Without `spec` the bundle is also judged by itself: what
   a certificate states (`:prop`) and `:assumes`, an entry's list of
   `:obligations`, and the `:kind` of a plain law are believed (a plain law
   whose row has no kind is never `:proven`; a liveness law relabelled as an
   invariant is not seen). With `spec` they are compared with the declaration,
   and a forged certificate that states the right theorem still passes."
  ([bundle] (run-verdict nil bundle))
  ([spec bundle]
   (let [spec (or (:domain spec) spec)]
     (if (or (not (version/current? bundle))
             (and spec (not= :current (status spec bundle))))
       :assurance-stale
       (verdict-reason (cond-> (audit bundle)
                         spec (into (declaration-mismatches spec bundle)))
                       {} bundle (failure/failures bundle)
                       (if spec
                         (:rows (assurance-report spec bundle))
                         (:assurance bundle)))))))

(defn verify
  "Re-check `bundle` against `artifact`'s current spec through `backend`'s
   kernel (`{:verify f}`); no proof is ever searched for.

   Fails (`:ok? false`) when the bundle is not `:current` for the artifact's
   spec (`:reason :stale` or `:missing`, no certificate is looked at), when a
   status is not supported by the bundle's data (`:unsupported`), when a
   certificate is not `:valid` under `proof/reverify` (`:certificate-failed`,
   with `:failed`), when a recorded conformance run failed
   (`:conformance-failed`), when the bundle holds a failure other than an
   open obligation: a refuted law, a surviving mutant, a run with no verdict,
   an unavailable tool (`:failures`), when a subject is below the `:assurance`
   level its declaration requires (`:below-assurance`, with the failing rows
   under `:below`), when the record it carries was made for another spec
   (`:assurance-stale`), or when it has entries and none of them is `:proven`,
   `:model-checked` or `:tested` (`:nothing-established`).
   `:failures` carries the bundle's stable `{:subject :reason}` pairs.

   The report is recomputed from the artifact's own spec on every call, so a
   hand-edited `:assurance` record never decides the verdict; `:assurance`
   carries that recomputed report."
  [artifact backend bundle]
  (let [currency (status (:domain artifact) bundle)]
    (if (not= :current currency)
      {:ok? false :reason currency :certificates {} :unsupported []}
      (let [unsupported (into (audit bundle)
                              (declaration-mismatches (:domain artifact) bundle))
            assurance (:rows (assurance-report artifact bundle))
            checked (proof/reverify artifact backend (:certificates bundle))
            bad (into (sorted-map) (remove (comp #{:valid} val)) checked)
            failures (failure/failures bundle)
            reason (verdict-reason unsupported bad bundle failures assurance)]
        (cond-> {:ok? (= :verified reason)
                 :reason reason
                 :certificates checked
                 :unsupported unsupported
                 :assurance assurance
                 :failures failures}
          (seq bad) (assoc :failed bad)
          (= :below-assurance reason)
          (assoc :below (filterv #(= :fail (:verdict %)) assurance)))))))

;; -----------------------------------------------------------------------------
;; Report
;; -----------------------------------------------------------------------------

(defn- law-ids-with
  [bundle wanted]
  (->> (:laws bundle) (filter #(= wanted (:status (val %)))) (map key) sorted-vec))

(defn fill-report
  "`artifact` with `[:report :assurance :proven]`, `:model-checked` and
   `:inductive` set from `bundle`'s entries alone. A law is listed under
   `:proven` only when its entry carries a certificate."
  [artifact bundle]
  (-> artifact
      (assoc-in [:report :assurance :proven] (law-ids-with bundle :proven))
      (assoc-in [:report :assurance :model-checked]
                (law-ids-with bundle :model-checked))
      (assoc-in [:report :assurance :inductive] (:inductive bundle))))

;; Every contract is declared once, in the block at the end of this namespace.

;; -----------------------------------------------------------------------------
;; File
;; -----------------------------------------------------------------------------

(defn bundle-file
  "The file a module's bundle lives in, under its output directory `dir`."
  [dir module-name]
  (io/file dir (str module-name ".evidence.edn")))

(defn- ordered
  [value]
  (let [by-text #(compare (pr-str %1) (pr-str %2))]
    (walk/postwalk
     (fn [x]
       (cond (map? x) (into (sorted-map-by by-text) x)
             (set? x) (into (sorted-set-by by-text) x)
             :else x))
     value)))

(defn write!
  "Write `bundle` to `file` as EDN in a stable order and return the path.
   Refuses a bundle that does not conform to the schema."
  [file bundle]
  (conforming bundle)
  (binding [*print-namespace-maps* false]
    (fs/write-text! (io/file file) (fs/pprint-str (ordered bundle)))))

(defn read
  "The bundle stored in `file`, or nil when there is none. A file that does not
   parse or conform throws."
  [file]
  (let [file (io/file file)]
    (when (.isFile file)
      (let [bundle (try (edn/read-string (slurp file))
                        (catch Exception e
                          (throw (ex-info "Evidence bundle is not EDN"
                                          {:error :hive-domain.evidence/unreadable
                                           :file (str file)} e))))]
        (when-let [errors (explain bundle)]
          (throw (ex-info "Evidence bundle does not conform"
                          {:error :hive-domain.evidence/invalid
                           :file (str file) :errors errors})))
        bundle))))

(m/=> valid? [:=> [:cat :any] :boolean])
(m/=> explain [:=> [:cat :any] [:maybe [:vector :map]]])
(m/=> canonical-form [:=> [:cat :any] :string])
(m/=> sha256 [:=> [:cat :string] [:re #"sha256:[0-9a-f]{64}"]])
(m/=> spec-hash [:=> [:cat :map] [:re #"sha256:[0-9a-f]{64}"]])
(m/=> audit [:=> [:cat :map] [:vector :map]])
(m/=> expectation-mismatches [:=> [:cat [:maybe :map] :map] [:vector :map]])
(m/=> declaration-mismatches [:=> [:cat :map :map] [:vector :map]])
(m/=> strength [:=> [:cat :any] [:int {:min 0 :max 3}]])
(m/=> verdict-reason [:=> [:cat :any :any :map [:maybe [:sequential :map]]
                          [:maybe [:sequential :map]]]
                     [:enum :verified :unsupported :certificate-failed
                      :conformance-failed :failures :below-assurance
                      :assurance-stale :nothing-established]])
(m/=> mutant-report [:function
                     [:=> [:cat :map [:sequential :map]] MutantReport]
                     [:=> [:cat :map [:sequential :map] [:sequential :map]] MutantReport]
                     [:=> [:cat :map [:sequential :map] [:sequential :map]
                           [:sequential :map]] MutantReport]
                     [:=> [:cat :map [:sequential :map] [:sequential :map]
                           [:sequential :map] [:maybe :map]] MutantReport]])
(m/=> assurance-report [:=> [:cat [:maybe :map] [:maybe :map]] :map])
(m/=> assurance-failures [:=> [:cat :map] [:vector :map]])
(m/=> run-verdict [:function
                   [:=> [:cat :map]
                    [:enum :verified :unsupported :conformance-failed :failures
                     :below-assurance :assurance-stale :nothing-established]]
                   [:=> [:cat [:maybe :map] :map]
                    [:enum :verified :unsupported :conformance-failed :failures
                     :below-assurance :assurance-stale :nothing-established]]])
(m/=> bundle [:=> [:cat :map :map] Bundle])
(m/=> status [:=> [:cat :map [:maybe :map]] [:enum :current :stale :missing]])
(m/=> verify [:=> [:cat :map :map [:maybe :map]] :map])
(m/=> fill-report [:=> [:cat :map :map] :map])
(m/=> bundle-file [:=> [:cat :any :string] [:fn #(instance? java.io.File %)]])
(m/=> write! [:=> [:cat :any :map] :string])
(m/=> read [:=> [:cat :any] [:maybe :map]])
