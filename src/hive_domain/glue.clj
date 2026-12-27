(ns hive-domain.glue
  "A closed mapping from machine steps to effect obligations. Preview
   interprets the checked machine; it never receives a transport."
  (:require [hive-domain.machine :as machine]
            [hive-domain.transition :as transition]
            [malli.core :as m]
            [hive-domain.evidence :as evidence]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private Table
  [:map {:closed true}
   [:machine :qualified-keyword]
   [:spec-hash :string]
   [:bindings [:vector :any]]])

(def ^:private BindingRow
  [:map {:closed true}
   [:transition :qualified-keyword]
   [:direction [:enum :command :observation :internal]]
   [:effect [:or [:= :pure] :qualified-keyword]]])

(defn- refuse! [machine reason site]
  (throw (ex-info (str "Invalid glue for " machine ": " (name reason) " " (pr-str site))
                  (merge {:error ::invalid :reason reason :machine machine} site))))

(defn- check-shape! [machine schema value site]
  (when-let [problem (m/explain schema value)]
    (refuse! machine :bad-shape (assoc site :paths (mapv :in (:errors problem))))))

(defn- checked-row [spec machine index row]
  (let [id (:transition row)
        site {:transition id :index index}]
    (check-shape! machine BindingRow row site)
    (let [rule (get-in spec [:machines machine :transitions id])
          output (get-in spec [:metadata :proto/transition-outputs machine id])]
      (when-not rule (refuse! machine :extra site))
      (when-not (contains? (:types spec) output)
        (refuse! machine :unknown-output (assoc site :output output)))
      [id {:direction (:direction row) :effect (:effect row)
           :input (:input rule) :output output}])))

(defn- rows [spec {:keys [machine bindings]}]
  (let [rules (get-in spec [:machines machine :transitions])
        entries (reduce-kv
                 (fn [acc i row]
                   (let [[id entry] (checked-row spec machine i row)]
                     (when (contains? acc id)
                       (refuse! machine :duplicate {:transition id :index i}))
                     (assoc acc id entry)))
                 (sorted-map) bindings)]
    (when-let [missing (first (remove #(contains? entries %) (sort (keys rules))))]
      (refuse! machine :missing {:transition missing}))
    entries))

(defn- plan [spec {:keys [machine spec-hash] :as table}]
  (check-shape! machine Table table {})
  (when-not (get-in spec [:machines machine]) (refuse! machine :unknown-machine {}))
  ;; Report changed RPCs by id before checking currency of the whole spec.
  (let [entries (rows spec table)
        {:keys [stamp transitions]} (machine/expansion 'GluePreview {:domain spec :machine machine} nil)
        expected (:declaration-hash stamp)
        mapping (mapv (fn [[id row]] [id (:direction row) (:effect row)]) entries)
        binding-hash (evidence/sha256 (evidence/canonical-form [:glue/binding-v1 machine mapping]))]
    (when-not (= expected spec-hash)
      (refuse! machine :stale {:expected expected :actual spec-hash}))
    {:manifest {:machine machine :spec-hash expected :binding-hash binding-hash :transitions entries}
     :initial (get-in spec [:machines machine :initial])
     :rules transitions}))

(defn manifest
  "Validate a literal binding vector before indexing. Returns only schema refs,
   direction and effect per transition, not rules, code or proof stamps."
  [spec table]
  (:manifest (plan spec table)))

(defn fire
  "Evaluate a derived plan without I/O or state ownership. An out-of-domain
   step result (including an update fault) is a refusal with no effects."
  [{:keys [rules manifest]} state id input]
  (if-let [rule (and (qualified-keyword? id) (get rules id))]
    (let [next-state (transition/step rule state input)
          effect (get-in manifest [:transitions id :effect])]
      (if (and next-state (transition/in-state-domain? rule next-state))
        {:ok next-state :effects (if (= :pure effect) [] [effect])}
        {:error :refused :transition id :effects []}))
    {:error :unknown-transition :transition id :effects []}))

(defn- difference [path expected actual]
  (when-not (= expected actual)
    (if (and (map? expected) (map? actual))
      (let [expected (into {} expected) actual (into {} actual)]
        (some (fn [k]
                (let [p (conj path k)]
                  (cond
                    (not (contains? expected k)) {:path p :unexpected (get actual k)}
                    (not (contains? actual k)) {:path p :expected (get expected k) :missing? true}
                    :else (difference p (get expected k) (get actual k)))))
              (sort-by pr-str (into (set (keys expected)) (keys actual)))))
      {:path path :expected expected :actual actual})))

(defn derive-plan
  "Derive exclusively from the compiled spec and reviewed glue table. If a
   projection is supplied, compare all its content, then discard it."
  ([spec table] (plan spec table))
  ([spec table projection]
   (let [{:keys [manifest] :as checked} (plan spec table)
         ;; Diagnose rows before the redundant binding digest.
         diff (or (difference [:transitions] (:transitions manifest) (:transitions projection))
                  (difference [] manifest projection))]
     (when diff
       (let [[root id field] (:path diff)]
         (refuse! (:machine manifest) :manifest-mismatch
                  (assoc diff :transition (when (= root :transitions) id)
                              :field (if (= root :transitions) (or field :row) root)))))
     checked)))

(defn- preview-plan [checked]
  {:initial (:initial checked) :manifest (:manifest checked) :fire (partial fire checked)})

(defn preview
  "Preview shape and model behavior from the reviewed table. An optional
   projection is compared against the independent derivation. Preview does
   not validate mapping intent or wiring and cannot authorize dispatch."
  ([spec table] (preview-plan (derive-plan spec table)))
  ([spec table projected] (preview-plan (derive-plan spec table projected))))

(defmacro defglue
  "Define a preview from a literal compiled spec and literal table. Validation
   runs during expansion; no lookup or evaluation of caller code or handlers.
   In .cljc, literals are checked after the stock reader selects its branch;
   the macro cannot inspect reader conditionals the reader already discarded."
  [sym spec table]
  (when-not (simple-symbol? sym) (refuse! (:machine table) :invalid-name {:name sym}))
  (manifest spec table)
  `(def ~(with-meta sym nil) (preview '~spec '~table)))
