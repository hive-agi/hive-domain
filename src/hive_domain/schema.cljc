(ns hive-domain.schema
  "Malli schema for the normalized, portable DomainSpec IR."
  (:require [hive-domain.expr :as expr]
            [malli.core :as m]
            [hive-domain.declared :as declared]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def Expression
  [:fn {:error/message "must be a hive-domain expression AST"}
   expr/expression?])

(def FlowLevel
  "One flow level of the domain lattice: a plain keyword other than `:any`,
   which names the wildcard of a declassification edge."
  [:and :keyword [:not= :any]])

(def EdgeLevel
  "One end of a declassification edge: a flow level, or `:any`."
  :keyword)

(def Lattice
  "The flow levels of a domain, lowest first. A level is a plain keyword other
   than `:any` and appears once; an unlabelled variable is as low as the first
   entry."
  [:and
   [:vector {:min 2} FlowLevel]
   [:fn {:error/message "must be distinct flow levels"} #(apply distinct? %)]])

(def Variable
  "A variable a flow statement may name: a state field keyword,
   `[:input <field>]` for an input field, or `[:input]` and `[:state]` for a
   whole record whose fields cannot be listed. Spelled as tuples so a
   generator produces a variable and not arbitrary EDN, which `:any` would."
  [:or :keyword [:tuple [:= :input] :keyword] [:tuple [:enum :input :state]]])

(def Declassification
  "The justification of a flow that lowers a level. `{:reason ...}`
   declassifies every flow of its subject; an `{:from :to :reason}` map, or a
   vector of them, declassifies one edge each, `:from` and `:to` being levels
   or `:any`. A generator produces at most four edges; validation is
   unbounded."
  [:or
   [:map {:closed true} [:reason [:string {:min 1}]]]
   [:map {:closed true} [:from EdgeLevel] [:to EdgeLevel] [:reason [:string {:min 1}]]]
   [:vector {:min 1 :gen/max 4}
    [:map {:closed true} [:from EdgeLevel] [:to EdgeLevel] [:reason [:string {:min 1}]]]]])

(def Derives
  "Declared dependencies: an updated state field to the variables it may be
   derived from. A variable is a state field keyword, or `[:input <field>]`
   for an input field. A generator produces at most four updated fields of at
   most four variables each; validation is unbounded."
  [:map-of {:gen/max 4} :keyword [:set {:gen/max 4} Variable]])

(def AssuranceLevel
  "How strong the evidence behind a subject must be.

   `:tested` is the default when a subject declares no `:assurance`; below it
   lies `:unproven` (and `:failed`), which is no evidence at all. An
   `:assurance` is a REQUIREMENT, not a claim: the stamp an evidence bundle
   reaches is compared against it by `hive-domain.evidence/assurance-report`."
  [:enum :tested :model-checked :proven])

(def TypeDef
  "`:flow/level` labels the type as a whole; `:flow/fields` labels one field
   of it, which is the finer and preferred spelling for a record type."
  [:map {:closed true}
   [:schema :any]
   [:flow/level {:optional true} FlowLevel]
   [:flow/fields {:optional true} [:map-of :keyword FlowLevel]]
   [:declassify {:optional true} Declassification]
   [:doc {:optional true} :string]
   [:wire {:optional true} :map]])

(def MethodDef
  "One dispatch method: an argument-type signature and what it produces.

   `:signature` is positional — `[:a/x :a/y]` is a two-argument method whose
   dispatch considers BOTH argument types."
  [:map {:closed true}
   [:signature [:vector {:min 1} :qualified-keyword]]
   [:output :qualified-keyword]
   [:handler {:optional true} :symbol]
   [:law {:optional true} :qualified-keyword]
   [:declassify {:optional true} Declassification]
   [:doc {:optional true} :string]])

(def OperationDef
  "An operation is one or more dispatch methods, tried in DECLARATION ORDER \u2014
   the first method whose signature accepts the arguments wins, so a method set
   is never ambiguous and two methods may not share a signature.

   Ergonomic `{:input t :output o :handler h :law l :assurance a}` input is
   lowered to a single method by `hive-domain.core/normalize`; this is the
   closed IR. `:assurance` is the evidence level the operation requires of its
   laws (default `:tested`). `:declassify` covers every transition of every
   machine that commands the operation; normalize copies it onto the operation
   and its methods. An operation or method takes no `:derives`: only a
   transition's is checked, so the closed map refuses one elsewhere."
  [:map {:closed true}
   [:methods [:vector {:min 1} MethodDef]]
   [:assurance {:optional true} AssuranceLevel]
   [:declassify {:optional true} Declassification]
   [:doc {:optional true} :string]])

(def LawDef
  "For :leads-to, :when is the required antecedent and :assert its eventual
   consequence. For :always-eventually, the state assertion must recur.

   Temporal laws can request a ranking proof with :variant (a natural-valued
   state Expr). Without explicit fairness the emitters assume WF(Next): the
   :helpful set must be ALL transitions (default). With explicit fairness,
   :helpful must name one weakly or strongly fair transition with ONE input
   (default: the fair transitions). Its guard must hold throughout the pending
   region, not merely alternate with another guard. A helpful move must change
   state there. Unsupported hints leave the temporal check in place.

   `:assurance` is the evidence level the law requires (default `:tested`)."
  [:and
   [:map {:closed true}
    [:kind [:enum :relation :invariant :liveness :leads-to :always-eventually]]
    [:params [:map-of :keyword :qualified-keyword]]
    [:when {:optional true} Expression]
    [:assert Expression]
    [:variant {:optional true} Expression]
    [:helpful {:optional true} [:set {:min 1} :qualified-keyword]]
    [:targets [:set [:enum :sample :ansatz :stateful :recife]]]
    [:doc {:optional true} :string]
    ;; Requirement ids this law establishes. Traced and hashed, never lowered.
    [:satisfies {:optional true} [:vector :string]]
    ;; The transition (and input) this law is a step property of. Checked
    ;; against the guard, hashed, never lowered.
    [:checked-on {:optional true} [:map {:closed true}
                                   [:transition :qualified-keyword]
                                   [:input {:optional true} :any]]]
    ;; The evidence level this law requires. A claim of the source, not of a
    ;; run: a bundle's stamp is compared against it, hashed with the law.
    [:assurance {:optional true} AssuranceLevel]]
   [:fn {:error/message ":leads-to requires a :when antecedent"}
    (fn [law] (or (not= :leads-to (:kind law)) (some? (declared/premise law))))]
   [:fn {:error/message ":checked-on is allowed only on a :relation law"}
    (fn [law] (or (= :relation (:kind law)) (not (contains? law :checked-on))))]])

(def MachineCommand
  [:map {:closed true}
   [:input :qualified-keyword]
   [:operation :qualified-keyword]
   [:doc {:optional true} :string]])

(def TransitionDef
  "Closed portable transition declaration over finite typed input and whole-state values.

   `:assurance` is the evidence level the transition requires (default
   `:tested`)."
  [:map {:closed true}
   [:id :qualified-keyword]
   [:state :qualified-keyword]
   [:input :qualified-keyword]
   [:input-domain [:vector {:min 1} :any]]
   [:state-domain {:optional true} [:vector {:min 1} :any]]
   [:guard Expression]
   [:updates [:map-of :keyword Expression]]
   [:derives {:optional true} Derives]
   [:declassify {:optional true} Declassification]
   [:fairness {:optional true} [:enum :weak :strong]]
   [:assurance {:optional true} AssuranceLevel]])

(def ExpectedViolation
  "A declared, reasoned expected violation of one law: the only verdict is
   `:violated`, and the reason is required and not blank."
  [:map {:closed true}
   [:verdict [:enum :violated]]
   [:reason [:string {:min 1}]]])

(def MachineDef
  "`:terminal`, when declared, is a state predicate: the machine may stop in a
   state where it holds. Without it the machine never stops, so every
   reachable state with no enabled move is a deadlock.

   `:flow/level` is the level of the state variables themselves, used for a
   state field that declares none of its own. A machine's `:declassify` covers
   every flow of its transitions, which is the place for a reason that holds
   for the whole machine rather than for one edge.

   `:expect` declares a law of the machine's own `:invariants` or `:liveness`
   that the model violates on purpose (a documented defect it reproduces),
   with the `:reason`. The law is still `:failed` when the violation is found,
   never a pass; the module is not red for it, and it is red when the
   violation is NOT found."
  [:map {:closed true}
   [:state :qualified-keyword]
   [:flow/level {:optional true} FlowLevel]
   [:declassify {:optional true} Declassification]
   [:state-domain {:optional true} [:vector {:min 1} :any]]
   [:initial :any]
   [:commands [:map-of :keyword MachineCommand]]
   [:transitions {:optional true} [:map-of :qualified-keyword TransitionDef]]
   [:invariants [:sequential :qualified-keyword]]
   [:liveness [:sequential :qualified-keyword]]
   [:terminal {:optional true} Expression]
   [:expect {:optional true} [:map-of :qualified-keyword ExpectedViolation]]
   [:doc {:optional true} :string]])

(defn transition-valid?
  "True when an inert transition's input reference, finite domain and Exprs
   satisfy its closed Malli declaration schema."
  [transition]
  (m/validate TransitionDef transition))

(defn transition-explain
  "Malli explanation for a malformed transition declaration, else nil."
  [transition]
  (m/explain TransitionDef transition))

(def DomainSpec
  "A domain spec. `:flow/lattice`, when declared, orders the levels a
   `:flow/level` may name, lowest first; a spec declaring no lattice is
   unlabelled and passes the flow checks unchanged."
  [:map {:closed true}
   [:domain/id :qualified-keyword]
   [:domain/version :string]
   [:flow/lattice {:optional true} Lattice]
   [:types [:map-of :qualified-keyword TypeDef]]
   [:operations [:map-of :qualified-keyword OperationDef]]
   [:laws [:map-of :qualified-keyword LawDef]]
   [:machines [:map-of :qualified-keyword MachineDef]]
   [:metadata {:optional true} :map]])

(defn valid?
  "True when a normalized domain conforms to DomainSpec's structural shape."
  [domain]
  (m/validate DomainSpec domain))

(defn explain
  "Malli explanation for a malformed normalized domain, else nil."
  [domain]
  (m/explain DomainSpec domain))
