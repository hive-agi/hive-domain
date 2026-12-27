(ns hive-domain.flow-test
  "Information flow: a level may not leak downward without a reason, and an
   update declares what it is derived from."
  (:require [clojure.walk :as walk]
            [hive-domain.core :as domain]
            [hive-domain.flow :as flow]
            [hive-domain.schema :as schema]
            #?(:clj  [clojure.test :refer [deftest is testing]]
               :cljs [cljs.test :refer-macros [deftest is testing]])
            [malli.core :as m]
            [malli.generator :as mg]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private lattice [:public :personal :secret])

(def ^:private empty-record
  {:flow.record/public "" :flow.record/personal "" :flow.record/secret ""})

(def ^:private copy-transition
  [:machines :flow/machine :transitions :flow/copy])

(defn- spec
  "A machine whose one transition copies the state field `source` into
   `target`. `extra` is merged into the transition, so a test declares
   `:derives` and `:declassify` without restating the machine."
  ([source target] (spec source target nil))
  ([source target extra]
   {:domain/id :flow/v1
    :domain/version "0.1.0"
    :flow/lattice lattice
    :types {:flow/record {:schema [:map [:flow.record/public :string]
                                     [:flow.record/personal :string]
                                     [:flow.record/secret :string]]
                          :flow/fields {:flow.record/public :public
                                        :flow.record/personal :personal
                                        :flow.record/secret :secret}}
            :flow/message {:schema [:map [:flow.message/text :string]]}}
    :operations {}
    :laws {}
    :machines
    {:flow/machine
     {:state :flow/record
      :initial empty-record
      :state-domain [empty-record]
      :commands {}
      :invariants []
      :liveness []
      ;; one state, unchanged by its only move: a dead end accepted as the end
      :terminal true
      :transitions
      {:flow/copy
       (merge {:id :flow/copy
               :state :flow/record
               :input :flow/message
               :input-domain [{:flow.message/text "input"}]
               :state-domain [empty-record]
               :guard true
               :updates {target [:get [:var :state] source]}}
              extra)}}}}))

(def copy-personal-into-public
  "The machine under test: a `:personal` field copied into a `:public` one."
  (spec :flow.record/personal :flow.record/public))

(def declassified
  (spec :flow.record/personal :flow.record/public
        {:derives {:flow.record/public #{:flow.record/personal}}
         :declassify {:reason "the display name is published verbatim"}}))

(deftest dependencies-carry-both-explicit-and-implicit-reads
  (let [dependencies
        (flow/dependencies
         {:guard [:= [:get [:var :state] :flow.record/secret] "x"]
          :updates {:flow.record/public [:literal "public"]
                    :flow.record/personal [:get [:var :state] :flow.record/personal]}})]
    (testing "every updated variable is a key, even one its expression reads
              nothing for"
      (is (= #{:flow.record/public :flow.record/personal} (set (keys dependencies)))))
    (testing "the guard is an implicit dependency of EVERY update"
      (is (contains? (get dependencies :flow.record/public) :flow.record/secret))
      (is (contains? (get dependencies :flow.record/personal) :flow.record/secret)))
    (testing "an update expression contributes its own read as an explicit one"
      (is (contains? (get dependencies :flow.record/personal)
                     :flow.record/personal)))
    (testing "with no field map, a whole-record read still records the record"
      (is (= #{[:state]}
             (get (flow/dependencies
                   {:guard [:= [:var :state] empty-record]
                    :updates {:flow.record/public [:literal "public"]}})
                  :flow.record/public))))))

(deftest an-input-read-is-a-distinct-variable
  (is (= #{[:input :flow.message/text]}
         (get (flow/dependencies
               {:guard true
                :updates {:flow.record/public
                          [:get [:var :input] :flow.message/text]}})
              :flow.record/public))))

(deftest a-personal-field-copied-into-a-public-one-is-refused
  (let [violations (flow/flow-violations copy-personal-into-public)
        unlawful (first (filter #(= :unlawful-flow (:reason %)) violations))
        undeclared (first (filter #(= :undeclared-dependency (:reason %)) violations))]
    (testing "the downward copy is unlawful"
      (is (= :flow.record/personal (:source unlawful)))
      (is (= :personal (:source-level unlawful)))
      (is (= :flow.record/public (:target unlawful)))
      (is (= :public (:target-level unlawful)))
      (is (= :update (:via unlawful)))
      (is (= [:flow/machine :transition :flow/copy :updates :flow.record/public]
             (:subject unlawful)))
      (is (re-find #"personal.*public" (:message unlawful))))
    (testing "and the dependency it was never told about is refused by itself"
      (is (= :flow.record/personal (:source undeclared)))
      (is (= :flow.record/public (:target undeclared)))
      (is (= :update (:via undeclared))))))

(deftest a-refused-domain-is-refused-by-check-and-by-compile
  (let [checked (domain/check copy-personal-into-public)
        reasons (into #{} (map :reason) (:errors checked))]
    (is (false? (:valid? checked)))
    (is (contains? reasons :unlawful-flow))
    (is (contains? reasons :undeclared-dependency))
    (testing "every flow error is kind :flow and names its subject"
      (is (every? #(= :flow (:kind %)) (:errors checked)))
      (is (every? #(vector? (:subject %)) (:errors checked)))))
  (testing "compile names every violation instead of reporting success"
    (let [data (try (domain/compile-domain copy-personal-into-public)
                    (catch #?(:clj Exception :cljs :default) e (ex-data e)))
          reasons (into #{} (map :reason) (:errors data))]
      (is (= :hive-domain/invalid (:error data)))
      (is (contains? reasons :unlawful-flow))
      (is (contains? reasons :undeclared-dependency))
      (testing "and the message names the first one"
        (is (re-find #"unlawful-flow|undeclared-dependency"
                     (ex-message (try (domain/compile-domain copy-personal-into-public)
                                      (catch #?(:clj Exception :cljs :default) e e)))))))))

(deftest the-same-copy-declassified-compiles-and-is-reported
  (is (= [] (flow/flow-violations declassified)))
  (is (true? (:valid? (domain/check declassified))))
  (let [artifact (domain/compile-domain declassified)]
    (is (= :compiled (get-in artifact [:report :status])))
    (testing "the report lists the declassification, its levels and its reason"
      (is (= [{:from :any
               :to :any
               :reason "the display name is published verbatim"
               :subject [:machine :flow/machine :transition :flow/copy]}]
             (get-in artifact [:report :flow :declassifications]))))
    (testing "and the lattice the domain ordered its levels by"
      (is (= lattice (get-in artifact [:report :flow :lattice]))))))

(deftest a-declassification-names-one-edge-when-it-can
  (let [per-edge (conj copy-transition :declassify)]
    (testing "an edge from the level it leaves to the one it enters covers it"
      (is (= [] (flow/flow-violations
                 (assoc-in declassified per-edge
                           [{:from :personal :to :public :reason "digest only"}])))))
    (testing "an edge to any other level does not cover it"
      (is (= [:unlawful-flow]
             (mapv :reason
                   (flow/flow-violations
                    (assoc-in declassified per-edge
                              [{:from :personal :to :secret :reason "narrower"}]))))))
    (testing "`:any` is a wildcard on either side"
      (is (= [] (flow/flow-violations
                 (assoc-in declassified per-edge
                           [{:from :any :to :public :reason "anything publishing"}])))))))

(deftest a-guard-on-a-secret-deciding-a-public-update-is-refused
  (let [updates (conj copy-transition :updates)
        guard (conj copy-transition :guard)
        guarded (-> (spec :flow.record/personal :flow.record/public
                          {:derives {:flow.record/public #{:flow.record/secret}}})
                    ;; The update reads nothing at all: only the guard decides,
                    ;; which is the implicit flow on its own.
                    (assoc-in updates {:flow.record/public [:literal "public"]})
                    (assoc-in guard
                              [:= [:get [:var :state] :flow.record/secret] "settled"]))
        violations (flow/flow-violations guarded)
        violation (first violations)]
    (is (= [:unlawful-flow] (mapv :reason violations)))
    (is (= :flow.record/secret (:source violation)))
    (is (= :secret (:source-level violation)))
    (is (= :flow.record/public (:target violation)))
    (is (= :guard (:via violation)))
    (is (re-find #"secret.*public" (:message violation)))
    (is (false? (:valid? (domain/check guarded))))
    (testing "compile refuses before any report"
      (is (thrown? #?(:clj clojure.lang.ExceptionInfo :cljs cljs.core/ExceptionInfo)
                   (domain/compile-domain guarded))))
    (testing "a declassification on the guard's own flow clears it"
      (is (= [] (flow/flow-violations
                 (assoc-in guarded (conj copy-transition :declassify)
                           {:reason "settlement is a public fact"})))))))

(deftest an-undeclared-dependency-is-refused
  (let [derives (conj copy-transition :derives)
        upward (spec :flow.record/public :flow.record/secret)
        declared (assoc-in upward derives
                           {:flow.record/secret #{:flow.record/public}})]
    (testing "a public field read by a secret update is not a downward flow, so
              only the missing declaration is refused"
      (is (= [:undeclared-dependency] (mapv :reason (flow/flow-violations upward))))
      (is (= [] (flow/flow-violations declared))))
    (testing "a declaration the transition does not update is refused too"
      (let [stray (assoc-in declared derives
                           {:flow.record/secret #{:flow.record/public}
                            :flow.record/personal #{}})]
        (is (= [{:kind :flow
                 :reason :stray-derives
                 :subject [:flow/machine :transition :flow/copy :derives]
                 :field :flow.record/personal
                 :message (str ":derives names :flow.record/personal,"
                               " which the transition does not update")}]
               (flow/flow-violations stray)))))))

(deftest a-level-outside-the-lattice-is-refused
  (testing "on a field"
    (let [violations (flow/flow-violations
                      (assoc-in copy-personal-into-public
                                [:types :flow/record :flow/fields :flow.record/public]
                                :restricted))
          unknown (first (filter #(= :unknown-level (:reason %)) violations))]
      (is (some? unknown))
      (is (= :restricted (:target-level unknown)))
      (testing "an unrankable level cannot also be judged, so no flow error
                is claimed for it"
        (is (empty? (filter #(= :unlawful-flow (:reason %)) violations))))
      (is (false? (:valid? (domain/check
                            (assoc-in copy-personal-into-public
                                      [:types :flow/record :flow/fields :flow.record/public]
                                      :restricted)))))))
  (testing "and on a machine's own level"
    (is (some #(= :unknown-level (:reason %))
              (flow/flow-violations
               (assoc-in copy-personal-into-public
                         [:machines :flow/machine :flow/level]
                         :restricted)))))
  (testing "a level with no lattice at all has nothing to be ordered by"
    (let [lattice-free (dissoc copy-personal-into-public :flow/lattice)]
      (is (= [:no-lattice] (mapv :reason (flow/flow-violations lattice-free)))))))

(deftest an-unlabelled-machine-is-not-checked
  (let [elsewhere
        (-> copy-personal-into-public
            (assoc-in [:machines :flow/machine :transitions :flow/copy :derives]
                      {:flow.record/public #{:flow.record/personal}})
            (assoc-in [:machines :flow/machine :transitions :flow/copy :declassify]
                      {:reason "public digest"})
            (assoc-in [:machines :flow/other]
                      {:state :flow/message
                       :initial {:flow.message/text ""}
                       :state-domain [{:flow.message/text ""}]
                       :commands {}
                       :invariants []
                       :liveness []
                       :transitions
                       {:flow/noop
                        {:id :flow/noop
                         :state :flow/message
                         :input :flow/message
                         :input-domain [{:flow.message/text ""}]
                         :state-domain [{:flow.message/text ""}]
                         ;; reads a field of a type the lattice never labels
                         :guard [:= [:get [:var :state] :flow.message/text] ""]
                         :updates {:flow.message/text [:literal ""]}}}}))]
    (testing "the labelled machine is clean, so whatever is left belongs to
              the unlabelled one"
      (is (= [] (flow/flow-violations elsewhere))))))

(deftest an-unlabelled-field-is-the-lowest-level
  (testing "a field the lattice never labels accepts any flow"
    (let [unlabelled (assoc-in (spec :flow.record/secret :flow.record/public)
                               [:types :flow/record :flow/fields] {})]
      (is (empty? (filter #(= :unlawful-flow (:reason %))
                          (flow/flow-violations unlabelled)))))))

(deftest a-machine-level-labels-the-fields-that-declare-none
  (let [secret-state (-> (spec :flow.record/public :flow.record/secret)
                         (assoc-in [:types :flow/record :flow/fields] {})
                         (assoc-in [:machines :flow/machine :flow/level] :secret)
                         (assoc-in (conj copy-transition :derives)
                                   {:flow.record/secret #{:flow.record/public}}))]
    (is (empty? (filter #(= :unlawful-flow (:reason %))
                        (flow/flow-violations secret-state))))))

(deftest a-machine-declassification-covers-every-transition-of-it
  (let [machine-declassified (assoc-in copy-personal-into-public
                                       [:machines :flow/machine :declassify]
                                       {:reason "the whole record is a digest"})]
    (testing "the machine's reason is a declassification the schema accepts"
      (is (schema/valid? (domain/normalize machine-declassified))))
    (testing "and it clears the unlawful flow, leaving only the undeclared one"
      (is (= [:undeclared-dependency]
             (mapv :reason (flow/flow-violations machine-declassified)))))
    (testing "the report names it at the machine, not at a transition"
      (is (= [{:from :any :to :any
               :reason "the whole record is a digest"
               :subject [:machine :flow/machine]}]
             (get-in (domain/compile-domain
                      (assoc-in machine-declassified
                                (conj copy-transition :derives)
                                {:flow.record/public #{:flow.record/personal}}))
                     [:report :flow :declassifications]))))))

(defn- bare-fields
  "`spec` with a `:flow/bare` type whose `:map` children are bare keywords.

   The id is its own, so registering it never displaces the `:flow/record` a
   later compile in this namespace expects."
  [source target]
  (let [renamed (walk/postwalk-replace {:flow/record :flow/bare
                                        :flow/message :flow/bare-message}
                                       (spec source target))]
    (assoc-in renamed [:types :flow/bare :schema]
              [:map :flow.record/public :flow.record/personal :flow.record/secret])))

(deftest a-bare-keyword-map-entry-is-read-not-thrown-on
  (testing "Malli refuses the form, but a :schema typed :any lets it through"
    (is (schema/valid? (domain/normalize (bare-fields :flow.record/personal
                                                      :flow.record/public)))))
  (testing "so check answers the flow instead of throwing on the entry"
    (let [checked (domain/check (bare-fields :flow.record/personal
                                             :flow.record/public))]
      (is (false? (:valid? checked)))
      (is (contains? (into #{} (map :reason) (:errors checked)) :unlawful-flow))))
  (testing "and an upward copy over the same entry passes"
    (is (empty? (filter #(= :unlawful-flow (:reason %))
                        (:errors (domain/check (bare-fields :flow.record/public
                                                            :flow.record/secret))))))))

(deftest an-unlabelled-bare-map-child-is-checked-not-thrown-on
  ;; Unlabelled, so the flow check is silent and the machine check reads the
  ;; bare child alone. :flow.message/text and :flow.record/public name no
  ;; declared type, so the domain elements cannot be in their types.
  (let [plain (-> (spec :flow.record/secret :flow.record/public)
                  (dissoc :flow/lattice)
                  (update-in [:types :flow/record] dissoc :flow/fields))
        reasons (fn [domain]
                  (let [checked (domain/check domain)]
                    [(:valid? checked) (mapv :reason (:errors checked))]))]
    (is (false? (flow/labelled? plain)))
    (testing "in the input type"
      (is (= [false [:input-domain-outside-type]]
             (reasons (assoc-in plain [:types :flow/message :schema]
                                [:map :flow.message/text])))))
    (testing "in the state type"
      (is (= [false [:state-domain-outside-type :state-domain-outside-type
                     :initial-outside-type]]
             (reasons (assoc-in plain [:types :flow/record :schema]
                                [:map :flow.record/public
                                 [:flow.record/personal :string]
                                 [:flow.record/secret :string]])))))))

(deftest a-spec-without-flow-still-passes
  (testing "the domain schema accepts a spec written before flow existed"
    (is (schema/valid? (domain/normalize {:domain/id :plain/v1
                                          :types {:plain/value :string}
                                          :operations {}
                                          :laws {}
                                          :machines {}}))))
  (testing "and the flow check is silent about it"
    (is (= [] (flow/flow-violations {:domain/id :plain/v1 :types {}
                                     :operations {} :laws {} :machines {}})))))

(deftest flow-annotations-are-optional-and-closed-maps-stay-closed
  (let [normalized (domain/normalize copy-personal-into-public)]
    (is (schema/valid? normalized))
    (is (not (schema/valid? (assoc normalized :flow/nonsense [:a :b]))))
    (is (not (schema/valid? (assoc-in normalized
                                      [:machines :flow/machine :flow/nonsense] 1))))))

(deftest a-declassification-without-a-reason-is-refused
  (is (not (schema/valid? (assoc-in (domain/normalize copy-personal-into-public)
                                    (conj copy-transition :declassify)
                                    {:from :personal :to :public})))))

(deftest the-lattice-needs-two-distinct-levels
  (let [normalized (domain/normalize copy-personal-into-public)]
    (is (not (schema/valid? (assoc normalized :flow/lattice [:public]))))
    (is (not (schema/valid? (assoc normalized :flow/lattice [:public :public]))))))

(deftest every-level-pair-agrees-with-its-order
  (doseq [source lattice
          target lattice]
    (let [labelled (-> (spec :flow.record/personal :flow.record/public)
                       (assoc-in [:types :flow/record :flow/fields]
                                 {:flow.record/public target
                                  :flow.record/personal source
                                  :flow.record/secret :secret})
                       (assoc-in (conj copy-transition :derives)
                                 {:flow.record/public #{:flow.record/personal}}))
          reasons (into #{} (map :reason) (flow/flow-violations labelled))
          downward? (> (flow/rank lattice source) (flow/rank lattice target))]
      (if downward?
        (is (contains? reasons :unlawful-flow) (str source " -> " target))
        (is (= #{} reasons) (str source " -> " target))))))

(deftest an-operation-flow-annotation-survives-normalization
  (testing "normalize keeps an operation's :declassify and :derives, which it
            used to drop while lowering the operation to its method set"
    (let [commanded (-> declassified
                        (assoc-in [:operations :flow/copy-op]
                                  {:input :flow/message
                                   :output :flow/message
                                   :declassify {:reason "published verbatim"}
                                   :derives {:flow.record/public #{:flow.record/personal}}})
                        (assoc-in [:machines :flow/machine :commands]
                                  {:flow/copy {:input :flow/message
                                               :operation :flow/copy-op}}))
          operation (get-in (domain/normalize commanded) [:operations :flow/copy-op])]
      (is (= {:reason "published verbatim"} (:declassify operation)))
      (is (= {:flow.record/public #{:flow.record/personal}} (:derives operation)))
      (testing "and still lowers the operation input into its method set"
        (is (= [:flow/message] (get-in operation [:methods 0 :signature]))))
      (testing "and the reason holds for the method, where the flow check reads it"
        (is (= {:reason "published verbatim"} (get-in operation [:methods 0 :declassify]))))
      (testing "an operation's :derives is never checked, so the schema refuses it
                on the operation and on its method"
        (let [checked (domain/check commanded)]
          (is (not (schema/valid? (domain/normalize commanded))))
          (is (false? (:valid? checked)))
          (is (= #{[:operations :flow/copy-op :derives]
                   [:operations :flow/copy-op :methods 0 :derives]}
                 (into #{}
                       (comp (filter #(= :domain-spec (:kind %)))
                             (mapcat #(get-in % [:explanation :errors]))
                             (map :in))
                       (:errors checked))))))
      (testing "without it the result is a valid normalized domain"
        (is (schema/valid? (domain/normalize
                            (update-in commanded [:operations :flow/copy-op]
                                       dissoc :derives))))))))

(deftest a-commanded-operation-declassification-covers-the-transition
  (let [bare (assoc-in copy-personal-into-public (conj copy-transition :derives)
                       {:flow.record/public #{:flow.record/personal}})
        commanding (fn [edge]
                     (-> bare
                         (assoc-in [:operations :flow/copy-op]
                                   {:input :flow/message
                                    :output :flow/message
                                    :declassify edge})
                         (assoc-in [:machines :flow/machine :commands]
                                   {:flow/copy {:input :flow/message
                                                :operation :flow/copy-op}})))]
    (testing "the copy alone is unlawful"
      (is (= [:unlawful-flow] (mapv :reason (flow/flow-violations bare)))))
    (testing "a reason on the operation the machine command names clears it"
      (is (= [] (flow/flow-violations (commanding {:reason "published verbatim"})))))
    (testing "an edge to some other level still does not cover it"
      (is (= [:unlawful-flow]
             (mapv :reason (flow/flow-violations
                            (commanding {:from :personal :to :secret
                                         :reason "narrower"}))))))
    (testing "and the report names the reason where it was declared, the
              operation, and the single method that inherited it"
      (is (= [{:from :any :to :any :reason "published verbatim"
               :subject [:operation :flow/copy-op]}
              {:from :any :to :any :reason "published verbatim"
               :subject [:operation :flow/copy-op :methods 0]}]
             (get-in (domain/compile-domain (commanding {:reason "published verbatim"}))
                     [:report :flow :declassifications]))))))

(defn- secret-input-machine
  "`spec` whose input type is labelled `:secret` and whose state type carries
   no label at all: only the input labels the machine."
  []
  (-> (spec :flow.message/text :flow.record/public)
      (assoc-in [:types :flow/record :flow/fields] {})
      (assoc-in [:types :flow/message :flow/level] :secret)
      (assoc-in (conj copy-transition :updates)
                {:flow.record/public [:get [:var :input] :flow.message/text]})))

(deftest a-secret-input-labels-its-machine
  (let [machine (secret-input-machine)
        violations (flow/flow-violations machine)
        unlawful (first (filter #(= :unlawful-flow (:reason %)) violations))]
    (testing "the labelled input makes the machine checked at all, and the copy
              out of it is unlawful"
      (is (some? unlawful))
      (is (= [:input :flow.message/text] (:source unlawful)))
      (is (= :secret (:source-level unlawful)))
      (is (= :flow.record/public (:target unlawful)))
      (is (= :public (:target-level unlawful)))
      (is (= :update (:via unlawful))))
    (testing "check refuses it"
      (is (false? (:valid? (domain/check machine)))))
    (testing "a guard on the same input leaks it just as well, implicitly"
      (let [guarded (-> machine
                        (assoc-in (conj copy-transition :guard)
                                  [:= [:get [:var :input] :flow.message/text] "input"])
                        (assoc-in (conj copy-transition :updates)
                                  {:flow.record/public [:literal "public"]}))
            via-guard (first (filter #(and (= :unlawful-flow (:reason %))
                                           (= :guard (:via %)))
                                     (flow/flow-violations guarded)))]
        (is (some? via-guard))
        (is (= [:input :flow.message/text] (:source via-guard)))
        (is (= :secret (:source-level via-guard)))))))

(deftest a-secret-state-type-labels-the-fields-that-declare-none
  (let [machine (-> (spec :flow.record/secret :flow.record/public
                          {:derives {:flow.record/public #{}}})
                    (assoc-in [:types :flow/record :flow/fields]
                              {:flow.record/public :public})
                    (assoc-in [:types :flow/record :flow/level] :secret)
                    (assoc-in (conj copy-transition :updates)
                              {:flow.record/public [:get [:var :state] :flow.record/secret]}))
        whole-state (-> machine
                        (assoc-in (conj copy-transition :updates)
                                  {:flow.record/public [:var :state]}))
        secret-unlawful (fn [d]
                          (first (filter #(and (= :unlawful-flow (:reason %))
                                               (= :flow.record/secret (:source %)))
                                         (flow/flow-violations d))))
        unlawful (secret-unlawful whole-state)]
    (is (schema/valid? (domain/normalize machine)))
    (testing "the secret field declares no level of its own, so the type's
              labels it"
      (is (some? unlawful))
      (is (= :secret (:source-level unlawful)))
      (is (= :flow.record/public (:target unlawful)))
      (is (= :public (:target-level unlawful))))
    (testing "a read of the single field and a read of the whole state agree"
      (is (= :secret (:source-level (secret-unlawful machine)))))
    (is (false? (:valid? (domain/check whole-state))))))

(deftest a-declassification-edge-does-not-cover-its-reverse
  (let [reversed (assoc-in declassified (conj copy-transition :declassify)
                           {:from :public :to :personal :reason "public first"})]
    (is (= [:unlawful-flow] (mapv :reason (flow/flow-violations reversed))))
    (is (false? (:valid? (domain/check reversed))))))

(deftest a-guard-comparing-the-whole-state-reads-every-field
  (let [machine (-> (spec :flow.record/personal :flow.record/public
                          {:derives {:flow.record/public #{}}})
                    (assoc-in (conj copy-transition :updates)
                              {:flow.record/public [:literal "public"]})
                    (assoc-in (conj copy-transition :guard)
                              [:= [:var :state] empty-record]))
        violations (flow/flow-violations machine)
        unlawful (filter #(= :unlawful-flow (:reason %)) violations)]
    (testing "the whole-record guard reads the secret field, and the personal one"
      (is (= #{:flow.record/secret :flow.record/personal}
             (into #{} (map :source) unlawful)))
      (is (every? #(= :guard (:via %)) unlawful)))
    (testing "no other field leaks: the public one is already there, and a
              whole-record read never records nothing"
      (is (= 2 (count unlawful)))
      (is (= #{:undeclared-dependency}
             (into #{} (map :reason) (remove #(= :unlawful-flow (:reason %))
                                             violations)))))
    (is (false? (:valid? (domain/check machine))))))

(deftest an-empty-declassification-reason-is-refused
  (is (not (schema/valid? (assoc-in (domain/normalize copy-personal-into-public)
                                    (conj copy-transition :declassify)
                                    {:from :personal :to :public :reason ""})))))

(deftest a-no-lattice-violation-names-the-domain
  (let [violation (first (flow/flow-violations
                          (dissoc copy-personal-into-public :flow/lattice)))]
    (is (= :no-lattice (:reason violation)))
    (is (= [:domain/id :flow/v1] (:subject violation)))))

(defn- refused-for-flow?
  "True when `check` refuses `machine` with an unlawful flow error, and every
   error it answers is of kind `:flow`."
  [machine]
  (let [checked (domain/check machine)]
    (and (false? (:valid? checked))
         (every? #(= :flow (:kind %)) (:errors checked))
         (contains? (into #{} (map (juxt :kind :reason)) (:errors checked))
                    [:flow :unlawful-flow]))))

(defn- whole-input-machine
  "`spec` whose input type takes `schema` and is labelled `:secret`, whose
   guard compares the whole input, and whose update is a literal into
   `:flow.record/public`. `state-labels` are the state type's field labels."
  [schema state-labels]
  (-> (spec :flow.message/text :flow.record/public
            {:derives {:flow.record/public #{}}
             :guard [:= [:var :input] {}]})
      (assoc-in [:types :flow/message :schema] schema)
      (assoc-in [:types :flow/message :flow/level] :secret)
      (assoc-in [:types :flow/record :flow/fields] state-labels)
      (assoc-in (conj copy-transition :updates)
                {:flow.record/public [:literal "public"]})))

(deftest a-whole-input-guard-of-an-unlistable-input-type-is-refused
  (let [machine (whole-input-machine [:and [:map [:flow.message/text :string]]] {})
        violations (flow/flow-violations machine)
        unlawful (first (filter #(= :unlawful-flow (:reason %)) violations))]
    (testing "the record's type level labels the whole-input read"
      (is (some? unlawful))
      (is (= [:input] (:source unlawful)))
      (is (= :secret (:source-level unlawful)))
      (is (= :flow.record/public (:target unlawful)))
      (is (= :public (:target-level unlawful)))
      (is (= :guard (:via unlawful))))
    (is (refused-for-flow? machine))))

(deftest a-whole-input-guard-into-a-labelled-public-field-is-refused
  (let [machine (whole-input-machine [:and [:map [:flow.message/text :string]]]
                                     {:flow.record/public :public})
        violations (flow/flow-violations machine)
        unlawful (first (filter #(= :unlawful-flow (:reason %)) violations))]
    (is (some? unlawful))
    (is (= [:input] (:source unlawful)))
    (is (= :secret (:source-level unlawful)))
    (is (= :flow.record/public (:target unlawful)))
    (is (= :guard (:via unlawful)))
    (is (refused-for-flow? machine))))

(deftest a-whole-input-guard-of-an-open-empty-input-map-is-refused
  (let [machine (-> (whole-input-machine [:map] {:flow.record/public :public})
                    (assoc-in (conj copy-transition :input-domain)
                              [{} {:flow.message/text "input"}])
                    (assoc-in (conj copy-transition :guard) [:= [:var :input] {}]))
        violations (flow/flow-violations machine)
        unlawful (first (filter #(= :unlawful-flow (:reason %)) violations))]
    (is (some? unlawful))
    (is (= [:input] (:source unlawful)))
    (is (= :secret (:source-level unlawful)))
    (is (= :public (:target-level unlawful)))
    (is (refused-for-flow? machine))))

(defn- named-input-machine
  "`spec` whose input type takes `schema` and is labelled `:secret`, whose
   update copies the named input field `:flow.message/text` into
   `:flow.record/public`, and whose state type carries `state-labels`. `extra`
   is merged into the transition."
  [schema state-labels extra]
  (-> (spec :flow.message/text :flow.record/public extra)
      (assoc-in [:types :flow/message :schema] schema)
      (assoc-in [:types :flow/message :flow/level] :secret)
      (assoc-in [:types :flow/record :flow/fields] state-labels)
      (assoc-in (conj copy-transition :updates)
                {:flow.record/public [:get [:var :input] :flow.message/text]})))

(def ^:private declared-input-read
  {:derives {:flow.record/public #{[:input :flow.message/text]}}})

(defn- named-input-unlawful
  "The unlawful flow out of the input field `:flow.message/text` among the
   violations of `machine`, or nil."
  [machine]
  (first (filter #(and (= :unlawful-flow (:reason %))
                       (= [:input :flow.message/text] (:source %)))
                 (flow/flow-violations machine))))

(deftest a-named-read-of-a-listable-secret-input-is-refused
  (let [machine (named-input-machine [:map [:flow.message/text :string]]
                                     {} declared-input-read)
        unlawful (named-input-unlawful machine)]
    (is (some? unlawful))
    (is (= :secret (:source-level unlawful)))
    (is (= :flow.record/public (:target unlawful)))
    (is (= :public (:target-level unlawful)))
    (is (= :update (:via unlawful)))
    (is (refused-for-flow? machine))))

(deftest a-named-read-of-an-and-map-secret-input-copied-into-state-is-refused
  (let [machine (named-input-machine [:and [:map [:flow.message/text :string]]]
                                     {} declared-input-read)
        unlawful (named-input-unlawful machine)]
    (testing "the field takes the input type's level"
      (is (some? unlawful))
      (is (= :secret (:source-level unlawful)))
      (is (= :flow.record/public (:target unlawful)))
      (is (= :public (:target-level unlawful)))
      (is (= :update (:via unlawful))))
    (is (refused-for-flow? machine))))

(deftest a-named-read-of-an-and-map-secret-input-in-a-guard-is-refused
  (let [machine (-> (named-input-machine [:and [:map [:flow.message/text :string]]]
                                         {:flow.record/public :public}
                                         declared-input-read)
                    (assoc-in (conj copy-transition :guard)
                              [:= [:get [:var :input] :flow.message/text] "input"])
                    (assoc-in (conj copy-transition :updates)
                              {:flow.record/public [:literal "public"]}))
        unlawful (named-input-unlawful machine)]
    (is (some? unlawful))
    (is (= :secret (:source-level unlawful)))
    (is (= :flow.record/public (:target unlawful)))
    (is (= :public (:target-level unlawful)))
    (is (= :guard (:via unlawful)))
    (is (refused-for-flow? machine))))

(deftest an-undeclared-named-read-of-an-and-map-secret-input-is-refused
  (let [machine (named-input-machine [:and [:map [:flow.message/text :string]]]
                                     {:flow.record/public :public} nil)
        reasons (into #{} (map :reason) (flow/flow-violations machine))
        unlawful (named-input-unlawful machine)]
    (is (= #{:unlawful-flow :undeclared-dependency} reasons))
    (is (some? unlawful))
    (is (= :secret (:source-level unlawful)))
    (is (= :flow.record/public (:target unlawful)))
    (is (refused-for-flow? machine))))

(deftest a-named-read-of-a-referenced-secret-input-is-refused
  (let [machine (-> (named-input-machine :flow/referenced-message {}
                                         declared-input-read)
                    (assoc-in [:types :flow/referenced-message]
                              {:schema [:map [:flow.message/text :string]]}))
        unlawful (named-input-unlawful machine)]
    (testing "a registry reference is not listed, so the field takes the input
              type's level"
      (is (some? unlawful))
      (is (= :secret (:source-level unlawful)))
      (is (= :flow.record/public (:target unlawful)))
      (is (= :public (:target-level unlawful))))
    (is (refused-for-flow? machine))))

(deftest a-machine-declassified-only-by-itself-is-checked
  (let [machine (-> (spec :flow.message/text :flow.record/public)
                    (assoc-in [:types :flow/record :flow/fields] {})
                    (assoc-in [:machines :flow/machine :declassify] {:reason "digest"})
                    (update-in (conj copy-transition) dissoc :derives)
                    (assoc-in (conj copy-transition :updates)
                              {:flow.record/public [:get [:var :input] :flow.message/text]}))
        violations (flow/flow-violations machine)]
    (testing "its own declassification labels it"
      (is (true? (flow/labelled? machine))))
    (testing "so the machine is checked, and the dependency it never declared is
              refused even though no level is anywhere"
      (is (= [:undeclared-dependency] (mapv :reason violations)))
      (is (= [:input :flow.message/text] (:source (first violations))))
      (is (false? (:valid? (domain/check machine)))))))

(deftest a-domain-with-no-flow-declaration-has-nothing-to-check
  (let [unlabelled (-> (spec :flow.record/secret :flow.record/public)
                       (dissoc :flow/lattice)
                       (update-in [:types :flow/record] dissoc :flow/fields))]
    (testing "no lattice, level, field label, derives or declassify anywhere"
      (is (false? (flow/labelled? unlabelled))))
    (testing "so the flow check answers the empty violation vector"
      (is (= [] (flow/flow-violations unlabelled))))
    (testing "and the domain checks clean"
      (is (true? (:valid? (domain/check unlabelled)))))))

(deftest generated-flow-annotations-stay-small
  (doseq [seed (range 20)]
    (let [derives (mg/generate schema/Derives {:size 30 :seed seed})
          edges (mg/generate schema/Declassification {:size 30 :seed seed})]
      (is (<= (count derives) 4))
      (is (every? #(<= (count %) 4) (vals derives)))
      (is (or (map? edges) (<= (count edges) 4))))))

;; --- the closed matrix: record shape x side x label placement x use ----------

(def ^:private matrix-lattice [:public :secret])

(def ^:private matrix-directions
  "`[from to]` level pairs every matrix cell moves a value along."
  [[:secret :public] [:public :public] [:secret :secret]])

(defn- placed
  "`[record-keys referenced-keys]`: the flow keys `placement` puts on the
   shaped record type and on the type its reference names. `own` is
   `{field level}` of the record's matrix field at `level`; `other` is
   `{field level}` of a second field of the same record, always a field label."
  [placement level own other]
  (case placement
    :type [(cond-> {:flow/level level} (seq other) (assoc :flow/fields other)) {}]
    :fields [{:flow/fields (merge own other)} {}]
    :both [{:flow/level :public :flow/fields (merge own other)} {}]
    :referenced [{} {:flow/fields (merge own other)}]))

(defn- shaped
  "The types declaring record `id` with the `[:map ..]` form `fields` in
   `shape`: the literal map, an `[:and ..]` over it, or a registry reference to
   `:mx/base`, which declares the map. `labels` is what `placed` answers; under
   `:referenced` an `[:and ..]` holds the reference."
  [shape placement id fields [own-labels base-labels]]
  (let [base {:mx/base (merge {:schema fields} base-labels)}]
    (case shape
      :literal {id (merge {:schema fields} own-labels)}
      :and (if (= :referenced placement)
             (merge base {id (merge {:schema [:and :mx/base]} own-labels)})
             {id (merge {:schema [:and fields]} own-labels)})
      :registry (merge base {id (merge {:schema :mx/base} own-labels)}))))

(defn- matrix-domain
  "The one-transition domain of matrix `cell` moving a value from level `from`
   to the state field `:mx/x` at level `to`.

   Side `:input` shapes the input record, whose field `:mx/i` is the source of
   `:copy` and `:guard`; the state is a literal map. Side `:state` shapes the
   state record; the source of `:copy` and `:guard` is a literal input. Use
   `:state->state` copies the state field `:mx/s` into `:mx/x`, and on side
   `:input` leaves the shaped input unread."
  [{:keys [shape side placement use]} [from to]]
  (let [state-fields [:map [:mx/s :string] [:mx/x :string]]
        input-fields [:map [:mx/i :string]]
        s->s? (= :state->state use)
        [field level other] (cond (= :input side) [:mx/i from nil]
                                  s->s? [:mx/s from {:mx/x to}]
                                  :else [:mx/x to nil])
        labels (placed placement level {field level} other)
        types (if (= :input side)
                (merge {:mx/state {:schema state-fields
                                   :flow/fields (if s->s? {:mx/s from :mx/x to} {:mx/x to})}}
                       (shaped shape placement :mx/in input-fields labels))
                (merge {:mx/in (cond-> {:schema input-fields}
                                 (not s->s?) (assoc :flow/level from))}
                       (shaped shape placement :mx/state state-fields labels)))
        source (if s->s? :mx/s [:input :mx/i])
        read (if s->s? [:get [:var :state] :mx/s] [:get [:var :input] :mx/i])
        record {:mx/s "" :mx/x ""}
        states [record (assoc record :mx/x "a") (assoc record :mx/x "y")]]
    {:domain/id :mx/v1
     :domain/version "0.1.0"
     :flow/lattice matrix-lattice
     :types types
     :operations {}
     :laws {}
     :machines
     {:mx/m {:state :mx/state :initial record :state-domain states
             :commands {} :invariants [] :liveness []
             ;; the state the one move leaves unchanged is the declared end:
             ;; a copy of the constant input lands on :x "a", a guard update
             ;; on :x "y", and :state->state rewrites :x to "" forever
             :terminal (case use
                         :copy [:= [:get [:var :state] :mx/x] "a"]
                         :guard [:= [:get [:var :state] :mx/x] "y"]
                         :state->state true)
             :transitions
             {:mx/t {:id :mx/t :state :mx/state :input :mx/in
                     :input-domain [{:mx/i "a"}]
                     :state-domain states
                     :derives {:mx/x #{source}}
                     :guard (if (= :guard use) [:= read "a"] true)
                     :updates {:mx/x (if (= :guard use) [:literal "y"] read)}}}}}}))

(def ^:private matrix-cells
  "Every cell of record shape x side x label placement x use, but those with
   no referenced type to carry the labels: a literal map names none."
  (for [shape [:literal :and :registry]
        side [:input :state]
        placement [:type :fields :both :referenced]
        use [:copy :guard :state->state]
        :when (not (and (= :literal shape) (= :referenced placement)))]
    {:shape shape :side side :placement placement :use use}))

(def ^:private machine-refused
  "The cells the machine layer refuses once the flow check passes, with the
   reason it answers: a state record under `[:and ..]` lists no field to
   update."
  {{:shape :and :side :state} [:machine :update-unknown-field]})

(defn- expected
  "What `check` answers for `cell` moving a value along `direction`:
   `:refused` for a flow from `:secret` down to `:public`, which the flow check
   answers before any machine check runs; else `:machine-refused` for a cell
   of `machine-refused`; else `:valid`."
  [cell direction]
  (cond
    (= [:secret :public] direction) :refused
    (contains? machine-refused (select-keys cell [:shape :side])) :machine-refused
    :else :valid))

(def ^:private matrix-rows
  "One row per matrix cell and direction: `{:cell :direction :expect}`."
  (vec (for [cell matrix-cells
             direction matrix-directions]
         {:cell cell :direction direction :expect (expected cell direction)})))

(def ^:private r4-base
  "The round 4 review's base spec: a listable `:secret` input whose field
   `:p1/pin` is copied into the state field `:p1/x`, the read declared."
  {:domain/id :probe/p1
   :domain/version "0.1.0"
   :flow/lattice matrix-lattice
   :types {:p1/state {:schema [:map [:p1/x :string]] :flow/fields {:p1/x :public}}
           :p1/in {:schema [:map [:p1/pin [:enum "1" "2"]]] :flow/level :secret}}
   :operations {} :laws {}
   :machines {:p1/m {:state :p1/state :initial {:p1/x ""}
                     :state-domain [{:p1/x ""} {:p1/x "1"} {:p1/x "y"}]
                     :commands {} :invariants [] :liveness []
                     ;; the one move lands and stays: any state past the empty
                     ;; one, which can still move, is the declared end
                     :terminal [:not [:= [:get [:var :state] :p1/x] ""]]
                     :transitions {:p1/t {:id :p1/t :state :p1/state :input :p1/in
                                          :input-domain [{:p1/pin "1"}]
                                          :state-domain [{:p1/x ""} {:p1/x "1"} {:p1/x "y"}]
                                          :derives {:p1/x #{[:input :p1/pin]}}
                                          :guard true
                                          :updates {:p1/x [:get [:var :input] :p1/pin]}}}}}})

(def ^:private r4-transition [:machines :p1/m :transitions :p1/t])

(def ^:private r4-and-map [:and [:map [:p1/pin [:enum "1" "2"]]]])

(def ^:private r4-base-type {:schema [:map [:p1/pin [:enum "1" "2"]]]})

(defn- r4-in-guard
  "`domain` whose transition reads `:p1/pin` only in its guard."
  [domain]
  (-> domain
      (assoc-in (conj r4-transition :guard) [:= [:get [:var :input] :p1/pin] "1"])
      (assoc-in (conj r4-transition :updates) {:p1/x [:literal "y"]})))

(defn- r4-referenced-state
  "`domain` whose state type references `:p1/sbase` and carries `labels`."
  [domain labels]
  (-> domain
      (assoc-in [:types :p1/sbase] {:schema [:map [:p1/x :string]]})
      (assoc-in [:types :p1/state] (merge {:schema :p1/sbase} labels))))

(def ^:private r4-probes
  "The ten round 4 probes that leaked a `:secret` value into a `:public`
   field, as `[label domain]`; each must be refused."
  (let [labelled-in {:schema r4-and-map :flow/fields {:p1/pin :secret}}]
    [["M3a" (assoc-in r4-base [:types :p1/in] labelled-in)]
     ["M3a'" (r4-in-guard (assoc-in r4-base [:types :p1/in] labelled-in))]
     ["M3b" (-> r4-base
                (assoc-in [:types :p1/base] r4-base-type)
                (assoc-in [:types :p1/in] {:schema :p1/base :flow/fields {:p1/pin :secret}}))]
     ["M3c" (assoc-in r4-base [:types :p1/in] (assoc labelled-in :flow/level :public))]
     ["M3d" (-> r4-base
                (assoc-in [:types :p1/base] (assoc r4-base-type :flow/level :secret))
                (assoc-in [:types :p1/in] {:schema :p1/base}))]
     ["M3e" (-> r4-base
                (assoc-in [:types :p1/base] (assoc r4-base-type :flow/fields {:p1/pin :secret}))
                (assoc-in [:types :p1/in] {:schema :p1/base}))]
     ["M3f" (r4-referenced-state r4-base {:flow/level :public})]
     ["M3k" (-> r4-base
                (update-in [:types :p1/in] dissoc :flow/level)
                (assoc-in [:types :p1/sbase] {:schema [:map [:p1/s :string] [:p1/x :string]]})
                (assoc-in [:types :p1/state] {:schema :p1/sbase
                                              :flow/fields {:p1/s :secret :p1/x :public}})
                (assoc-in [:machines :p1/m :initial] {:p1/s "" :p1/x ""})
                (assoc-in [:machines :p1/m :state-domain] [{:p1/s "" :p1/x ""}])
                (assoc-in (conj r4-transition :state-domain) [{:p1/s "" :p1/x ""}])
                (assoc-in (conj r4-transition :derives) {:p1/x #{:p1/s}})
                (assoc-in (conj r4-transition :updates) {:p1/x [:get [:var :state] :p1/s]}))]
     ["M3l" (r4-referenced-state r4-base {})]
     ["M3m" (r4-in-guard (r4-referenced-state r4-base {:flow/level :public}))]]))

(defn- error-kinds
  "`#{[kind reason]}` of the errors `check` answers."
  [checked]
  (into #{} (map (juxt :kind :reason)) (:errors checked)))

(defn- names-the-flow?
  "True when `checked` carries a flow error refusing a value's level."
  [checked]
  (boolean (some #{[:flow :unlawful-flow] [:flow :unlabelled]} (error-kinds checked))))

(deftest the-closed-matrix-refuses-every-downward-flow-and-only-those
  (doseq [{:keys [cell direction expect]} matrix-rows]
    (testing (str "MATRIX " (pr-str cell) " " (pr-str direction) " expect " expect)
      (let [checked (domain/check (matrix-domain cell direction))]
        (case expect
          :refused (do (is (false? (:valid? checked)))
                       (is (names-the-flow? checked)))
          :valid (is (true? (:valid? checked)) (pr-str (error-kinds checked)))
          :machine-refused (is (contains? (error-kinds checked)
                                          (get machine-refused
                                               (select-keys cell [:shape :side]))))))))
  (doseq [[label probe] r4-probes]
    (testing (str "PROBE " label)
      (let [checked (domain/check probe)]
        (is (false? (:valid? checked)))
        (is (names-the-flow? checked))))))

;; --- round 6: a record whose labels cannot be read resolves to no level -----

(def ^:private f6-wrappers
  "The combinators a registry reference may sit under, by name."
  {:or [:or :p1/base]
   :maybe [:maybe :p1/base]
   :schema [:schema :p1/base]
   :and-or [:and [:or :p1/base]]})

(defn- f6-wrapped-input
  "`r4-base` whose input type takes `form`, a wrapper of the type `:p1/base`,
   with `base-labels` on `:p1/base` and `input-labels` on the input type."
  [form base-labels input-labels]
  (-> r4-base
      (assoc-in [:types :p1/base] (merge r4-base-type base-labels))
      (assoc-in [:types :p1/in] (merge {:schema form} input-labels))))

(defn- flow-reasons
  "`#{reason}` of the flow violations of `domain`."
  [domain]
  (into #{} (map :reason) (flow/flow-violations domain)))

(deftest a-reference-under-a-combinator-is-never-read-as-the-lowest-level
  (doseq [[wrapper form] f6-wrappers
          use [:copy :guard]
          [labels base-labels] [["field label :secret" {:flow/fields {:p1/pin :secret}}]
                                ["level :secret" {:flow/level :secret}]]]
    (testing (str wrapper " " use " base with " labels)
      (let [domain (cond-> (f6-wrapped-input form base-labels {})
                     (= :guard use) r4-in-guard)
            checked (domain/check domain)]
        (is (false? (:valid? checked)))
        (is (contains? (flow-reasons domain) :unlawful-flow))
        (is (names-the-flow? checked)))))
  (testing "no label on the wrapper nor on a type it names is unlabelled"
    (doseq [[wrapper form] f6-wrappers
            use [:copy :guard]]
      (testing (str wrapper " " use)
        (let [domain (cond-> (f6-wrapped-input form {} {})
                       (= :guard use) r4-in-guard)
              checked (domain/check domain)]
          (is (false? (:valid? checked)))
          (is (contains? (flow-reasons domain) :unlabelled))
          (is (names-the-flow? checked))))))
  (testing "a :public field label on the referenced type is a :public read"
    (doseq [[wrapper form] f6-wrappers
            use [:copy :guard]]
      (testing (str wrapper " " use)
        (let [domain (cond-> (f6-wrapped-input form {:flow/fields {:p1/pin :public}} {})
                       (= :guard use) r4-in-guard)
              checked (domain/check domain)]
          (is (= [] (flow/flow-violations domain)))
          (is (true? (:valid? checked)) (pr-str (error-kinds checked)))))))
  (testing "a level on the input type itself still resolves the read"
    (doseq [[wrapper form] f6-wrappers]
      (testing (str wrapper " :secret")
        (let [domain (f6-wrapped-input form {} {:flow/level :secret})]
          (is (contains? (flow-reasons domain) :unlawful-flow))
          (is (false? (:valid? (domain/check domain)))))))))

(def ^:private f7-multi
  "A `:multi` over the type `:p1/base`, dispatched on its field `:p1/pin`."
  [:multi {:dispatch :p1/pin} ["1" :p1/base] ["2" :p1/base]])

(def ^:private f7-secret-pin
  "Labels of `:p1/base` making its field `:p1/pin` `:secret`."
  {:flow/fields {:p1/pin :secret}})

(def ^:private f7-leaks
  "The round 6 review's leaks: an opaque input whose own labels say
   `:public` while a type its schema names labels the read `:secret`."
  [["L1 [:or ref] wrapper level :public, base pin :secret"
    (f6-wrapped-input [:or :p1/base] f7-secret-pin {:flow/level :public})]
   ["L2 [:or ref] wrapper fields pin :public, base pin :secret"
    (f6-wrapped-input [:or :p1/base] f7-secret-pin {:flow/fields {:p1/pin :public}})]
   ["L3 [:or ref] wrapper fields other :public, base pin :secret"
    (f6-wrapped-input [:or :p1/base] f7-secret-pin {:flow/fields {:p1/other :public}})]
   ["L3g L3 read in the guard"
    (r4-in-guard (f6-wrapped-input [:or :p1/base] f7-secret-pin
                                   {:flow/fields {:p1/other :public}}))]
   ["L4 [:maybe ref] wrapper level :public, base level :secret"
    (f6-wrapped-input [:maybe :p1/base] {:flow/level :secret} {:flow/level :public})]
   ["L5w [:multi] wrapper level :public, base pin :secret"
    (f6-wrapped-input f7-multi f7-secret-pin {:flow/level :public})]
   ["L10w ref to [:or ref] whose type is :public, base pin :secret"
    (-> (f6-wrapped-input :p1/mid f7-secret-pin {})
        (assoc-in [:types :p1/mid] {:schema [:or :p1/base] :flow/level :public}))]
   ["Q1 [:and [:map pin] [:or ref]], base pin :secret"
    (f6-wrapped-input [:and [:map [:p1/pin [:enum "1" "2"]]] [:or :p1/base]]
                      f7-secret-pin {})]
   ["Q2 [:or ref], base pin :secret, no :derives, state unlabelled"
    (-> (f6-wrapped-input [:or :p1/base] f7-secret-pin {})
        (update-in r4-transition dissoc :derives)
        (assoc-in [:types :p1/state] {:schema [:map [:p1/x :string]]}))]])

(def ^:private f7-controls
  "Honestly labelled opaque inputs the round 6 review kept valid."
  [["O1 [:maybe ref] wrapper level :public, base unlabelled"
    (f6-wrapped-input [:maybe :p1/base] {} {:flow/level :public})]
   ["O2 [:maybe ref] wrapper fields pin :public, base unlabelled"
    (f6-wrapped-input [:maybe :p1/base] {} {:flow/fields {:p1/pin :public}})]
   ["O3 inline [:or [:map pin]] fields pin :public"
    (assoc-in r4-base [:types :p1/in] {:schema [:or [:map [:p1/pin [:enum "1" "2"]]]]
                                       :flow/fields {:p1/pin :public}})]
   ["O4 [:or ref] wrapper :secret, base pin :secret, into a :secret field"
    (-> (f6-wrapped-input [:or :p1/base] f7-secret-pin {:flow/level :secret})
        (assoc-in [:types :p1/state :flow/fields] {:p1/x :secret}))]
   ["O5 [:multi] wrapper level :public, base unlabelled"
    (f6-wrapped-input f7-multi {} {:flow/level :public})]
   ["O9 [:and [:map pin]] input, no input label"
    (assoc-in r4-base [:types :p1/in] {:schema r4-and-map})]
   ["O10 ref to a map whose field is typed by a :string type"
    (-> r4-base
        (assoc-in [:types :p1/in] {:schema :p1/b})
        (assoc-in [:types :p1/b] {:schema [:map [:p1/pin :p1/str]]})
        (assoc-in [:types :p1/str] {:schema :string}))]])

(deftest an-opaque-input-joins-every-label-its-schema-reaches
  (doseq [[label domain] f7-leaks]
    (testing label
      (let [checked (domain/check domain)
            unlawful (filter #(= :unlawful-flow (:reason %)) (flow/flow-violations domain))]
        (is (false? (:valid? checked)))
        (is (names-the-flow? checked))
        (is (= [:secret] (distinct (map :source-level unlawful))))
        (is (= [:public] (distinct (map :target-level unlawful)))))))
  (doseq [[label domain] f7-controls]
    (testing label
      (let [checked (domain/check domain)]
        (is (= [] (flow/flow-violations domain)))
        (is (true? (:valid? checked)) (pr-str (error-kinds checked)))))))

(defn- f7-opaque-state
  "`r4-base` whose state type is `[:or :p1/sbase]`, `:p1/sbase` a map of
   `:p1/s` and `:p1/x` carrying `sbase-labels`, whose machine carries
   `machine-labels`, whose input is unlabelled, and whose one update copies
   `:p1/s` into `:p1/x` under `derives`."
  [sbase-labels machine-labels derives]
  (-> r4-base
      (update-in [:types :p1/in] dissoc :flow/level)
      (assoc-in [:types :p1/sbase]
                (merge {:schema [:map [:p1/s :string] [:p1/x :string]]} sbase-labels))
      (assoc-in [:types :p1/state] {:schema [:or :p1/sbase]})
      (update-in [:machines :p1/m] merge machine-labels)
      (assoc-in [:machines :p1/m :initial] {:p1/s "" :p1/x ""})
      (assoc-in (conj r4-transition :updates) {:p1/x [:get [:var :state] :p1/s]})
      (cond-> derives (assoc-in (conj r4-transition :derives) derives)
              (nil? derives) (update-in r4-transition dissoc :derives))))

(defn- f7-unlabelled
  "`#{[:target v]}` and `#{[:source v]}` of the `:unlabelled` violations of
   `domain`."
  [domain]
  (into #{}
        (keep (fn [v]
                (when (= :unlabelled (:reason v))
                  (if (contains? v :target) [:target (:target v)] [:source (:source v)]))))
        (flow/flow-violations domain)))

(deftest an-opaque-state-joins-every-label-its-schema-reaches
  (let [labelled {:flow/fields {:p1/s :secret :p1/x :public}}
        derives {:p1/x #{:p1/s}}]
    (testing "a field written through an opaque state has no level to write at"
      (is (= #{[:target :p1/x]} (f7-unlabelled (f7-opaque-state labelled {} derives)))))
    (testing "no label on the state type nor on a type it names: the read is
              unlabelled too"
      (is (= #{[:target :p1/x] [:source :p1/s]}
             (f7-unlabelled (f7-opaque-state {} {} derives)))))
    (testing "the machine's own level is a level of the whole opaque state"
      (is (= #{[:target :p1/x]}
             (f7-unlabelled (f7-opaque-state {} {:flow/level :secret} derives)))))
    (testing "labels only on the referenced state type, no :derives, label the
              machine"
      (let [violations (flow/flow-violations (f7-opaque-state labelled {} nil))]
        (is (= #{:unlabelled :undeclared-dependency} (into #{} (map :reason) violations)))))))

(deftest labels-only-on-a-referenced-type-label-a-machine-with-no-derives
  (let [no-derives (fn [domain] (update-in domain r4-transition dissoc :derives))]
    (testing "R1: a state type that is a reference, its labels only on the
              referenced type"
      (let [domain (-> r4-base
                       (update-in [:types :p1/in] dissoc :flow/level)
                       (assoc-in [:types :p1/sbase] {:schema [:map [:p1/s :string] [:p1/x :string]]
                                                     :flow/fields {:p1/s :secret :p1/x :public}})
                       (assoc-in [:types :p1/state] {:schema :p1/sbase})
                       (assoc-in [:machines :p1/m :initial] {:p1/s "" :p1/x ""})
                       (assoc-in [:machines :p1/m :state-domain] [{:p1/s "" :p1/x ""}])
                       (assoc-in (conj r4-transition :state-domain) [{:p1/s "" :p1/x ""}])
                       (assoc-in (conj r4-transition :updates) {:p1/x [:get [:var :state] :p1/s]})
                       no-derives)
            checked (domain/check domain)]
        (is (false? (:valid? checked)))
        (is (contains? (flow-reasons domain) :unlawful-flow))
        (is (names-the-flow? checked))))
    (testing "R2: an input type that is a reference, its labels only on the
              referenced type"
      (let [domain (-> r4-base
                       (assoc-in [:types :p1/base] (assoc r4-base-type :flow/fields {:p1/pin :secret}))
                       (assoc-in [:types :p1/in] {:schema :p1/base})
                       (update-in [:types :p1/state] dissoc :flow/fields)
                       no-derives)
            checked (domain/check domain)]
        (is (false? (:valid? checked)))
        (is (contains? (flow-reasons domain) :unlawful-flow))
        (is (names-the-flow? checked))))))

(deftest a-key-the-input-map-does-not-list-is-unlabelled
  (let [listed (assoc-in r4-base [:types :p1/in]
                         {:schema [:map [:p1/other :string]] :flow/level :secret})
        domain (assoc-in listed (conj r4-transition :updates)
                         {:p1/x [:get [:var :input] :p1/missing]})
        unlabelled (filter #(= :unlabelled (:reason %)) (flow/flow-violations domain))]
    (is (= 1 (count unlabelled)))
    (is (= [:input :p1/missing] (:source (first unlabelled))))
    (is (= :flow (:kind (first unlabelled))))))

(deftest a-key-the-state-map-does-not-list-is-an-unlabelled-target
  (let [domain (assoc-in r4-base (conj r4-transition :updates)
                         {:p1/z [:literal "y"]})
        unlabelled (filter #(= :unlabelled (:reason %)) (flow/flow-violations domain))]
    (is (= [:p1/z] (mapv :target unlabelled)))))

(defn- f6-whole-state
  "`r4-base` whose state type takes `schema` with `labels`, and whose update of
   `:p1/x` reads the whole state."
  [schema labels]
  (-> r4-base
      (assoc-in [:types :p1/state] (merge {:schema schema} labels))
      (assoc-in [:machines :p1/m :initial] {:p1/x "" :p1/s ""})
      (assoc-in (conj r4-transition :derives) {:p1/x #{}})
      (assoc-in (conj r4-transition :updates) {:p1/x [:var :state]})))

(deftest a-whole-read-of-an-unlistable-state-record-takes-its-labelled-level
  (testing "the record lists no field, its level carried only by field labels"
    (let [domain (f6-whole-state [:map] {:flow/fields {:p1/s :secret :p1/x :public}})
          unlawful (filter #(= :unlawful-flow (:reason %)) (flow/flow-violations domain))]
      (is (= [[:state]] (mapv :source unlawful)))
      (is (= [:secret] (mapv :source-level unlawful)))))
  (testing "an [:and ..] state, its type level secret and one field public"
    (let [domain (f6-whole-state [:and [:map [:p1/x :string]]]
                                 {:flow/level :secret :flow/fields {:p1/x :public}})
          unlawful (filter #(= :unlawful-flow (:reason %)) (flow/flow-violations domain))]
      (is (= [[:state]] (mapv :source unlawful)))
      (is (= [:secret] (mapv :source-level unlawful))))))

(defn- f8-nested-input
  "`r4-base` whose input type is the literal `[:map [:p1/rec field-schema]]`,
   unlabelled, `:p1/base` carrying `base-labels`, and whose one update copies
   `rec.pin` into the `:public` state field `:p1/x`."
  [field-schema base-labels]
  (-> r4-base
      (assoc-in [:types :p1/base] (merge r4-base-type base-labels))
      (assoc-in [:types :p1/in] {:schema [:map [:p1/rec field-schema]]})
      (assoc-in (conj r4-transition :input-domain) [{:p1/rec {:p1/pin "1"}}])
      (assoc-in (conj r4-transition :derives) {:p1/x #{[:input :p1/rec]}})
      (assoc-in (conj r4-transition :updates)
                {:p1/x [:get [:get [:var :input] :p1/rec] :p1/pin]})))

(defn- f8-nested-state
  "`r4-base` whose state type is the literal map of the field `:p1/rec`, typed
   `:p1/sbase`, and of the `:public` field `:p1/x`; `:p1/sbase` lists `:p1/s`
   and `:p1/x` and carries `sbase-labels`. The input is unlabelled and the one
   update copies `rec.s` into `x`."
  [sbase-labels]
  (let [record {:p1/rec {:p1/s "" :p1/x ""} :p1/x ""}]
    (-> r4-base
        (update-in [:types :p1/in] dissoc :flow/level)
        (assoc-in [:types :p1/sbase]
                  (merge {:schema [:map [:p1/s :string] [:p1/x :string]]} sbase-labels))
        (assoc-in [:types :p1/state] {:schema [:map [:p1/rec :p1/sbase] [:p1/x :string]]
                                      :flow/fields {:p1/x :public}})
        (assoc-in [:machines :p1/m :initial] record)
        (assoc-in [:machines :p1/m :state-domain] [record])
        ;; the singleton state, rewritten to itself by its only move: the end
        (assoc-in [:machines :p1/m :terminal] true)
        (assoc-in (conj r4-transition :state-domain) [record])
        (assoc-in (conj r4-transition :derives) {:p1/x #{:p1/rec}})
        (assoc-in (conj r4-transition :updates)
                  {:p1/x [:get [:get [:var :state] :p1/rec] :p1/s]}))))

(def ^:private f8-leaks
  "The round 7 review's leaks: a `:secret` label on the type a FIELD's schema
   names, read through that field into the `:public` state field `:p1/x`."
  [["F1 field typed :p1/base, base pin :secret, rec.pin copied"
    (f8-nested-input :p1/base f7-secret-pin)]
   ["F1g F1 read in the guard"
    (-> (f8-nested-input :p1/base f7-secret-pin)
        (assoc-in (conj r4-transition :guard)
                  [:= [:get [:get [:var :input] :p1/rec] :p1/pin] "1"])
        (assoc-in (conj r4-transition :updates) {:p1/x [:literal "y"]}))]
   ["F2 field typed [:or :p1/base]" (f8-nested-input [:or :p1/base] f7-secret-pin)]
   ["F3 field typed [:maybe :p1/base]" (f8-nested-input [:maybe :p1/base] f7-secret-pin)]
   ["F4 field typed [:vector :p1/base], rec 0 pin copied"
    (-> (f8-nested-input [:vector :p1/base] f7-secret-pin)
        (assoc-in (conj r4-transition :input-domain) [{:p1/rec [{:p1/pin "1"}]}])
        (assoc-in (conj r4-transition :updates)
                  {:p1/x [:get [:get [:get [:var :input] :p1/rec] 0] :p1/pin]}))]
   ["F5 field typed [:map-of :keyword :p1/base], rec :k pin copied"
    (-> (f8-nested-input [:map-of :keyword :p1/base] f7-secret-pin)
        (assoc-in (conj r4-transition :input-domain) [{:p1/rec {:k {:p1/pin "1"}}}])
        (assoc-in (conj r4-transition :updates)
                  {:p1/x [:get [:get [:get [:var :input] :p1/rec] :k] :p1/pin]}))]
   ["F6 state field typed :p1/sbase, sbase s :secret, rec.s copied into x"
    (f8-nested-state {:flow/fields {:p1/s :secret :p1/x :public}})]
   ["F7 (L12) input field typed by a type whose level is :secret"
    (-> r4-base
        (assoc-in [:types :p1/sv] {:schema [:enum "1" "2"] :flow/level :secret})
        (assoc-in [:types :p1/in] {:schema [:map [:p1/pin :p1/sv]]}))]
   ["N3 optional field [:p1/rec {:optional true} :p1/base], base pin :secret"
    (assoc-in (f8-nested-input :p1/base f7-secret-pin)
              [:types :p1/in :schema] [:map [:p1/rec {:optional true} :p1/base]])]
   ["N6k [:and] input, a key its map does not list read beside a field typed :p1/base"
    (-> (f8-nested-input :p1/base f7-secret-pin)
        (assoc-in [:types :p1/in :schema] [:and [:map [:p1/rec :p1/base]]])
        (assoc-in (conj r4-transition :input-domain)
                  [{:p1/rec {:p1/pin "1"} :p1/other "1"}])
        (assoc-in (conj r4-transition :derives) {:p1/x #{[:input :p1/other]}})
        (assoc-in (conj r4-transition :updates)
                  {:p1/x [:get [:var :input] :p1/other]}))]])

(def ^:private f8-controls
  "Fields typed by a referenced type that carries no `:secret` label, or that
   declassifies its own flow: each stays valid."
  [["C1 field typed :p1/base, base unlabelled"
    (f8-nested-input :p1/base {})]
   ["C2 field typed [:or :p1/base], base pin :public"
    (f8-nested-input [:or :p1/base] {:flow/fields {:p1/pin :public}})]
   ["C3 field typed :p1/base, base pin :secret, base declassifies"
    (f8-nested-input :p1/base (assoc f7-secret-pin
                                     :declassify {:reason "the pin is printed on the card"}))]
   ["C4 state field typed :p1/sbase, sbase s :public"
    (f8-nested-state {:flow/fields {:p1/s :public :p1/x :public}})]
   ["C5 state field typed :p1/sbase, sbase s :secret, sbase declassifies"
    (f8-nested-state {:flow/fields {:p1/s :secret :p1/x :public}
                      :declassify {:reason "the digest is public"}})]
   ["C6 F1 copied into a :secret field"
    (assoc-in (f8-nested-input :p1/base f7-secret-pin)
              [:types :p1/state :flow/fields] {:p1/x :secret})]])

(deftest a-field-carries-the-labels-of-every-type-its-schema-names
  (doseq [[label domain] f8-leaks]
    (testing label
      (let [checked (domain/check domain)
            unlawful (filter #(= :unlawful-flow (:reason %)) (flow/flow-violations domain))]
        (is (false? (:valid? checked)))
        (is (names-the-flow? checked))
        (is (= [:secret] (distinct (map :source-level unlawful))))
        (is (= [:public] (distinct (map :target-level unlawful)))))))
  (doseq [[label domain] f8-controls]
    (testing label
      (let [checked (domain/check domain)]
        (is (= [] (flow/flow-violations domain)))
        (is (true? (:valid? checked)) (pr-str (error-kinds checked))))))
  (testing "a :declassify on one of two types a field names does not cover the
            other's :secret"
    (let [domain (-> (f8-nested-input [:or :p1/base :p1/other]
                                      (assoc f7-secret-pin :declassify {:reason "printed"}))
                     (assoc-in [:types :p1/other] (merge r4-base-type f7-secret-pin)))]
      (is (contains? (flow-reasons domain) :unlawful-flow))
      (is (false? (:valid? (domain/check domain)))))))

;; --- CBC-FLOW-1 nits ----------------------------------------------------------

(defn- two-transition-machine
  "`spec` with a second transition `:flow/other` that copies the `:personal`
   field into the `:public` one, both transitions declaring the read; the
   machine commands the operation `:flow/copy-op` carrying `declassify`
   through the command named `:flow/copy`."
  [declassify]
  (let [derives {:flow.record/public #{:flow.record/personal}}]
    (-> (spec :flow.record/personal :flow.record/public {:derives derives})
        (assoc-in [:machines :flow/machine :transitions :flow/other]
                  (-> (get-in (spec :flow.record/personal :flow.record/public
                                    {:derives derives})
                              copy-transition)
                      (assoc :id :flow/other)))
        (assoc-in [:operations :flow/copy-op]
                  {:input :flow/message :output :flow/message :declassify declassify})
        (assoc-in [:machines :flow/machine :commands]
                  {:flow/copy {:input :flow/message :operation :flow/copy-op}}))))

(deftest an-operation-declassification-covers-every-transition-of-its-machine
  (testing "a command names no transition, so the operation's reason holds for
            the transition that shares the command's name and for every other"
    (is (= [] (flow/flow-violations (two-transition-machine {:reason "published"})))))
  (testing "an edge the reason does not cover leaves both refused"
    (is (= #{:flow/copy :flow/other}
           (into #{} (map #(nth (:subject %) 2))
                 (flow/flow-violations
                  (two-transition-machine {:from :secret :to :public :reason "narrow"})))))))

(deftest any-is-not-a-level
  (let [normalized (domain/normalize copy-personal-into-public)]
    (testing "the wildcard of a declassification edge may not be a lattice level"
      (is (not (schema/valid? (assoc normalized :flow/lattice [:public :any]))))
      (is (false? (:valid? (domain/check (assoc copy-personal-into-public
                                                :flow/lattice [:public :any]))))))
    (testing "nor a field label, a type level or a machine level"
      (is (not (schema/valid? (assoc-in normalized
                                        [:types :flow/record :flow/fields :flow.record/public]
                                        :any))))
      (is (not (schema/valid? (assoc-in normalized [:types :flow/record :flow/level] :any))))
      (is (not (schema/valid? (assoc-in normalized [:machines :flow/machine :flow/level]
                                        :any)))))
    (testing "but it is still the wildcard of an edge"
      (is (schema/valid? (assoc-in normalized (conj copy-transition :declassify)
                                   {:from :any :to :public :reason "any into public"}))))))

(deftest a-guard-read-is-a-dependency-the-derives-must-declare
  (let [guarded (-> (spec :flow.record/public :flow.record/secret
                          {:derives {:flow.record/secret #{:flow.record/public}}})
                    (assoc-in (conj copy-transition :guard)
                              [:= [:get [:var :state] :flow.record/personal] "x"]))
        violations (flow/flow-violations guarded)]
    (testing "the update's own read is declared, the guard's read is not"
      (is (= [{:reason :undeclared-dependency :source :flow.record/personal :via :guard}]
             (mapv #(select-keys % [:reason :source :via]) violations))))
    (testing "declaring it clears the refusal"
      (is (= [] (flow/flow-violations
                 (assoc-in guarded (conj copy-transition :derives)
                           {:flow.record/secret #{:flow.record/public
                                                  :flow.record/personal}})))))))

(deftest a-type-declassification-covers-the-flows-out-of-its-type
  (let [bare (assoc-in copy-personal-into-public (conj copy-transition :derives)
                       {:flow.record/public #{:flow.record/personal}})]
    (testing "the copy alone is unlawful"
      (is (= [:unlawful-flow] (mapv :reason (flow/flow-violations bare)))))
    (testing "a reason on the state type clears it"
      (is (= [] (flow/flow-violations
                 (assoc-in bare [:types :flow/record :declassify]
                           {:reason "the record is a published digest"})))))
    (testing "an edge on the type that names another flow does not"
      (is (= [:unlawful-flow]
             (mapv :reason (flow/flow-violations
                            (assoc-in bare [:types :flow/record :declassify]
                                      {:from :secret :to :public :reason "narrow"}))))))))

(deftest the-compile-report-names-flow-only-for-a-labelled-domain
  (let [plain (-> (spec :flow.record/secret :flow.record/public)
                  (dissoc :flow/lattice)
                  (update-in [:types :flow/record] dissoc :flow/fields))]
    (is (false? (flow/labelled? plain)))
    (is (not (contains? (:report (domain/compile-domain plain)) :flow)))
    (is (= lattice (get-in (domain/compile-domain declassified) [:report :flow :lattice])))))

(deftest an-operation-annotation-labels-the-domain
  (let [plain (-> (spec :flow.record/secret :flow.record/public)
                  (dissoc :flow/lattice)
                  (update-in [:types :flow/record] dissoc :flow/fields))
        declassifying (assoc-in plain [:operations :flow/op]
                                {:methods [{:signature [:flow/message]
                                            :output :flow/message
                                            :declassify {:reason "digest"}}]})]
    (testing "a :declassify on an operation's method is a flow annotation"
      (is (true? (flow/labelled? declassifying)))
      (is (= [:no-lattice] (mapv :reason (flow/flow-violations declassifying)))))
    (testing "and on the operation itself"
      (is (true? (flow/labelled? (assoc-in plain [:operations :flow/op]
                                           {:methods [{:signature [:flow/message]
                                                       :output :flow/message}]
                                            :declassify {:reason "digest"}})))))))

(deftest every-violation-is-a-flow-violation
  (doseq [domain (concat [copy-personal-into-public
                          (dissoc copy-personal-into-public :flow/lattice)
                          (assoc-in copy-personal-into-public
                                    [:types :flow/record :flow/fields :flow.record/public]
                                    :restricted)]
                         (map second f8-leaks)
                         (map second f7-leaks))]
    (is (m/validate [:vector flow/Violation] (flow/flow-violations domain)))))

(deftest violations-come-in-update-order-then-source-order
  ;; Two updates, written public then personal, each with two sources: the
  ;; secret the guard reads and the secret input field the update reads.
  (let [secret-text [:get [:var :input] :flow.message/text]
        sources #{:flow.record/secret [:input :flow.message/text]}
        domain (-> (spec :flow.record/personal :flow.record/public
                         {:derives {:flow.record/public sources
                                    :flow.record/personal sources}})
                   (assoc-in [:types :flow/message :flow/fields]
                             {:flow.message/text :secret})
                   (assoc-in (conj copy-transition :guard)
                             [:= [:get [:var :state] :flow.record/secret] "x"])
                   (assoc-in (conj copy-transition :updates)
                             (array-map :flow.record/public secret-text
                                        :flow.record/personal secret-text)))
        violations (flow/flow-violations domain)]
    (is (= [[:flow.record/public :flow.record/secret :guard]
            [:flow.record/public [:input :flow.message/text] :update]
            [:flow.record/personal :flow.record/secret :guard]
            [:flow.record/personal [:input :flow.message/text] :update]]
           (mapv (juxt :target :source :via) violations)))
    (is (every? #(= :unlawful-flow (:reason %)) violations))))

(deftest a-whole-record-read-is-a-declarable-variable
  (testing "[:input] and [:state] spell a whole read in :derives"
    (is (m/validate schema/Variable [:input]))
    (is (m/validate schema/Variable [:state]))
    (is (not (m/validate schema/Variable [:output]))))
  (testing "and declaring the whole input read clears the undeclared dependency"
    (let [machine (whole-input-machine [:and [:map [:flow.message/text :string]]] {})
          declared (assoc-in machine (conj copy-transition :derives)
                             {:flow.record/public #{[:input]}})]
      (is (contains? (flow-reasons machine) :undeclared-dependency))
      (is (schema/valid? (domain/normalize declared)))
      (is (not (contains? (flow-reasons declared) :undeclared-dependency))))))

