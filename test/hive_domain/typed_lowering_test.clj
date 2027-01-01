(ns hive-domain.typed-lowering-test
  "A law the kernel proves is true at every value its declared types admit.

   The kernel quantifies integers. So every variable a theorem quantifies must
   have a known type whose values are integers, or members of the encoding the
   lowering was given; anything else is refused. Each fixture here was once
   stamped :proven while false at 0.5."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.test.check.generators :as gen]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.expr :as expr]
            [hive-domain.kernel-skip :as kernel]
            [hive-domain.proof :as proof]
            [hive-domain.workspace :as workspace]
            [hive-domain.mutate.redundancy :as redundancy]
            [hive-domain.compat :as compat]
            [hive-domain.examples.refine :as refine]
            [hive-domain.refused-machine :as refused])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private types
  "Schema -> values it admits, integers and others."
  {:int [-3 -1 0 1 2 7]
   [:int {:min 0 :max 3}] [0 1 2 3]
   [:enum 1 2] [1 2]
   [:enum 0.5 1.5] [0.5 1.5]
   [:or :int :double] [-1 0 0.5 1 1.5]
   :any [-1 0 0.5 1 1.5]
   'number? [0 0.5 1.5]
   :double [0.5 1.5]})

(defn- machine-with
  "A one-step machine whose transition takes the inputs `inputs`."
  [id inputs]
  {(id "machine")
   {:state (id "state") :initial {:n 0} :commands {} :invariants [] :liveness []
    :terminal [:= [:get [:var :state] :n] 1]
    :transitions {(id "go") {:id (id "go") :state (id "state") :input (id "input")
                             :input-domain (mapv #(hash-map :by %) inputs)
                             :guard [:= [:get [:var :state] :n] 0]
                             :updates {:n 1}}}}})

(def ^:private places
  "Where a law reads a value of the type under test: the read, what of the spec
   binds it, and the environment it is evaluated in."
  {:param {:read [:var :x]
           :law (fn [id _] {:kind :invariant :params {:x (id "t")}})
           :env (fn [v] {:x v})}
   :field {:read [:get [:var :x] :f]
           :law (fn [id _] {:kind :invariant :params {:x (id "record")}})
           :env (fn [v] {:x {:f v}})}
   :input {:read [:var :input] :law (fn [_ _] {:kind :relation}) :bound? true
           :env (fn [v] {:input v :arg0 v :args [v] :output v})}
   :arg0 {:read [:var :arg0] :law (fn [_ _] {:kind :relation}) :bound? true
          :env (fn [v] {:input v :arg0 v :args [v] :output v})}
   :args {:read [:get [:var :args] 0] :law (fn [_ _] {:kind :relation}) :bound? true
          :env (fn [v] {:input v :arg0 v :args [v] :output v})}
   :output {:read [:var :output] :law (fn [_ _] {:kind :relation}) :bound? true
            :env (fn [v] {:input v :arg0 v :args [v] :output v})}
   :untyped {:read [:var :x] :law (fn [_ _] {:kind :relation})
             :env (fn [v] {:x v})}
   :checked-on {:read [:get [:var :input] :by] :machine? true
                :law (fn [id _] {:kind :relation :params {:state (id "state")}
                                 :checked-on {:transition (id "go")}})
                :env (fn [v] {:state {:n 0} :input {:by v}})}})

(defn- spec
  "A domain whose one law reads a value of `schema` at `place` and claims
   `claim` (a function of the read) of it."
  [run place schema claim]
  (let [id #(keyword run %)
        {:keys [read law bound? machine?]} (get places place)]
    {:domain/id (id "v1")
     :domain/version "1.0.0"
     :types {(id "t") schema
             (id "record") [:map {:closed true} [:f (id "t")]]
             (id "state") [:map {:closed true} [:n [:int {:min 0 :max 1}]]]
             (id "input") [:map {:closed true} [:by (id "t")]]}
     :operations (if bound?
                   {(id "op") {:input (id "t") :output (id "t") :law (id "law")}}
                   {})
     :laws {(id "law") (merge {:targets #{:ansatz} :assert (claim read)} (law id schema))}
     :machines (if machine? (machine-with id (get types schema)) {})}))

(defn- compiled
  "The artifact of `spec`, whose law may be false: `check` then refuses it for
   the step that breaks the law and for nothing else, and what the lowering does
   with such a law is what is measured here."
  [spec]
  (let [{:keys [errors]} (domain/check spec)]
    (if (seq errors)
      (refused/step-breaks-only spec)
      (domain/compile-domain spec))))

(defn- gap
  "True of every integer and false of 0.5 + k for some k."
  [k]
  (fn [read] [:or [:<= read k] [:>= read [:+ k 1]]]))

(defn- false-at
  "The admitted values at which the law of `run` is false."
  [artifact run place schema]
  (let [expression (get-in artifact [:laws (keyword run "law") :expression])
        env (get-in places [place :env])]
    (remove #(expr/holds? expression (env %)) (get types schema))))

(def ^:private lowerable
  "The `[place schema]` pairs the kernel may be asked about."
  (set (for [place [:param :field :input :arg0 :output :checked-on]
             schema [:int [:int {:min 0 :max 3}]]]
         [place schema])))

(deftest only-a-known-integer-type-is-quantified
  (doseq [place (keys places) schema (keys types)
          :let [artifact (compiled (spec "t" place schema (gap 0)))
                obligation (get (proof/obligations artifact) :t/law)]]
    (testing [place schema]
      (cond
        (lowerable [place schema])
        (is (= :ready-to-lower (:status obligation)))

        ;; an enum of integers is encoded where it is declared, and an ordering
        ;; of codes is refused later; where it is not, it is read as an integer
        (= [:enum 1 2] schema)
        (is (not= :proven (:status (proof/attempt {:prove (fn [_] {:status :refused})}
                                                  obligation))))

        (= [[:enum 0.5 1.5] true] [schema (contains? #{:param :field} place)])
        (is (= :unsupported (:status (proof/attempt {:prove (fn [_] (throw (Exception. "asked")))}
                                                    obligation))))

        :else
        (is (= {:status :unsupported :reason :path-not-an-integer}
               {:status (:status obligation)
                :reason (get-in obligation [:refusal :reason])}))))))

(deftest the-other-obligations-are-held-to-the-same-rule
  (let [refusal (juxt :status (comp :reason :refusal))
        types-of (fn [schema] {:o/t {:schema schema}})
        wanted {:int [:ready-to-lower nil]
                [:or :int :double] [:unsupported :path-not-an-integer]}]
    (doseq [[schema expected] wanted]
      (testing [:guard-redundancy schema]
        (let [read [:get [:var :state] :x]
              artifact {:domain {:types {:o/state {:schema [:map {:closed true} [:x schema]]}
                                         :o/input {:schema [:enum :go]}}}
                        :laws {}
                        :machines {:o/m {:state :o/state
                                         :invariants []
                                         :transitions
                                         {:o/go {:state :o/state :input :o/input
                                                 :guard [:and [:<= 0 1] ((gap 0) read)]}}}}}]
          (is (= expected (refusal (redundancy/obligation
                                    artifact {:machine-id :o/m :transition :o/go
                                              :conjunct 1}))))))
      (testing [:compatibility schema]
        (let [side {:name :o/side :params {:x :o/t} :types (types-of schema)
                    :pre [:>= [:var :x] 0] :post ((gap 0) [:var :x])}]
          (is (= [expected expected]
                 (map refusal (compat/compatibility-obligations side side))))))
      (testing [:refinement schema]
        (let [declared (vals (refine/obligations
                              {:types (types-of schema) :vars {:x :o/t}}
                              {:pre [:>= [:var :x] 1] :post [:>= [:var :x] 1]
                               :frame #{} :stmt [:skip]}))]
          (is (seq declared))
          (is (= #{expected} (set (map refusal declared)))))))))

(def ^:private gen-claim
  "Claims many of which hold at every integer."
  (gen/let [k (gen/choose -2 2)
            shape (gen/elements [:gap :split :not-between :bounded])]
    (case shape
      :gap (gap k)
      :split (fn [read] [:or [:< read k] [:= read k] [:>= read [:+ k 1]]])
      :not-between (fn [read] [:not [:and [:> read k] [:< read [:+ k 1]]]])
      :bounded (fn [read] [:<= read [:+ k 2]]))))

(def ^:private gen-case
  (gen/tuple (gen/elements (sort (keys places))) (gen/elements (sort-by str (keys types)))
             gen-claim))

(defn- judge
  "What `backend` answers for one generated law, and where the law is false."
  [backend run [place schema claim]]
  (let [artifact (compiled (spec run place schema claim))
        proved (proof/prove! artifact backend)
        bundle (evidence/bundle proved {:module "typed"})]
    {:case [place schema]
     :proven? (= :proven (get-in bundle [:laws (keyword run "law") :status]))
     :false-at (false-at artifact run place schema)}))

(defn- true-of-the-integers
  "A backend that proves what holds at every integer near 0: it knows of no
   other values, as the kernel does not."
  []
  (letfn [(value [term x]
            (cond (symbol? term) x
                  (seq? term) (let [[head a b] term]
                                (({'+ + '- - '* *} head) (value a x) (value b x)))
                  :else term))
          (holds? [[head a b c] x]
            (case head
              => (or (not (holds? a x)) (holds? b x))
              And (and (holds? a x) (holds? b x))
              Or (or (holds? a x) (holds? b x))
              Not (not (holds? a x))
              (({'= = '< < '<= <= '> > '>= >=} head) (value b x) (value c x))))]
    {:prove (fn [{:keys [prop] :as lowered}]
              (if (every? #(holds? prop %) (range -9 10))
                (assoc (select-keys lowered [:theorem :params :prop :tactics]) :status :proven)
                {:status :refused}))
     :verify (constantly true)}))

(defn- never-proves-a-false-law!
  [found least-proven]
  (is (= [] (filter #(and (:proven? %) (seq (:false-at %))) found)))
  (testing "the run is not vacuous"
    (is (<= least-proven (count (filter :proven? found))))
    (is (<= least-proven (count (filter (comp seq :false-at) found))))))

(deftest a-proven-law-holds-at-every-admitted-value
  (never-proves-a-false-law!
   (mapv #(judge (true-of-the-integers) "t" (gen/generate gen-case 30 %)) (range 400))
   30))

(deftest ^:kernel a-law-the-kernel-proves-holds-at-every-admitted-value
  (let [store (.toFile (Files/createTempDirectory "hive-domain-typed"
                                                  (make-array FileAttribute 0)))]
    (if-let [ports (workspace/ansatz-ports store)]
      (never-proves-a-false-law!
       (mapv #(judge (proof/ansatz-backend ports) (str "t" (System/nanoTime))
                     (gen/generate gen-case 30 %))
             (range 90))
       6)
      (kernel/skip! "the typed laws were not measured"))))
