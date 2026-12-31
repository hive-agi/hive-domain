(ns hive-domain.inductive-fragment-test
  "The step obligation quantifies every field it reads over Int, inside the
   bounds of the MACHINE's state type. Each machine here has an invariant false
   at a reachable state and falls outside that reading: a transition over a
   wider state type (which `check` refuses too), a field that is no integer, a
   field that may be absent. Its obligation is refused with a reason, never proven."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.deadlock :as deadlock]
            [hive-domain.evidence :as evidence]
            [hive-domain.expr :as expr]
            [hive-domain.kernel-skip :as kernel]
            [hive-domain.proof :as proof]
            [hive-domain.workspace :as workspace])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private n [:get [:var :state] :n])
(def ^:private x [:get [:var :state] :x])
(def ^:private y [:get [:var :state] :y])

(defn- spec
  "A one-transition machine under ids in the namespace `run`."
  [run {:keys [state step-state initial domain step-domain guard updates terminal assertion]}]
  (let [id #(keyword run %)]
    {:domain/id (id "v1")
     :domain/version "1.0.0"
     :types (cond-> {(id "state") state
                     (id "input") [:map {:closed true} [:by [:int {:min 1 :max 1}]]]}
              step-state (assoc (id "wide") step-state))
     :operations {}
     :laws {(id "law") {:kind :invariant :params {:state (id "state")}
                        :assert assertion :targets #{:ansatz}}}
     :machines {(id "machine")
                (cond-> {:state (id "state") :initial initial :commands {}
                         :invariants [(id "law")] :liveness [] :terminal terminal
                         :transitions
                         {(id "move") (cond-> {:id (id "move")
                                               :state (id (if step-state "wide" "state"))
                                               :input (id "input")
                                               :input-domain [{:by 1}]
                                               :guard guard
                                               :updates updates}
                                        step-domain (assoc :state-domain step-domain))}}
                  domain (assoc :state-domain domain))}}))

(defn- halved
  "A machine that copies 0.5 from `y` to `x`, both of the type `schema`."
  [schema]
  {:state [:map {:closed true} [:x schema] [:y schema]]
   :initial {:x 0 :y 0.5}
   :domain [{:x 0 :y 0.5} {:x 0.5 :y 0.5}]
   :guard [:= x 0]
   :updates {:x y}
   :terminal [:not= x 0]
   :assertion [:or [:<= x 0] [:>= x 1]]})

(def ^:private machines
  "Name -> `[machine reason]`: a machine whose invariant is false, and why its
   step is refused."
  {"wider-step" [{:state [:map {:closed true} [:n [:int {:min 0 :max 1}]]]
                  :step-state [:map {:closed true} [:n [:int {:min 0 :max 3}]]]
                  :initial {:n 0}
                  :step-domain (mapv #(hash-map :n %) (range 4))
                  :guard [:< n 3]
                  :updates {:n [:+ n 1]}
                  :terminal [:= n 3]
                  :assertion [:<= n 1]}
                 :transition-state-differs]
   "float" [(halved [:or :int :double]) :path-not-an-integer]
   "any" [(halved :any) :path-not-an-integer]
   "quantified-float" [(assoc (halved [:or :int :double])
                              :assertion [:every [:k [:literal [0]]]
                                          [:or [:<= x [:var :k]] [:>= x [:+ [:var :k] 1]]]])
                       :path-not-an-integer]
   "optional" [{:state [:map {:closed true}
                        [:n [:int {:min 0 :max 1}]]
                        [:y {:optional true} [:int {:min 0 :max 0}]]]
                :initial {:n 0}
                :domain [{:n 0} {:n 1}]
                :guard [:and [:= n 0] [:not= y 0]]
                :updates {:n [:+ n 1]}
                :terminal [:= n 1]
                :assertion [:<= n 0]}
               :path-not-an-integer]
   "optional-flag" [{:state [:map {:closed true}
                             [:n [:int {:min 0 :max 1}]]
                             [:y {:optional true} :boolean]]
                     :initial {:n 0}
                     :domain [{:n 0} {:n 1}]
                     :guard [:and [:= n 0] [:not= y true] [:not= y false]]
                     :updates {:n [:+ n 1]}
                     :terminal [:= n 1]
                     :assertion [:<= n 0]}
                    :path-not-an-integer]})

(defn- compiled
  "The artifact of `spec`. `check` refuses the transition of `wider-step`, so
   that machine is compiled unchecked: the lowering must refuse it by itself."
  [label spec]
  (if (= "wider-step" label)
    (domain/compile-unchecked (domain/normalize spec))
    (domain/compile-domain spec)))

(defn- false-somewhere?
  "Whether the machine's invariant is false at a state it reaches."
  [artifact]
  (let [[machine-id machine] (first (:machines artifact))
        assertion (:expression (val (first (:laws artifact))))
        initial (get-in artifact [:domain :machines machine-id :initial])]
    (boolean (some #(not (expr/holds? assertion {:state %}))
                   (:states (deadlock/reachable (assoc machine :initial initial) 10))))))

(deftest a-step-outside-the-integer-reading-is-refused-with-its-reason
  (doseq [[run [machine reason]] machines]
    (testing run
      (let [artifact (compiled run (spec run machine))
            step (first (filter #(= :inductive-step (:kind %))
                                (vals (proof/machine-obligations artifact))))]
        (is (= (if (= "wider-step" run) [:transition-state-differs]
                 [:reachable-violates-invariant])
               (mapv :reason (:errors (domain/check (spec run machine))))))
        (is (false-somewhere? artifact) "its invariant is false")
        (is (= {:status :unsupported :reason reason}
               (select-keys step [:status :reason])))))))

(deftest a-law-over-a-field-that-is-no-integer-is-refused
  (doseq [run ["float" "any"]
          :let [artifact (domain/compile-domain (spec run (first (get machines run))))
                law (val (first (proof/obligations artifact)))]]
    (testing run
      (is (= [:unsupported :path-not-an-integer]
             [(:status law) (get-in law [:refusal :reason])])))))

(deftest ^:kernel the-kernel-pipeline-proves-none-of-them
  (let [store (.toFile (Files/createTempDirectory "hive-domain-fragment"
                                                  (make-array FileAttribute 0)))]
    (if-let [ports (workspace/ansatz-ports store)]
      (doseq [[label [machine _]] machines]
        (testing label
          (let [run (str label (System/nanoTime))
                proved (proof/prove! (compiled label (spec run machine))
                                     (proof/ansatz-backend ports))
                bundle (evidence/bundle proved {:module "fragment"})
                entry #(get-in bundle (conj % (keyword run "law") :status))]
            (is (= :unproven (entry [:machines (keyword run "machine") :invariants])))
            ;; as a plain law `wider-step` is true over the machine's type, 0..1,
            ;; so only `check` keeps its bundle from being `:verified`
            (when (not= "wider-step" label)
              (is (not= :verified (evidence/run-verdict (:domain proved) bundle))))
            (when (#{"float" "any"} label)
              (is (= :unproven (entry [:laws])))))))
      (kernel/skip! "the fragment probes were not measured"))))
