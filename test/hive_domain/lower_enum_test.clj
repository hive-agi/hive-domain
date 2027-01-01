(ns hive-domain.lower-enum-test
  "Closed `:enum` and `:boolean` paths in the Ansatz lowering: member i is coded
   i, equality and membership against members lower to integer comparisons,
   and everything else on such a path is refused with a reason."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.test.check.clojure-test :refer [defspec]]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]
            [hive-domain.core :as domain]
            [hive-domain.expr :as expr]
            [hive-domain.lower.ansatz :as lower]
            [hive-domain.lower.bounds :as bounds]
            [hive-domain.proof :as proof]
            [hive-test.trifecta :refer [deftrifecta]]
            [hive-domain.lower.inductive :as inductive]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def phase [:get [:var :state] :phase])
(def stage [:get [:var :state] :stage])
(def other [:get [:var :state] :other])
(def ok [:get [:var :state] :ok])
(def n [:get [:var :state] :n])

(def members [:idle :running :done])

(def encodings
  {[:state :phase] members
   [:state :stage] members
   [:state :other] [:red :green]
   [:state :ok] [false true]})

(defn- obligation
  ([expression] (obligation :demo/law expression))
  ([law expression]
   {:law law :status :ready-to-lower :expression expression
    :encodings encodings :bounds {[:state :n] {:min 0 :max 3}}}))

(deftrifecta lower-encodes-closed-enums
  hive-domain.lower.ansatz/lower
  {:golden-path "test/golden/lower_ansatz_enum.edn"
   :cases {:equality (obligation :demo/eq [:= phase :running])
           :inequality (obligation :demo/neq [:not= phase :idle])
           :membership (obligation :demo/in [:in phase #{:idle :done}])
           :same-encoding (obligation :demo/same [:= phase stage])
           :boolean-path (obligation :demo/ok [:implies ok [:> n 0]])
           :ordering-refused (obligation :demo/lt [:< phase 2])
           :arithmetic-refused (obligation :demo/plus [:= [:+ phase 1] 2])
           :outside-refused (obligation :demo/nope [:= phase :paused])
           :mixed-refused (obligation :demo/mixed [:= phase other])
           :vector-membership-refused (obligation :demo/vec
                                                  [:in phase [:literal [:idle]]])
           :conditional-member (obligation :demo/if-member
                                           [:= phase [:if ok :running :done]])
           :chained-members (obligation :demo/chain [:= phase stage :idle])}
   :gen (gen/fmap obligation
                  (gen/elements [[:= phase :done] [:in phase #{:running}]
                                 [:< phase 1] [:= phase other] ok]))
   :pred (fn [result] (contains? #{:lowered :unsupported} (:status result)))
   :num-tests 30
   :mutations [["ordering-on-codes"
                (fn [o] {:status :lowered :law (:law o)
                         :prop (list '< 'Int 'state_phase 2)})]]})

(deftest the-table-and-the-range-are-stated-on-the-theorem
  (let [result (lower/lower (obligation :demo/neq [:not= phase :idle]))]
    (is (= {[:state :phase] {:idle 0 :running 1 :done 2}} (:encodings result)))
    (is (= '(=> (>= Int state_phase 0)
                (=> (<= Int state_phase 2) (Not (= Int state_phase 0))))
           (:prop result)))
    (testing "an encoded path states its range, never a bound of its own"
      (is (not (contains? result :bounds)))))
  (testing "a membership is a disjunction over the codes in ascending order"
    (is (= '(Or (= Int state_phase 0) (= Int state_phase 2))
           (-> (lower/lower (obligation [:in phase #{:done :idle}]))
               :prop (nth 2) (nth 2)))))
  (testing "a law reading no encoded path reports no table"
    (is (not (contains? (lower/lower (obligation [:> n 0])) :encodings)))))

(deftest what-would-state-the-encoding-is-refused
  (let [reason #(select-keys (lower/lower (obligation %)) [:status :reason])]
    (is (= {:status :unsupported :reason :encoded-path-outside-equality}
           (reason [:<= phase stage])))
    (is (= {:status :unsupported :reason :encoded-path-outside-equality}
           (reason [:= [:* 2 phase] 0])))
    (is (= {:status :unsupported :reason :literal-outside-encoding}
           (reason [:in phase #{:idle :paused}])))
    (is (= {:status :unsupported :reason :mixed-encodings}
           (reason [:not= phase other])))
    (is (= {:status :unsupported :reason :encoded-path-compared-with-a-term}
           (reason [:= phase n])))
    (is (= {:status :unsupported :reason :encoded-path-as-proposition}
           (reason [:and phase true])))
    (testing "an integer literal is not a member, even one equal to a code"
      (is (= {:status :unsupported :reason :literal-outside-encoding}
             (reason [:= phase 1]))))))

;; --- the lowered theorem says what the law says ----------------------------

(defn- surface-value
  [term integers]
  (cond
    (integer? term) term
    (symbol? term) (get integers term)
    :else (let [[head a b] term]
            ((case head + + - - * *)
             (surface-value a integers) (surface-value b integers)))))

(defn- surface-holds?
  [prop integers]
  (let [[head a b c] prop
        compared (fn [f] (f (surface-value b integers) (surface-value c integers)))]
    (case head
      = (compared =) < (compared <) <= (compared <=) > (compared >) >= (compared >=)
      Not (not (surface-holds? a integers))
      And (and (surface-holds? a integers) (surface-holds? b integers))
      Or (or (surface-holds? a integers) (surface-holds? b integers))
      => (or (not (surface-holds? a integers)) (surface-holds? b integers)))))

(def ^:private gen-atom
  (gen/one-of
   [(gen/fmap (fn [[op m]] [op phase m])
              (gen/tuple (gen/elements [:= :not=]) (gen/elements members)))
    (gen/fmap (fn [ms] [:in phase (set ms)]) (gen/vector (gen/elements members) 0 3))
    (gen/fmap (fn [op] [op phase stage]) (gen/elements [:= :not=]))
    (gen/return ok)
    (gen/fmap (fn [[op k]] [op n k])
              (gen/tuple (gen/elements [:= :< :>=]) (gen/choose 0 3)))]))

(def ^:private gen-law
  (gen/recursive-gen
   (fn [inner]
     (gen/one-of [(gen/fmap (fn [[a b]] [:and a b]) (gen/tuple inner inner))
                  (gen/fmap (fn [[a b]] [:or a b]) (gen/tuple inner inner))
                  (gen/fmap (fn [[a b]] [:implies a b]) (gen/tuple inner inner))
                  (gen/fmap (fn [a] [:not a]) inner)]))
   gen-atom))

(defn- code [members value] (.indexOf ^java.util.List members value))

(defspec the-encoded-theorem-holds-exactly-when-the-law-does 300
  (prop/for-all [law gen-law
                 p (gen/elements members)
                 s (gen/elements members)
                 o gen/boolean
                 k (gen/choose 0 3)]
    (let [result (lower/lower (obligation law))
          state {:phase p :stage s :ok o :n k}
          integers {'state_phase (code members p) 'state_stage (code members s)
                    'state_ok (if o 1 0) 'state_n k}]
      (and (= :lowered (:status result))
           (= (boolean (expr/evaluate law {:state state}))
              (boolean (surface-holds? (:prop result) integers)))))))

(defspec a-code-outside-the-range-is-never-claimed 100
  (prop/for-all [law gen-law
                 bad (gen/elements [-1 3 7])]
    (let [result (lower/lower (obligation law))]
      (or (not (some #{[:state :phase]} (lower/paths law)))
          (surface-holds? (:prop result)
                          {'state_phase bad 'state_stage 0 'state_ok 0 'state_n 0})))))

(deftest schemas-say-which-paths-are-encoded
  (let [types {:t/phase {:schema [:enum :idle :running :done]}
               :t/state {:schema [:map [:phase :t/phase] [:ok :boolean]
                                  [:n [:int {:min 0}]] [:dup [:enum :a :a]]]}}]
    (is (= {[:state :phase] members [:state :ok] [false true]}
           (bounds/encodings types {:state :t/state}
                             [[:state :phase] [:state :ok] [:state :n]
                              [:state :dup] [:state :missing]])))
    (is (nil? (bounds/members types [:enum :a :a])))
    (is (= [false true] (bounds/members types :boolean)))))

;; --- a machine with an enum phase ------------------------------------------

(defn job
  "A job that starts, finishes and resets. `:job/idle-is-fresh` is inductive;
   `:job/never-done` holds initially and is broken by `:job/finish`."
  [ns-name]
  (let [id #(keyword ns-name %)]
    {:domain/id (id "v1")
     :domain/version "1.0.0"
     :types {(id "state") {:schema [:map {:closed true}
                                    [:phase [:enum :idle :running :done]]
                                    [:prev [:enum :idle :running :done]]
                                    [:n [:int {:min 0 :max 3}]]]}
             (id "input") {:schema [:map {:closed true} [:go :boolean]]}}
     :operations {}
     :laws {(id "idle-is-fresh") {:kind :invariant
                                  :params {:state (id "state")}
                                  :assert [:implies [:= phase :idle] [:= n 0]]
                                  :targets #{:ansatz}}
            (id "never-done") {:kind :invariant
                               :params {:state (id "state")}
                               :assert [:not= phase :done]
                               :targets #{:ansatz}}}
     :machines
     {(id "machine")
      {:state (id "state")
       :initial {:phase :idle :prev :idle :n 0}
       :commands {}
       :invariants [(id "idle-is-fresh") (id "never-done")]
       :liveness []
       :transitions
       {(id "start") {:id (id "start") :state (id "state") :input (id "input")
                      :input-domain [{:go true}]
                      :guard [:and [:= phase :idle] [:get [:var :input] :go]]
                      :updates {:phase :running :prev phase}}
        (id "finish") {:id (id "finish") :state (id "state") :input (id "input")
                       :input-domain [{:go true}]
                       :guard [:in phase #{:running}]
                       :updates {:phase :done :n 1}}
        (id "reset") {:id (id "reset") :state (id "state") :input (id "input")
                      :input-domain [{:go true}]
                      :guard [:= phase :done]
                      :updates {:phase :idle :n 0}}}}}}))

(def ^:private compiled (delay (domain/compile-domain (job "job"))))

(deftest an-enum-machine-lowers-every-obligation
  (let [declared (proof/machine-obligations @compiled)
        lowered (update-vals declared lower/lower)]
    (is (= 8 (count declared)))
    (is (every? #(= :lowered (:status %)) (vals lowered)))
    (testing "the guard is decided on the input, the update read through the code"
      (is (= '(=> (>= Int state_phase 0)
                  (=> (<= Int state_phase 2)
                      (=> (>= Int state_n 0)
                          (=> (<= Int state_n 3)
                              (=> (=> (= Int state_phase 0) (= Int state_n 0))
                                  (=> (Not (= Int state_phase 2))
                                      (=> (= Int state_phase 0) (= Int 0 0))))))))
             (:prop (get lowered (inductive/obligation-id :job/machine :job/never-done ["step" :job/start 1])))))
      (is (= {[:state :phase] {:idle 0 :running 1 :done 2}}
             (:encodings (get lowered (inductive/obligation-id :job/machine :job/never-done ["step" :job/start 1]))))))
    (testing "the step that breaks the invariant states a false goal"
      (is (= '(= Int 0 1)
             (->> (:prop (get lowered (inductive/obligation-id :job/machine :job/never-done ["step" :job/finish 1])))
                  (iterate #(nth % 2))
                  (drop-while #(= '=> (first %)))
                  first)))))
  (testing "the law obligations carry the table too"
    (is (= {[:state :phase] members}
           (:encodings (get (proof/obligations @compiled) :job/never-done))))))

(defn- start-obligation
  [job-spec]
  (let [spec (domain/normalize job-spec)]
    (get (inductive/obligations (:types spec) :job/machine
                                (get-in spec [:machines :job/machine])
                                (update-vals (:laws spec) #(assoc % :expression (:assert %))))
         (inductive/obligation-id :job/machine :job/never-done ["step" :job/start 1]))))

(defn- obligation-of
  "The lowering's own verdict on an update, below `compile-domain`, which
   refuses an update outside the state type before any lowering runs."
  [update-key update-value]
  (-> (job "job")
      (assoc-in [:machines :job/machine :transitions :job/start :updates update-key]
                update-value)
      start-obligation
      (select-keys [:status :reason :part :value])))

(deftest compile-domain-refuses-an-update-outside-the-type-first
  (is (= [:update-outside-type]
         (map :reason (:errors (domain/check
                                (assoc-in (job "job") [:machines :job/machine :transitions
                                                       :job/start :updates :phase]
                                          :paused)))))))

(deftest an-update-outside-the-encoding-is-refused
  (is (= {:status :unsupported :reason :literal-outside-encoding
          :part [:update :phase] :value :paused}
         (obligation-of :phase :paused)))
  (is (= {:status :unsupported :reason :encoded-update-not-a-member
          :part [:update :phase]}
         (obligation-of :phase [:if [:= phase :idle] :running :done])))
  (is (= {:status :unsupported :reason :update-mixes-encodings :part [:update :phase]}
         (obligation-of :phase n)))
  (testing "a path of the same members is assigned"
    (is (= {:status :ready-to-lower} (obligation-of :phase [:get [:var :state] :prev])))))

(deftest false-and-nil-updates-lower-only-when-encoded
  (let [step (fn [schema value]
               (-> (job "job")
                   (update-in [:types :job/state :schema] conj [:ok schema])
                   (assoc-in [:machines :job/machine :initial :ok] true)
                   (assoc-in [:machines :job/machine :transitions :job/start :updates :ok] value)
                   start-obligation))]
    (doseq [[schema value] [[:boolean false] [[:enum true nil] nil]]
            update [value [:literal value]]]
      (is (= :lowered (:status (lower/lower (step schema update)))) (pr-str update)))
    (is (= {:status :unsupported :reason :literal-outside-encoding
            :part [:update :ok] :value nil}
           (select-keys (step :boolean nil) [:status :reason :part :value])))))

(def four-valued-coverage
  "A `:case` coverage goal over two enums of four values, whose guards mix `:=`
   and `:in`."
  (let [members [:ok :blank :too-long :unknown-id]
        verdict [:get [:var :state] :verdict]
        g [:get [:var :state] :g]
        covered [:or [:= g :ok] [:in g #{:blank :too-long}] [:= g :unknown-id]]]
    {:law :demo/coverage :status :ready-to-lower
     :expression [:implies true
                  [:or [:and [:= verdict :ok] covered]
                   [:and [:in verdict #{:blank :too-long}] covered]
                   [:and [:= verdict :unknown-id] covered]]]
     :encodings {[:state :verdict] members
                 [:state :g] members}}))

(deftest a-four-valued-enum-coverage-lowers-to-a-linear-size-theorem
  (let [{:keys [status prop]} (lower/lower four-valued-coverage)
        forms (count (filter coll? (tree-seq coll? seq prop)))]
    (is (= :lowered status))
    (testing "the theorem has one part per branch and member, not one per combination"
      (is (<= forms 80) (str "prop forms: " forms)))
    (testing "every code assignment of both enums satisfies the theorem"
      (doseq [v (range 4) gv (range 4)]
        (is (true? (surface-holds? prop {'state_verdict v 'state_g gv}))
            (str [v gv]))))))
