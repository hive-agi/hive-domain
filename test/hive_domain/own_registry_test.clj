(ns hive-domain.own-registry-test
  "A type with a `:registry` of its own, at any depth, is refused by `check`,
   and where it comes without `check` nothing is proven of it.

   Under a local registry `:s/small` may be 0..3 while the domain's `:s/small`
   is 0..1. Read by the domain's name, the type stated `n <= 1` as a bound, and
   the invariant `n <= 1`, false at n = 2, was stamped :proven."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.test.check.generators :as gen]
            [hive-domain.compat :as compat]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.examples.refine :as refine]
            [hive-domain.expr :as expr]
            [hive-domain.kernel-skip :as kernel]
            [hive-domain.own-registry :as own-registry]
            [hive-domain.proof :as proof]
            [hive-domain.workspace :as workspace])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private n [:get [:var :state] :n])

(defn- spec
  "A counter that steps `n` through the consecutive `states`, up or down, and
   sets `m` to the same value, with one invariant `claim`. `n-type` and
   `m-type` are the field types, `:state` the properties of the state's map,
   `:types` more domain types. The law keeps its id in the namespace `run`, so
   a kernel meets each theorem name once."
  [run {:keys [states n-type m-type types state]} claim]
  (let [[start] states
        end (last states)
        op (if (< start end) :+ :-)
        law (keyword run "claim")]
    {:domain/id :s/v1
     :domain/version "1.0.0"
     :types (merge {:s/small [:int {:min 0 :max 1}]
                    :s/input [:map {:closed true} [:by [:int {:min 1 :max 1}]]]
                    :s/state [:map (merge {:closed true} state) [:n n-type] [:m m-type]]}
                   types)
     :operations {}
     :laws {law {:kind :invariant :params {:state :s/state} :assert claim
                 :targets #{:ansatz}}}
     :machines {:s/machine
                {:state :s/state :initial {:n start :m start} :commands {} :liveness []
                 :state-domain (mapv #(hash-map :n % :m %) states)
                 :invariants [law]
                 :terminal [:= n end]
                 :transitions {:s/go {:id :s/go :state :s/state :input :s/input
                                      :input-domain [{:by 1}]
                                      :guard [(if (= :+ op) :< :>) n end]
                                      :updates {:n [op n 1] :m [op n 1]}}}}}}))

(def ^:private wide [:int {:min 0 :max 3}])
(def ^:private low [:int {:min -3 :max 0}])
(def ^:private local {:registry {:s/small wide}})
(def ^:private nested [:and :int [:and local :s/small]])
(def ^:private any-integer [:and {:registry {:nat-int :int}} :nat-int])

(def ^:private shadowed
  "Case -> `[path machine claim]`: where the registry is, and a claim false at a
   reachable state. N and a to e are the inputs of review
   a review; each was :proven by the kernel."
  (let [up {:states [0 1 2 3] :n-type wide :m-type wide}
        down {:states [0 -1 -2 -3] :n-type low :m-type low}
        at-most-1 [:<= n 1]
        not-negative [:>= n 0]]
    {"N, in a member of the read field"
     [[:s/state :n] (assoc up :n-type nested) at-most-1]
     "a, in an updated field no law reads"
     [[:s/state :m] (assoc up :m-type [:and local :s/small]) at-most-1]
     "a, the same with :int in front"
     [[:s/state :m] (assoc up :m-type nested) at-most-1]
     "b, one member deeper"
     [[:s/state :n] (assoc up :n-type [:and :int nested]) at-most-1]
     "c, in a domain type the field names"
     [[:s/alias] (assoc up :n-type :s/alias :types {:s/alias nested}) at-most-1]
     "d, a built-in name in a field no law reads"
     [[:s/state :m] (assoc down :m-type any-integer) not-negative]
     "e, a built-in name in the read field"
     [[:s/state :n] (assoc down :n-type [:and :int any-integer]) not-negative]
     "on the field"
     [[:s/state :n] (assoc up :n-type [:and local :int :s/small]) at-most-1]
     "on the state, above a type that names it"
     [[:s/state] (assoc up :state local :n-type :s/alias :types {:s/alias [:and :int :s/small]})
      at-most-1]}))

(defn- by-statement
  "A backend that proves an obligation of `artifact` when it holds at every
   integer the obligation's own bounds admit: like the kernel, it believes the
   bounds it is given."
  [artifact]
  (let [declared (merge (proof/obligations artifact) (proof/machine-obligations artifact))
        within? (fn [{lo :min hi :max} x] (and (or (nil? lo) (<= lo x)) (or (nil? hi) (<= x hi))))]
    {:prove (fn [{:keys [law] :as lowered}]
              (let [{:keys [expression bounds]} (get declared law)
                    xs (filter #(within? (get bounds [:state :n]) %) (range -9 10))]
                (if (every? #(expr/holds? expression {:state {:n %}}) xs)
                  (assoc (select-keys lowered [:theorem :params :prop :tactics])
                         :status :proven)
                  {:status :refused :reason :kernel-refused :error "counterexample"})))
     :verify (constantly true)}))

(defn- unchecked [spec] (domain/compile-unchecked (domain/normalize spec)))

(defn- pipeline
  "Prove, bundle, audit and rule on the compiled `artifact`."
  [artifact backend]
  (let [bundle (evidence/bundle (proof/prove! artifact backend) {:module "own-registry"})
        status (comp :status first vals)]
    {:bundle bundle
     :found {:law (status (:laws bundle))
             :invariant (status (get-in bundle [:machines :s/machine :invariants]))
             :audit (evidence/audit bundle)
             :verdict (evidence/run-verdict (:domain artifact) bundle)
             :verify (:ok? (evidence/verify artifact backend bundle))}}))

(def ^:private nothing-proven
  {:law :unproven :invariant :unproven :audit [] :verdict :nothing-established :verify false})

(deftest check-refuses-a-local-registry-wherever-it-is
  (doseq [[where [path machine claim]] shadowed
          :let [wanted [{:kind :type :subject [:type (first path)]
                         :reason :type-with-own-registry :path (into [:types] path)}]
                input (spec "s" machine claim)]]
    (testing where
      (is (= [false wanted] ((juxt :valid? :errors) (domain/check input))))
      (is (= wanted (try (domain/compile-domain input) nil
                         (catch clojure.lang.ExceptionInfo e (:errors (ex-data e)))))))))

(deftest check-refuses-it-in-a-type-nothing-uses
  (is (= [[:types :s/spare :list]]
         (map :path (:errors (domain/check
                              (spec "s" {:states [0 1] :n-type wide :m-type wide
                                         :types {:s/spare [:map [:list [:vector [:or :int nested]]]]}}
                                    [:>= n 0])))))))

(deftest a-registry-key-in-a-value-is-data
  (let [found #(own-registry/path {:s/x {:schema [:and {:registry {}} :int]}} %)]
    (doseq [form [[:map {:default {:registry 1}} [:n :int]]
                  [:int {:min 0 :json-schema/example {:registry 1}}]
                  [:map [:n {:default {:registry {:s/small :int}}} :int]]
                  [:enum {:default 1} {:registry 1}]
                  [:enum nil {:registry {}}]
                  [:enum :s/x [:and {:registry {}} :int]]
                  [:= {:default 1} {:registry {}}]]]
      (testing (pr-str form) (is (nil? (found form)))))
    (testing "a registry is one wherever Malli reads properties"
      (doseq [[path form] [[[] [:int {:registry {}}]]
                           [[] [:enum {:registry {}} 2]]
                           [[] [:vector {:registry nil} :int]]
                           [[:n] [:map [:n {:registry {}} :int]]]
                           [[:n] [:map {:closed true} [:n [:and :int [:and {:registry {}} :int]]]]]
                           [[:n] [:map [:n {:default 1} [:maybe :s/x]]]]
                           [[] [:multi {:dispatch :k} [:a [:map {:registry {}}]]]]
                           [[] [:orn [:a {:registry {}} :int]]]
                           [[] [:map-of :int [:maybe {:registry {}} :int]]]
                           [[] '(:and :int (:and {:registry {}} :int))]]]
        (testing (pr-str form) (is (= path (found form))))))))

(deftest the-key-of-an-entry-is-not-the-head-of-a-form
  (doseq [[head & properties] [[:map] [:orn] [:andn] [:catn] [:altn] [:multi {:dispatch :k}]]
          entry-key [:re :fn := :enum]
          :let [form (-> [head]
                         (into properties)
                         (conj [entry-key [:and {:registry {}} :int]]))]]
    (testing (pr-str form)
      (is (= (if (= :map head) [entry-key] []) (own-registry/path {} form))))))

(deftest a-type-two-fields-share-is-searched-once
  (let [levels 16
        id #(keyword "s" (str "level-" %))
        types (fn [end]
                (into {(id levels) {:schema end}}
                      (for [i (range levels)]
                        [(id i) {:schema [:map [:a (id (inc i))] [:b (id (inc i))]]}])))
        calls (atom 0)
        below @#'own-registry/below
        found (fn [end]
                (reset! calls 0)
                (with-redefs-fn {#'own-registry/below (fn [& args]
                                                        (swap! calls inc)
                                                        (apply below args))}
                  #(own-registry/refusal (types end) {:state (id 0)})))]
    (is (nil? (found :int)))
    (is (< @calls (* 10 levels)))
    (testing "and one at the end is still found, by its first path"
      (is (= {:reason :type-with-own-registry :paths [(into [:state] (repeat levels :a))]}
             (found [:int {:registry {}}]))))
    (testing "each parameter is searched by itself"
      (is (= [[:x] [:y]]
             (:paths (own-registry/refusal {:s/t {:schema nested}} {:x :s/t :y :s/t})))))))

(defn- proves-nothing-unchecked!
  [run backend-of [_ machine claim]]
  (let [artifact (unchecked (spec run machine claim))]
    (is (= nothing-proven (:found (pipeline artifact (backend-of artifact)))))
    (is (= #{:type-with-own-registry}
           (into #{(:reason (:refusal (first (vals (proof/obligations artifact)))))}
                 (map :reason)
                 (vals (proof/machine-obligations artifact)))))))

(deftest nothing-is-proven-of-one-that-came-without-check
  (doseq [[where input] shadowed]
    (testing where (proves-nothing-unchecked! "s" by-statement input))))

(deftest ^:kernel the-kernel-is-not-asked-about-a-local-registry
  (if-let [ports (workspace/ansatz-ports
                  (.toFile (Files/createTempDirectory "hive-domain-registry"
                                                      (make-array FileAttribute 0))))]
    (doseq [[where input] shadowed]
      (testing where
        (proves-nothing-unchecked! (str "s" (System/nanoTime))
                                   (constantly (proof/ansatz-backend ports)) input)))
    (kernel/skip! "the local registries were not measured")))

(deftest a-stored-stamp-over-such-a-type-is-refused
  (doseq [[where [_ machine claim]] shadowed
          :let [artifact (unchecked (spec "s" machine claim))
                bundle (with-redefs [own-registry/path (constantly nil)]
                         (let [read (unchecked (spec "s" machine claim))]
                           (:bundle (pipeline read (by-statement read)))))]
          :when (= :proven (-> bundle :machines vals first :invariants vals first :status))]
    (testing where
      (is (= :unsupported (evidence/run-verdict (:domain artifact) bundle)))
      (is (false? (:ok? (evidence/verify artifact (by-statement artifact) bundle)))))))

(deftest contracts-and-triples-bring-types-check-never-saw
  (let [types {:s/small {:schema [:int {:min 0 :max 1}]} :s/x {:schema nested}}
        side {:name :s/side :params {:x :s/x} :types types
              :pre [:>= [:var :x] 0] :post [:<= [:var :x] 1]}
        refused {:reason :type-with-own-registry :paths [[:x]]}]
    (is (= [refused refused] (map :refusal (compat/compatibility-obligations side side))))
    (is (= #{refused}
           (set (map :refusal
                     (vals (refine/obligations {:types types :vars {:x :s/x}}
                                               {:pre [:>= [:var :x] 0] :post [:<= [:var :x] 1]
                                                :frame #{} :stmt [:skip]}))))))))

;; --- any depth -------------------------------------------------------------------

(defn- gen-form
  "`[form types]`: a form that admits exactly the integers of `leaf`, wrapped
   `depth` times, and the domain types it names, their ids led by `prefix`."
  [prefix leaf depth]
  (if (zero? depth)
    (gen/return [leaf {}])
    (gen/let [[form types] (gen-form prefix leaf (dec depth))
              wrap (gen/elements [:local :local :before :after :alias :unrelated])
              local-name (gen/elements [:s/small :nat-int :pos-int])]
      (case wrap
        :local [[:and {:registry {local-name leaf}} local-name] types]
        :before [[:and :int form] types]
        :after [[:and form :int] types]
        :alias (let [id (keyword "s" (str prefix "-alias-" depth))] [id (assoc types id form)])
        :unrelated [[:and {:registry {:s/unused :string}} form] types]))))

(def ^:private gen-case
  "`[machine claim]`: a counter whose field types carry registries at random
   depths, and a claim that holds at its first state."
  (gen/let [[states leaf] (gen/elements [[[0 1 2 3] wide] [[0 -1 -2 -3] low]])
            [n-type n-types] (gen/bind (gen/choose 0 4) #(gen-form "n" leaf %))
            [m-type m-types] (gen/bind (gen/choose 0 4) #(gen-form "m" leaf %))
            k (gen/elements states)]
    [{:states states :n-type n-type :m-type m-type :types (merge n-types m-types)}
     [(if (= 1 (second states)) :<= :>=) n k]]))

(def ^:private cases (delay (mapv #(gen/generate gen-case 30 %) (range 300))))

(defn- judged
  "Each generated case: whether its types hold a registry, whether `check`
   accepts it, whether its claim is false at a reachable state, and whether the
   invariant is proven without `check`."
  []
  (mapv (fn [[{:keys [states] :as machine} claim]]
          (let [input (spec "s" machine claim)
                artifact (unchecked input)
                {:keys [found]} (pipeline artifact (by-statement artifact))]
            {:registry? (boolean (some #(and (map? %) (contains? % :registry))
                                       (tree-seq coll? seq (:types input))))
             :valid? (:valid? (domain/check input))
             :false? (not-every? #(expr/holds? claim {:state {:n %}}) states)
             :proven? (or (= :proven (:invariant found)) (:verify found))
             :machine machine :claim claim}))
        @cases))

(deftest an-invariant-exploration-refutes-is-never-proven
  (let [found (judged)
        having (fn [& ks] (count (filter #(every? % ks) found)))]
    (is (= [] (filter #(and (:false? %) (:proven? %)) found)))
    (is (= [] (filter #(= (or (:registry? %) (:false? %)) (:valid? %)) found))
        "check refuses exactly the domains with a registry or a false claim")
    (is (= 0 (having :registry? :proven?)))
    (testing "the run is not vacuous"
      (is (< 5 (having :valid? :proven?)))
      (is (< 100 (having :registry? :false?))))
    (testing "without the rule false claims are proven"
      (is (< 10 (with-redefs [own-registry/path (constantly nil)]
                  (count (filter #(and (:false? %) (:proven? %)) (judged)))))))))
