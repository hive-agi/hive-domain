(ns hive-domain.machine-test
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [clojure.walk :as walk]
            [clojure.test.check.generators :as gen]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.expr :as expr]
            [hive-domain.machine :as machine]
            [hive-domain.proof :as proof]
            [hive-domain.transition :as transition]
            [hive-test.trifecta :refer [deftrifecta]]
            [malli.core :as m])
  (:import [java.io StringWriter]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private tiny
  '{:machine :tiny/counter
    :domain
    {:domain/id :tiny/v1
     :types {:tiny/state [:map {:closed true} [:n [:int {:min 0 :max 2}]]]
             :tiny/by [:int {:min 1 :max 2}]}
     :laws {:tiny/nonnegative {:kind :invariant :params {:state :tiny/state}
                               :assert [:>= [:get [:var :state] :n] 0]}
            :tiny/bounded {:kind :invariant :params {:state :tiny/state}
                           :assert [:<= [:get [:var :state] :n] 2]}
            :tiny/model-only {:kind :invariant :params {:state :tiny/state}
                              :assert true :targets #{:recife}}
            :tiny/test-only {:kind :invariant :params {:state :tiny/state}
                             :assert true :targets #{:sample}}
            :tiny/open {:kind :invariant :params {:state :tiny/state}
                        :assert true :targets #{:sample}}
            :tiny/recurs {:kind :always-eventually :params {:state :tiny/state}
                          :assert true}}
     :machines
     {:tiny/counter
      {:state :tiny/state :initial {:n 0}
       :invariants [:tiny/nonnegative :tiny/bounded :tiny/model-only :tiny/test-only :tiny/open]
       :liveness [:tiny/recurs]
       ;; advance stops at 2: the declared end
       :terminal [:= [:get [:var :state] :n] 2]
       :transitions
       {:tiny/advance {:id :tiny/advance :state :tiny/state :input :tiny/by
                       :input-domain [1 2]
                       :guard [:<= [:+ [:get [:var :state] :n] [:var :input]] 2]
                       :updates {:n [:+ [:get [:var :state] :n] [:var :input]]}}
        :tiny/retreat {:id :tiny/retreat :state :tiny/state :input :tiny/by
                       :input-domain [1 2]
                       :guard [:>= [:- [:get [:var :state] :n] [:var :input]] 0]
                       :state-domain [{:n 0} {:n 1}]
                       :updates {:n [:- [:get [:var :state] :n] [:var :input]]}}}}}}})

(def ^:private function-declaration
  '{:operation :plus/add
    :expr [:+ [:var :arg0] [:var :arg1]]
    :domain {:domain/id :plus/v1
             :types {:plus/number :int}
             :operations {:plus/add {:input [:plus/number :plus/number]
                                     :output :plus/number :law :plus/increases}}
             :laws {:plus/increases {:kind :relation
                                     :when [:>= [:var :arg1] 0]
                                     :assert [:>= [:var :output] [:var :input]]}}}})

(def ^:private test-ns 'hive-domain.machine-test)

(defn- layer-call? [form]
  (and (seq? form) (symbol? (first form))
       (= "hive-domain.machine" (namespace (first form)))))

(defn- expand
  "One expansion of the declaration macro, then one expansion of each layer
   macro it calls, spliced into a single flat `do`."
  [macro-name generated-name declaration & options]
  (binding [*ns* (the-ns test-ns)]
    (let [form (macroexpand-1 (list* macro-name generated-name declaration options))
          layers (mapcat (fn [sub]
                           (if (layer-call? sub)
                             (let [out (macroexpand-1 sub)]
                               (if (= 'do (first out)) (rest out) [out]))
                             [sub]))
                         (rest form))]
      (cons 'do layers))))

(defn- quietly [f]
  (binding [*err* (StringWriter.)] (f)))

(defn- generated-var [name]
  (ns-resolve test-ns name))

(defn- exception-data [f]
  (try (f) nil
       (catch Exception e
         (some ex-data (reverse (take-while some? (iterate ex-cause e)))))))

(defn- with-evidence-file [bundle f]
  (let [path (Files/createTempFile "hive-machine-" ".evidence.edn" (make-array FileAttribute 0))]
    (try
      (when bundle (evidence/write! (.toFile path) bundle))
      (f (str path))
      (finally (Files/deleteIfExists path)))))

(defn- evidence-for [artifact options]
  ;; Controlled build-time backend, not called from expansion.
  (evidence/bundle
   (proof/prove! artifact
                 {:prove (fn [lowered]
                           (if (some #(str/includes? (name (:theorem lowered)) %)
                                     ["nonnegative" "increases"])
                             (assoc (select-keys lowered [:theorem :params :prop]) :status :proven)
                             {:status :error :error "Not admitted by the test backend"}))
                  :verify (constantly true)})
   (merge {:module "fixture"} options)))

(def ^:private compiled-tiny (delay (domain/compile-domain (machine/declaration-spec tiny))))
(def ^:private tiny-bundle
  (delay (evidence-for @compiled-tiny
                       {:model-checks {:tiny/counter {:verdict :ok :distinct-states 3
                                                      :laws [:tiny/model-only :tiny/recurs]}}
                        :tests {:tiny/test-only {:seeds [7] :trials 20}}})))

(deftrifecta declaration-spec-is-the-model-built-for-evidence
  machine/declaration-spec
  {:gen (gen/elements [tiny function-declaration])
   :pred #(= % (domain/validate! %))
   :num-tests 20})

(deftrifecta evidence-address-is-the-spec-hash
  machine/declaration-hash
  {:gen (gen/fmap (fn [n] (assoc-in tiny [:domain :machines :tiny/counter :initial :n] n))
                 (gen/choose 0 2))
   :property-type :oracle
   :oracle #(evidence/spec-hash (:domain %))
   :num-tests 20})

(deftrifecta unchanged-data-has-no-effect-on-expansion
  machine/expansion
  {:apply? true
   :gen (gen/return ['TinyGolden tiny nil])
   :pred #(and (= 'do (first (:form %))) (= :missing (get-in % [:stamp :hive.proof/currency])))
   :num-tests 1})

(deftrifecta stamp-without-evidence-is-conservative
  machine/proof-stamp
  {:apply? true
   :gen (gen/fmap (fn [declaration] [declaration nil]) (gen/elements [tiny function-declaration]))
   :pred #(and (= :missing (:hive.proof/currency %))
               (every? (comp #{:unproven} :status)
                       (mapcat (comp vals %) [:invariants :liveness :laws])))
   :num-tests 20})

(deftest macroexpand-1-machine-golden
  (let [form (quietly #(expand 'hive-domain.machine/defmachine 'TinyGolden tiny))
        [_ proto [_ data-name data-form :as table] record initializer step1 step2 positional mapped initial-schema
         [_ held-name held-init :as held] establishment stamp-positional stamp-mapped result] form
        registry '{:tiny/state [:map {:closed true} [:n [:int {:min 0 :max 2}]]]
                   :tiny/by [:int {:min 1 :max 2}]}
        receiver '[:fn (clojure.core/fn [receiver] (clojure.core/instance? TinyGolden receiver))]
        stamp (machine/proof-stamp tiny nil)
        reference {:hive.proof/currency :missing
                   :declaration-hash (:declaration-hash stamp)
                   :machine :tiny/counter
                   :hive.proof/held (name held-name)
                   :hive.proof/digest (evidence/sha256 (evidence/canonical-form stamp))}]
    (is (= 'do (first form)))
    (is (= '(clojure.core/defprotocol TinyGoldenTransitions (advance [machine input]) (retreat [machine input])) proto))
    (is (= 'def (first table)))
    (is (true? (:private (meta data-name))))
    (is (= (mapv val (sort-by key (get-in @compiled-tiny [:machines :tiny/counter :transitions])))
           (eval data-form)))
    (is (= (list 'clojure.core/defrecord 'TinyGolden '[state] 'TinyGoldenTransitions
                 (list 'advance '[machine input]
                       (list 'hive-domain.transition/step (list 'clojure.core/nth data-name 0) 'state 'input))
                 (list 'retreat '[machine input]
                       (list 'hive-domain.transition/step (list 'clojure.core/nth data-name 1) 'state 'input)))
           record))
    (is (= '(clojure.core/defn initial-TinyGolden [] (->TinyGolden '{:n 0})) initializer))
    (doseq [[method step] [['advance step1] ['retreat step2]]]
      (is (= (list 'malli.core/=> method
                   [:=> {:registry (list 'quote registry)} [:cat receiver :tiny/by] [:maybe :tiny/state]]) step)))
    (is (= (list 'malli.core/=> '->TinyGolden
                 [:=> {:registry (list 'quote registry)} [:cat :tiny/state] receiver]) positional))
    (is (= (list 'malli.core/=> 'map->TinyGolden
                 [:=> {:registry (list 'quote registry)} [:cat [:map [:state :tiny/state]]] receiver]) mapped))
    (is (= (list 'malli.core/=> 'initial-TinyGolden [:=> [:cat] receiver]) initial-schema))
    (testing "the stamp is held once, in one private var, as string constants"
      (is (= 'def (first held)))
      (is (true? (:private (meta held-name))))
      (is (str/starts-with? (name held-name) "TinyGolden__proof__"))
      (is (= stamp (eval held-init)))
      (is (not-any? #(= stamp %) (tree-seq coll? seq form))
          "no form embeds the stamp as a literal"))
    (testing "loading the expansion establishes the held var for exactly the layer vars"
      (is (= (list (list 'var 'hive-domain.machine/establish!) (name held-name) (:hive.proof/digest reference)
                   ["->TinyGolden" "TinyGoldenTransitions" "advance" "initial-TinyGolden" "map->TinyGolden" "retreat"])
             establishment)))
    (is (= (list 'clojure.core/alter-meta! '(var ->TinyGolden) 'clojure.core/assoc :hive/proof (list 'quote reference)) stamp-positional))
    (is (= (list 'clojure.core/alter-meta! '(var map->TinyGolden) 'clojure.core/assoc :hive/proof (list 'quote reference)) stamp-mapped))
    (is (= '(var initial-TinyGolden) result))
    (is (= 15 (count form)))
    (doseq [sym (concat [(second proto) (second initializer)] (map first (drop 2 proto)))]
      (is (= reference (:hive/proof (meta sym)))))))

(deftest emitted-record-and-model-agree-on-the-whole-state-input-product
  (with-evidence-file
    @tiny-bundle
    (fn [path]
      (binding [*ns* (the-ns test-ns)]
        (eval (list 'hive-domain.machine/defmachine 'TinyRuntime tiny {:evidence-file path :on-stale :error})))
      (let [construct (generated-var '->TinyRuntime)
            state (get-in @compiled-tiny [:machines :tiny/counter])
            stamp (machine/proof-stamp tiny @tiny-bundle)]
        (is (= {:n 0} (:state ((generated-var 'initial-TinyRuntime)))))
        (doseq [sym '[TinyRuntimeTransitions ->TinyRuntime map->TinyRuntime initial-TinyRuntime advance retreat]]
          (is (= stamp (machine/layer-stamp (generated-var sym))) (str sym)))
        (doseq [[id step] (:transitions state)
                value (conj (:state-domain state) {:n 9})
                input (conj (:input-domain step) 3)
                :let [method (generated-var (symbol (name id)))]]
          (is (= (transition/step step value input) (method (construct value) input))
              (pr-str [id value input])))
        (let [schemas (get (m/function-schemas) test-ns)
              {:keys [input output]} (m/-function-info (:schema (get schemas 'advance)))]
          (is (m/validate input [(construct {:n 0}) 2]))
          (is (not (m/validate input [{:state {:n 0}} 2])))
          (is (not (m/validate input [(construct {:n 0}) 3])))
          (is (m/validate output {:n 2}))
          (is (m/validate output nil))
          (is (not (m/validate output {:n 3})))
          (is (every? #(contains? schemas %) '[retreat ->TinyRuntime map->TinyRuntime initial-TinyRuntime])))))))

(deftest stamps-use-machine-evidence-and-exact-declaration-hashes
  (let [bundle @tiny-bundle
        stamp (machine/proof-stamp tiny bundle)
        changed (assoc-in tiny [:domain :machines :tiny/counter :transitions :tiny/advance :guard]
                          [:= [:get [:var :state] :n] 0])
        c #(get % :hive.proof/currency)
        stale (machine/proof-stamp changed bundle)]
    (is (= :current (c stamp)))
    (is (= (:spec-hash bundle) (:declaration-hash stamp) (machine/declaration-hash tiny)))
    ;; its own obligations are proven, but they assume :tiny/bounded, which is not
    (is (= :unproven (get-in stamp [:invariants :tiny/nonnegative :status])))
    (is (seq (get-in stamp [:invariants :tiny/nonnegative :obligations])))
    (is (= :unproven (get-in stamp [:invariants :tiny/bounded :status])))
    (is (= {:status :model-checked :kind :invariant
            :model-checked {:machine :tiny/counter :distinct-states 3}}
           (dissoc (get-in stamp [:invariants :tiny/model-only]) :obligations)))
    (is (= {:status :tested :kind :invariant :tested {:seeds [7] :trials 20}}
           (dissoc (get-in stamp [:invariants :tiny/test-only]) :obligations)))
    (is (= :model-checked (get-in stamp [:liveness :tiny/recurs :status])))
    (is (= :stale (c stale)))
    (is (not= (:declaration-hash stamp) (:declaration-hash stale)))
    (is (every? #{:unproven} (map :status (concat (vals (:invariants stale)) (vals (:liveness stale))))))
    (is (= :stale (c (machine/proof-stamp tiny (assoc bundle :bundle/version 0)))))
    (is (= :stale (c (machine/proof-stamp tiny (assoc-in bundle [:machines :tiny/counter :liveness :tiny/recurs :status] :proven)))))
    (let [no-machine-proof (update bundle :machines dissoc :tiny/counter)]
      (is (= :proven (get-in no-machine-proof [:laws :tiny/nonnegative :status])))
      (is (= {:status :unproven} (get-in (machine/proof-stamp tiny no-machine-proof) [:invariants :tiny/nonnegative]))))))

(defn- held-stamp-of
  "The stamp the one held-stamp `def` of an expanded machine evaluates to."
  [form]
  (let [[[_ _ init]] (filter #(and (seq? %) (= 'def (first %))
                                   (str/includes? (name (second %)) "__proof__"))
                             form)]
    (eval init)))

(deftest expansion-warns-or-errors-but-never-promotes-stale-evidence
  (let [stderr (StringWriter.)
        form (binding [*err* stderr] (expand 'hive-domain.machine/defmachine 'TinyMissing tiny))
        stamp (held-stamp-of form)]
    (is (re-find #"WARNING:.*missing.*TinyMissing" (str stderr)))
    (is (= :missing (:hive.proof/currency stamp)))
    (is (= (set (get-in tiny [:domain :machines :tiny/counter :invariants])) (set (keys (:invariants stamp)))))
    (is (every? #{:unproven} (map :status (vals (:invariants stamp)))))
    (is (= :missing (:hive.proof/currency
                     (exception-data #(expand 'hive-domain.machine/defmachine 'TinyMissing tiny {:on-stale :error}))))))
  (with-evidence-file
    @tiny-bundle
    (fn [path]
      (let [changed (assoc-in tiny [:domain :machines :tiny/counter :initial :n] 1)
            stderr (StringWriter.)
            form (binding [*err* stderr]
                   (expand 'hive-domain.machine/defmachine 'TinyStale changed {:evidence-file path}))
            stamp (held-stamp-of form)
            data (exception-data #(expand 'hive-domain.machine/defmachine 'TinyStale changed
                                          {:evidence-file path :on-stale :error}))]
        (is (re-find #"WARNING:.*stale.*TinyStale" (str stderr)))
        (is (= :stale (:hive.proof/currency stamp)))
        (is (= {:status :unproven} (get-in stamp [:invariants :tiny/nonnegative])))
        (is (= {:name 'TinyStale :machine :tiny/counter :hive.proof/currency :stale}
               (select-keys data [:name :machine :hive.proof/currency])))))))

(deftest evidence-is-read-once-through-the-only-injected-capability
  (let [calls (atom [])
        prepared @tiny-bundle
        reader (fn [path] (swap! calls conj path) prepared)]
    (is (= (machine/proof-stamp tiny prepared) (machine/proof-stamp tiny "local.evidence.edn" reader)))
    (is (= ["local.evidence.edn"] @calls))
    (is (= :missing (:hive.proof/currency (machine/proof-stamp tiny nil reader))))
    (is (= ["local.evidence.edn"] @calls))
    (is (= (machine/expansion 'Injected tiny prepared)
           (machine/expansion 'Injected tiny "expand.evidence.edn" reader)))
    (is (= ["local.evidence.edn" "expand.evidence.edn"] @calls))
    (is (= :stale (:hive.proof/currency (machine/proof-stamp tiny "bad.edn" (fn [_] ::invalid)))))
    (with-evidence-file nil
      (fn [path]
        (spit path "not a bundle")
        (is (= :stale (:hive.proof/currency (machine/proof-stamp tiny path evidence/read))))
        (Files/deleteIfExists (.toPath (java.io.File. path)))
        (is (= :missing (:hive.proof/currency (machine/proof-stamp tiny path evidence/read))))))))

(defn- counted
  "Run `f` with expansion ports that count plan computations and evidence
   reads, serving `bundle` for every read. Returns `{:plans n :reads n}`."
  [bundle f]
  (let [plans (atom 0)
        reads (atom 0)]
    (binding [machine/*ports* {:read-evidence (fn [_path] (swap! reads inc) bundle)
                               :planned (fn [_name] (swap! plans inc))}]
      (quietly f))
    {:plans @plans :reads @reads}))

(def ^:private machine-layers
  '[machine-protocol machine-transitions machine-record
    machine-initial machine-schemas machine-stamps])

(defn- expand-layer
  "Expand a layer call through its short arities, which delegate to the
   longest one, until the form is no longer a `hive-domain.machine` call."
  [form]
  (loop [form form]
    (if (layer-call? form)
      (recur (macroexpand-1 form))
      form)))

(defn- expand-fully
  "Expand `macro-name`, then every layer macro it emits, once each."
  [macro-name generated-name declaration options]
  (binding [*ns* (the-ns test-ns)]
    (doseq [sub (rest (expand-layer (list macro-name generated-name declaration options)))
            :when (layer-call? sub)]
      (expand-layer sub))))

(deftest defmachine-computes-one-plan-and-reads-evidence-once
  (let [options {:evidence-file "counted.evidence.edn" :on-stale :error}]
    (is (= {:plans 1 :reads 1}
           (counted @tiny-bundle
                    #(expand-fully 'hive-domain.machine/defmachine 'TinyCounted tiny options))))
    (is (= {:plans 1 :reads 0}
           (counted nil #(expand-fully 'hive-domain.machine/defmachine 'TinyCounted tiny nil))))))

(deftest defproven-computes-one-plan-and-reads-evidence-once
  (let [bundle (evidence-for (domain/compile-domain (machine/declaration-spec function-declaration)) {})
        options {:evidence-file "counted.evidence.edn" :on-stale :error}]
    (is (= {:plans 1 :reads 1}
           (counted bundle
                    #(expand-fully 'hive-domain.machine/defproven 'plus-counted function-declaration options))))))

(deftest each-layer-macro-still-expands-alone
  (let [options {:evidence-file "alone.evidence.edn"}
        stamped? #{'machine-protocol 'machine-initial 'machine-stamps}]
    (binding [*ns* (the-ns test-ns)]
      (doseq [layer machine-layers
              :let [args (if (stamped? layer) [tiny options] [tiny])
                    cost (counted @tiny-bundle
                                  #(is (seq? (expand-layer
                                              (list* (symbol "hive-domain.machine" (name layer))
                                                     'TinyAlone args)))))]]
        (is (= {:plans 1 :reads (if (stamped? layer) 1 0)} cost) (str layer))))
    (let [declaration function-declaration
          bundle (evidence-for (domain/compile-domain (machine/declaration-spec declaration)) {})]
      (binding [*ns* (the-ns test-ns)]
        (is (= {:plans 1 :reads 1}
               (counted bundle #(expand-layer (list 'hive-domain.machine/proven-fn 'plus-alone declaration options)))))
        (is (= {:plans 1 :reads 0}
               (counted bundle #(expand-layer (list 'hive-domain.machine/proven-schema 'plus-alone declaration)))))))))

(deftest stale-and-missing-evidence-stamp-unproven-through-the-injected-reader
  (let [changed (assoc-in tiny [:domain :machines :tiny/counter :initial :n] 1)
        stamp-of (fn [declaration bundle]
                   (binding [machine/*ports* {:read-evidence (constantly bundle) :planned (fn [_])}]
                     (:stamp (machine/expansion 'TinyPorts declaration "p.edn" (constantly bundle)))))]
    (is (= :stale (:hive.proof/currency (stamp-of changed @tiny-bundle))))
    (is (every? #{:unproven} (map :status (vals (:invariants (stamp-of changed @tiny-bundle))))))
    (is (= :missing (:hive.proof/currency (stamp-of tiny nil))))
    (is (= :missing (:hive.proof/currency
                     (exception-data #(counted nil (fn [] (expand-fully 'hive-domain.machine/defmachine 'TinyErr tiny
                                                                        {:evidence-file "x" :on-stale :error})))))))))

(deftest a-layer-refuses-a-prepared-plan-it-was-not-expanded-for
  ;; The trailing `prepared` argument is reachable from any caller. A stamp
  ;; must come from the declaration's own evidence, never from the argument.
  (let [never-proven (assoc function-declaration :expr [:- [:var :arg0] [:var :arg1]])
        bundle (evidence-for (domain/compile-domain (machine/declaration-spec function-declaration)) {})
        forged {:plan {:fn-name 'forged-fn :args '[a b] :expr [:* [:var :arg0] 100]
                       :environment {:input 'a :args '[a b] :arg0 'a :arg1 'b}}
                :stamp {:hive.proof/currency :current :declaration-hash "sha256:none"
                        :laws {:plus/increases {:status :proven}}}}
        refused (fn [form] (:reason (exception-data #(quietly (fn [] (macroexpand-1 form))))))]
    (binding [*ns* (the-ns test-ns)]
      (is (= :foreign-prepared
             (refused (list 'hive-domain.machine/proven-fn 'forged-fn never-proven nil forged))))
      (with-evidence-file
        bundle
        (fn [path]
          (let [options {:evidence-file path :on-stale :error}
                honest (quietly #(macroexpand-1 (list 'hive-domain.machine/defproven 'honest-fn function-declaration options)))
                lifted (last (second honest))]
            (is (= :foreign-prepared
                   (refused (list 'hive-domain.machine/proven-fn 'lifted-fn never-proven options lifted))))
            (is (= :foreign-prepared
                   (refused (list 'hive-domain.machine/proven-fn 'honest-fn never-proven options lifted)))))))
      (let [options {:evidence-file "unused.edn"}
            honest (quietly #(macroexpand-1 (list 'hive-domain.machine/defmachine 'TinyHonest tiny options)))
            lifted (last (second honest))
            changed (assoc-in tiny [:domain :machines :tiny/counter :initial :n] 1)]
        (is (= :foreign-prepared
               (refused (list 'hive-domain.machine/machine-protocol 'TinyHonest changed options lifted))))
        (is (= :foreign-prepared
               (refused (list 'hive-domain.machine/machine-record 'TinyOther tiny {:plan (:plan lifted)}))))))))

(deftest function-evidence-is-about-the-generated-expression
  (let [spec (machine/declaration-spec function-declaration)
        artifact (domain/compile-domain spec)
        bundle (evidence-for artifact {})
        changed (assoc function-declaration :expr [:- [:var :arg0] [:var :arg1]])
        old-bundle (evidence/bundle (domain/compile-domain (:domain function-declaration)) {:module "not-bound"})]
    (is (= [:>= [:+ [:var :arg0] [:var :arg1]] [:var :input]] (get-in spec [:laws :plus/increases :assert])))
    (is (= :proven (get-in bundle [:laws :plus/increases :status])))
    (is (= :stale (:hive.proof/currency (machine/proof-stamp function-declaration old-bundle))))
    (is (= :stale (:hive.proof/currency (machine/proof-stamp changed bundle))))
    (is (= :unproven (get-in (machine/proof-stamp changed bundle) [:laws :plus/increases :status])))
    (with-evidence-file
      bundle
      (fn [path]
        (let [options {:evidence-file path :on-stale :error}
              form (expand 'hive-domain.machine/defproven 'plus-runtime function-declaration options)
              [_ defn-form contract result] form]
          (is (= '(clojure.core/defn plus-runtime [arg0 arg1]
                    (hive-domain.expr/evaluate '[:+ [:var :arg0] [:var :arg1]]
                                               {:input arg0 :args [arg0 arg1] :arg0 arg0 :arg1 arg1}))
                 defn-form))
          (is (= '(malli.core/=> plus-runtime
                    [:=> {:registry '{:plus/number :int}} [:cat :plus/number :plus/number] :plus/number])
                 contract))
          (is (= '(var plus-runtime) result))
          (binding [*ns* (the-ns test-ns)] (eval form))
          (let [f (generated-var 'plus-runtime)
                stamp (:hive/proof (meta f))]
            (is (= :current (:hive.proof/currency stamp)))
            (is (= :proven (get-in stamp [:laws :plus/increases :status])))
            (doseq [a [-2 0 3] b [-1 0 2]]
              (is (= (expr/evaluate (:expr function-declaration) {:arg0 a :arg1 b}) (f a b))))))))))

(deftest rejects-handwritten-bodies-and-ambiguous-method-names
  (doseq [declaration [(assoc function-declaration :expr '[host-call 1])
                       (assoc function-declaration :expr '(host-call))
                       (assoc-in function-declaration [:domain :operations :plus/add :handler] 'inc)
                       (assoc-in function-declaration [:domain :laws :plus/increases :assert] true)]]
    (is (some? (exception-data #(expand 'hive-domain.machine/defproven 'rejected declaration)))))
  (let [path [:domain :machines :tiny/counter :transitions]
        collision (assoc-in tiny (conj path :other/advance)
                            (assoc (get-in tiny (conj path :tiny/advance)) :id :other/advance))]
    (is (= :conflicting-or-invalid-names
           (:reason (exception-data #(expand 'hive-domain.machine/defmachine 'Rejected collision)))))))

(defn- normalize-gensyms
  "Rename auto-gensyms in order of appearance so two expansions compare equal."
  [form]
  (let [seen (atom {})]
    (walk/postwalk
     (fn [x]
       (if (and (symbol? x) (re-find #"__\d+__auto__$" (name x)))
         (let [n (or (@seen x) (let [k (inc (count @seen))] (swap! seen assoc x k) k))]
           (symbol (str (str/replace (name x) #"__\d+__auto__$" "") "#" n)))
         x))
     form)))

(defn- with-meta-printed [form]
  (binding [*print-meta* true] (pr-str form)))

(defn- golden-text
  "The golden file's text for the current emitter, one top-level form per
   line, symbol metadata printed. Used to regenerate the file on purpose."
  []
  (let [line (fn [form] (binding [*print-meta* true *print-namespace-maps* false] (pr-str form)))
        block (fn [[head & forms]] (str "(" head "\n" (str/join "\n" (map #(str "  " (line %)) forms)) ")"))]
    (str ";; Full expansion of defmachine TinyGolden and defproven plus-golden in\n"
         ";; hive-domain.machine-test, auto-gensyms renamed in order of appearance.\n"
         ";; The machine stamp is held once, in a private var; each layer carries\n"
         ";; a reference to it. The layered macros must expand to exactly these\n"
         ";; forms, symbol metadata included.\n"
         "{:machine\n" (block (normalize-gensyms (:form (machine/expansion 'TinyGolden tiny nil))))
         "\n :function\n" (block (normalize-gensyms (:form (machine/expansion 'plus-golden function-declaration nil))))
         "}\n")))

(deftest layered-macros-expand-to-the-pre-layering-forms
  ;; test/golden/machine_expansion.edn was captured from the emitter before it
  ;; was split into layer macros; symbol metadata is compared too.
  (let [golden (with-open [r (java.io.PushbackReader. (io/reader "test/golden/machine_expansion.edn"))]
                 (edn/read r))
        machine-form (normalize-gensyms (:form (machine/expansion 'TinyGolden tiny nil)))
        function-form (normalize-gensyms (:form (machine/expansion 'plus-golden function-declaration nil)))]
    (is (= (:machine golden) machine-form))
    (is (= (with-meta-printed (:machine golden)) (with-meta-printed machine-form)))
    (is (= (:function golden) function-form))
    (is (= (with-meta-printed (:function golden)) (with-meta-printed function-form)))))
