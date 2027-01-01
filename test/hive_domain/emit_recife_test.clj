(ns hive-domain.emit-recife-test
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.emit.recife :as emit]
            [hive-domain.examples.bazaar :as bazaar]
            [hive-domain.examples.todo :as todo]
            [hive-domain.model :as model]
            [hive-domain.emit.recife.fairness :as fairness]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def compiled (delay (domain/compile-domain bazaar/spec {:facets [:recife]})))

(defn- machine []
  (get-in @compiled [:machines :bazaar/parcela-machine]))

(deftest expressions-become-ordinary-clojure-source
  (testing "a var reads the binding it was given"
    (is (= `(get ~'db :balance)
           (emit/expression-form [:get [:var :input] :balance] {:input 'db}))))
  (testing "operators map to their Clojure equivalents"
    (is (= `(>= (get ~'db :paid) 0)
           (emit/expression-form [:>= [:get [:var :input] :paid] 0] {:input 'db}))))
  (testing "membership and implication use Expr semantics rather than host truthiness"
    (is (true? (eval (emit/expression-form [:in false [:literal [true false]]] {}))))
    (is (nil? (eval (emit/expression-form [:implies true nil] {}))))))

(deftest laws-become-recife-components
  (let [plan (model/plan (machine))
        [invariant] (:invariants plan)
        [liveness] (:liveness plan)]
    (testing "a safety law becomes a definvariant over the global state"
      (let [form (emit/invariant-form invariant)]
        (is (= 'rh/definvariant (first form)))
        (is (= 'bazaar++nonnegative-balance (second form)))
        (is (= '[db] (nth form 2)))))
    (testing "a liveness law is wrapped in rh/eventually"
      (let [form (emit/property-form liveness)]
        (is (= 'rh/defproperty (first form)))
        (is (= 'rh/eventually (first (nth form 3))))))
    (testing "every law yields exactly one component, safety first"
      (is (= ['rh/definvariant 'rh/defproperty]
             (mapv first (emit/forms plan)))))))

(deftest the-emitted-namespace-names-what-it-derived
  (let [plan (model/plan (machine))
        plan (assoc plan
                    :transitions {:settlement/retry
                                  {:id :settlement/retry
                                   :input-domain [{:attempt 0} {:attempt 1}]
                                   :state-domain [{:attempts 0 :status :pending}
                                                  {:attempts 1 :status :pending}
                                                  {:attempts 2 :status :settled}]
                                   :guard [:= [:get [:var :state] :attempts]
                                           [:get [:var :input] :attempt]]
                                   :updates {:attempts [:+ [:get [:var :state] :attempts] 1]
                                             :status [:if [:= [:get [:var :input] :attempt] 1]
                                                      :settled :pending]}}})
        draft (model/model-spec (machine))
        source (emit/render 'bazaar.model 'bazaar.domain.generated.v1 draft plan)
        [domain-invariant process-form]
        (take-last 2 (emit/process-support-forms 'bazaar.model plan))
        model-spec (last (emit/spec-form draft plan))]
    (is (str/includes? source "(ns bazaar.model"))
    (is (str/includes? source "[recife.core :as r]"))
    (is (re-find #"rh/definvariant\s+bazaar\+\+nonnegative-balance" source))
    (is (re-find #"rh/defproperty\s+bazaar\+\+eventually-settled" source))
    (testing "the component table maps every component name to its law id"
      (is (str/includes? source "(def component-laws")))
    (testing "the law's own arithmetic survives into the component body"
      (is (re-find #"\(clojure\.core/get\s+\(:hive-domain/state db\)\s+:bazaar\.parcela/due-cents\)" source)))
    (testing "without fairness the state still lives under the namespaced slot"
      (is (= '{:hive-domain/state initial-state} (:init-state model-spec))))
    (testing "the generated spec includes the domain-exit invariant and process"
      (is (str/includes? source "defn model-spec"))
      (is (= '[bazaar++nonnegative-balance hive-domain-stays-in-domain
               bazaar++eventually-settled explorer]
             (:components model-spec)))
      (is (= ["bazaar++nonnegative-balance" "hive-domain-stays-in-domain"]
             (:safety model-spec)))
      (is (= '(rh/definvariant hive-domain-stays-in-domain [db]
                (clojure.core/not (clojure.core/true? (:hive-domain/left-domain db))))
             domain-invariant)))
    (testing "the process is top-level, fair, and backed by every move"
      (is (= 'hive-domain.emit.recife/deftransition-process (first process-form)))
      (is (= {:fair true} (meta (second process-form))))
      (is (str/includes? source "^{:fair true} explorer"))
      (is (= '[{:transition :settlement/retry :input {:attempt 0}}
               {:transition :settlement/retry :input {:attempt 1}}]
             (nth process-form 3))))))

(deftest a-stuck-terminal-state-is-finished-by-the-emitted-advance
  ;; With the :else finish removed from
  ;; advance-form, only live TLC tests went red. This evaluates the emitted
  ;; `advance` (initial-state, transitions, terminal, advance) with a fake
  ;; `r/done` that marks the db, so the unit suite pins the dead-end finish.
  (let [n-expr [:get [:var :state] :still/n]
        spec (fn [terminal moves]
               {:domain/id :still/v1 :domain/version "1.0.0"
                :types {:still/state {:schema [:map {:closed true} [:still/n [:int {:min 0 :max 1}]]]}
                        :still/input {:schema [:enum :go]}}
                :operations {} :laws {}
                :machines {:still/run
                           {:state :still/state :initial {:still/n 0} :commands {}
                            :invariants [] :liveness [] :terminal terminal
                            :transitions (into {} (for [[id guard to] moves]
                                                    [id {:id id :state :still/state :input :still/input
                                                         :input-domain [:go] :guard guard
                                                         :updates {:still/n to}}]))}}})
        fake-r (doto (create-ns 'hive-domain.emit-recife-test.fake-recife)
                 (intern 'done (fn [db] (assoc db :fake/done true))))
        advance-of (fn [spec]
                     ;; a non-terminal stuck state is a dead end check refuses;
                     ;; the emitted advance is what is evaluated here
                     (let [plan (get-in (domain/compile-unchecked (domain/normalize spec) {:facets [:recife]})
                                        [:machines :still/run :recife :plan])
                           scratch (create-ns (gensym "hive-domain.emit-recife-test.scratch"))]
                       (try
                         (binding [*ns* scratch]
                           (refer-clojure)
                           (alias 'transition 'hive-domain.transition)
                           (alias 'r (ns-name fake-r))
                           (doseq [f (take-while #(not= 'rh/definvariant (first %))
                                                 (emit/process-support-forms 'still.model plan))]
                             (eval f))
                           @(ns-resolve scratch 'advance))
                         (finally (remove-ns (ns-name scratch))))))
        go {:transition :still/go :input :go}
        at0 {:hive-domain/state {:still/n 0}}
        stuck [[:still/go [:= n-expr 1] 1]]
        with-move [[:still/go [:= n-expr 1] 0] [:still/up [:= n-expr 0] 1]]]
    (testing "the initial state, terminal and stuck, is finished by a disabled move"
      (is (= (assoc at0 :fake/done true) ((advance-of (spec [:= n-expr 0] stuck)) at0 go))))
    (testing "a stuck state that is not terminal stays a deadlock"
      (is (= at0 ((advance-of (spec [:= n-expr 1] stuck)) at0 go))))
    (testing "a terminal state with a move left is not finished"
      (is (= at0 ((advance-of (spec [:= n-expr 0] with-move)) at0 go))))))

(deftest temporal-laws-and-fairness-match-golden-recife-forms
  (let [state [:get [:var :state] :fixture/status]
        source-spec {:domain/id :fixture/v1
                     :types {:fixture/state [:map [:fixture/status :keyword]]
                             :fixture/input [:enum :first :second]}
                     :laws {:fixture/response {:kind :leads-to
                                               :when [:= state :pending]
                                               :assert [:= state :done]}
                            :fixture/recurs {:kind :always-eventually
                                            :assert [:= state :pending]}}
                     :machines {:fixture/board {:state :fixture/state
                                                :initial {:fixture/status :pending}
                                                :liveness [:fixture/response :fixture/recurs]}}}
        artifact (domain/compile-domain source-spec {:facets [:recife]})
        compiled-board (get-in artifact [:machines :fixture/board])
        plan (model/plan compiled-board)
        target 'fixture.model.board
        draft (model/model-spec compiled-board)
        render-forms (fn [p]
                       (binding [*read-eval* false]
                         (read-string (str "[\n" (emit/render target 'fixture.domain draft p) "\n]"))))
        legacy (render-forms plan)
        transitions {:fixture/advance {:input-domain [:first :second] :fairness :weak}
                     :fixture/reset {:input-domain [:first] :fairness :strong}
                     :fixture/wait {:input-domain [:first]}}
        explicit (render-forms (assoc plan :transitions transitions))
        properties #(filterv (fn [form] (= 'rh/defproperty (first form))) %)
        processes (filterv #(= 'hive-domain.emit.recife/deftransition-process (first %)) explicit)
        fair (filterv #(= `fairness/defmove-fairness (first %)) explicit)]
    (is (= (properties explicit) (properties legacy))
        "one state shape: the same components with and without fairness")
    (is (= '[(rh/defproperty fixture++response [db]
               (rh/leads-to (clojure.core/= (clojure.core/get (:hive-domain/state db) :fixture/status) :pending)
                            (clojure.core/= (clojure.core/get (:hive-domain/state db) :fixture/status) :done)))
             (rh/defproperty fixture++recurs [db]
               (rh/always (rh/eventually (clojure.core/= (clojure.core/get (:hive-domain/state db) :fixture/status) :pending))))]
           (properties explicit)))
    (is (= '[(:fixture/board {:transition :fixture/advance :input :first} advance)
             (:fixture/board {:transition :fixture/advance :input :second} advance)
             (:fixture/board {:transition :fixture/reset :input :first} advance)
             (:fixture/board {:transition :fixture/wait :input :first} advance)]
           (mapv #(drop 2 %) processes)))
    (is (every? (comp nil? meta second) processes) "no process declares fairness itself")
    (is (= '[({:transition :fixture/advance :input :first} :weak)
             ({:transition :fixture/advance :input :second} :weak)
             ({:transition :fixture/reset :input :first} :strong)]
           (mapv #(drop 3 %) fair)))
    (is (= (map (comp str second) (take 3 processes))
           (map #(str "hive-domain-" (nth % 2)) fair))
        "each names the step of its move")
    (is (= 4 (count (distinct (map second processes)))))
    (is (= {:init-state '{:hive-domain/state initial-state}
            :components (into '[hive-domain-stays-in-domain fixture++response fixture++recurs]
                              (map second) (concat processes fair))}
           (select-keys (last (last explicit)) [:init-state :components])))))

(deftest mixed-fairness-yields-one-process-per-move-matching-the-tla-actions
  ;; Same mixed declaration as emit.tla-test's temporal fixture: advance :weak
  ;; over two inputs, reset :strong, idle unfair. TLA+ emits WF for both
  ;; advance actions, SF for reset and nothing for idle; recife must emit one
  ;; process per move with the corresponding metadata and no explorer.
  (let [transitions {:counter/advance {:input-domain [{:from 0} {:from 1}] :fairness :weak}
                     :counter/idle {:input-domain [{:from 2}]}
                     :counter/reset {:input-domain [{:from 2}] :fairness :strong}}
        forms (emit/process-support-forms 'fixture.model
                                          {:machine/id :counter/small-counter
                                           :initial {:level 0}
                                           :transitions transitions})
        processes (filterv #(= 'hive-domain.emit.recife/deftransition-process (first %)) forms)
        strengths (into {} (for [[op _ _ move strength] forms
                                 :when (= `fairness/defmove-fairness op)]
                             [move strength]))]
    (is (= [[{:transition :counter/advance :input {:from 0}} :weak]
            [{:transition :counter/advance :input {:from 1}} :weak]
            [{:transition :counter/idle :input {:from 2}} nil]
            [{:transition :counter/reset :input {:from 2}} :strong]]
           (mapv (fn [form] [(nth form 3) (strengths (nth form 3))]) processes)))
    (is (not-any? #(= 'explorer (second %)) processes))
    (is (= 4 (count (distinct (map second processes)))))))

(deftest initial-state-and-transition-asts-are-quoted
  (let [initial '{:fixture/value (an inert list) :fixture/tag unbound-symbol}
        transitions '{:fixture/advance {:guard [:literal (an inert list)]}}
        [initial-form transitions-form] (emit/process-support-forms
                                         'fixture.model
                                         {:initial initial :transitions transitions})]
    (is (= (list 'quote initial) (nth initial-form 2)))
    (is (= (list 'quote transitions) (nth transitions-form 2)))))

(deftest rendering-is-independent-of-map-insertion-order
  (let [render (partial emit/render 'fixture.model 'fixture.domain {:name :fixture/machine})
        plan-a {:initial (array-map :fixture/z 0 :fixture/a 1)
                :transitions {:fixture/advance {:updates (array-map :fixture/z 1 :fixture/a 2)}}}
        plan-b {:initial (array-map :fixture/a 1 :fixture/z 0)
                :transitions {:fixture/advance {:updates (array-map :fixture/a 2 :fixture/z 1)}}}]
    (is (= (render plan-a) (render plan-b)))))

(deftest quantified-machine-renders-identically-twice
  (let [law {:id :fixture/quantified
             :expression [:every [:state 0 2]
                          [:some [:state [:literal [0 1]]]
                           [:= [:var :state] 1]]]}
        plan {:invariants [law]}
        render #(emit/render 'fixture.model 'fixture.domain {:name :fixture/machine} plan)
        source (render)]
    (is (str/includes? source "fixture++quantified"))
    (is (= source (render)))
    (is (true? (eval (emit/expression-form (:expression law) {}))))))

(deftest quantifier-local-cannot-capture-a-supplied-binding
  (let [form (emit/expression-form [:every [:x 0 1] [:not= [:var :x] [:var :outer]]]
                                   {:outer 'element__})
        run (eval (list 'fn ['element__] form))]
    (is (true? (run 1)))
    (is (false? (run 0))))
  (testing "a symbol inside a compound binding is not captured either"
    (let [form (emit/expression-form [:every [:x 0 2] [:not= [:var :x] [:var :outer]]]
                                     '{:outer (:slot element__)})
          run (eval (list 'fn ['element__] form))]
      (is (false? (run {:slot 1})))
      (is (true? (run {:slot 2}))))))

(defn- todo-plan [spec]
  (get-in (domain/compile-domain spec {:facets [:recife]}) [:machines :todo/list :recife :plan]))

(defn- loaded-data
  "`initial-state` and `transitions` as the emitted data forms bind them."
  [plan]
  (let [scratch (create-ns (gensym "hive-domain.emit-recife-test.data"))]
    (try
      (binding [*ns* scratch]
        (refer-clojure)
        (doseq [f (take-while #(= 'def (first %)) (emit/process-support-forms 'todo.model plan))]
          (eval f))
        {:initial (deref (ns-resolve scratch 'initial-state))
         :transitions (deref (ns-resolve scratch 'transitions))})
      (finally (remove-ns (ns-name scratch))))))

(defn- form-nodes [form]
  (count (tree-seq coll? seq form)))

(def ^:private safe-form-nodes
  "Measured: one quoted vector of 4697 qualified keywords (4698 nodes, 14
   bytecode bytes each) is the most one method builds; 4096 keeps a margin."
  4096)

(deftest large-domains-are-emitted-once-in-bounded-chunks
  (doseq [[label spec] [[:correct (todo/spec)] [:over-limit (todo/twin-spec :over-limit)]]]
    (testing (str label " machine")
      (let [plan (todo-plan spec)
            forms (emit/process-support-forms 'todo.model plan)]
        (is (= (select-keys plan [:initial :transitions]) (loaded-data plan))
            "the loaded data equals the data the emitter was given")
        (is (every? #(<= (form-nodes %) safe-form-nodes) forms)
            (str "largest form: " (apply max (map form-nodes forms)) " nodes"))))))

(deftest the-chunk-bound-is-the-named-constant
  (let [plan (todo-plan (todo/twin-spec :over-limit))
        chunk-forms (filter #(re-find #"^domain_" (str (second %)))
                            (emit/process-support-forms 'todo.model plan))]
    (is (= 4096 (count (:state-domain (val (first (:transitions plan)))))))
    (is (< 1 (count chunk-forms)) "4096 states do not fit one chunk")
    (is (every? #(<= (form-nodes (last (last (last %)))) emit/chunk-nodes) chunk-forms))))

(deftest a-domain-value-larger-than-a-chunk-is-refused-by-name
  (let [huge (into {} (map (fn [i] [(keyword (str "k" i)) i])) (range emit/chunk-nodes))
        plan {:initial {} :transitions {:fixture/go {:state-domain [huge] :input-domain [:go]}}}
        refusal (try (emit/process-support-forms 'fixture.model plan) nil
                     (catch clojure.lang.ExceptionInfo e (ex-data e)))]
    (is (= :value-too-large (:reason refusal)))
    (is (= emit/chunk-nodes (:limit refusal)))))

(deftest a-domain-over-the-chunk-def-limit-is-refused-by-name
  ;; EMIT-RECIFE-DEF-LIMIT: 1237 chunk defs compiled and 1320 did not, so the
  ;; bound sits under the measured edge.
  (is (< emit/chunk-def-limit 1237))
  ;; Each value holds over half a chunk, so every value takes its own chunk
  ;; def: limit + 1 values, one def over. Only forms are built; nothing compiles.
  (let [width (inc (quot emit/chunk-nodes 2))
        values (mapv (fn [i] (vec (range i (+ i width)))) (range (inc emit/chunk-def-limit)))
        plan {:machine/id :fixture/huge
              :initial (first values)
              :transitions {:fixture/go {:state-domain values :input-domain [:go]}}}
        refusal (try (emit/process-support-forms 'fixture.model plan) nil
                     (catch clojure.lang.ExceptionInfo e
                       (assoc (ex-data e) :message (ex-message e))))]
    ;; The input domain [:go] is one more value in one more chunk def.
    (is (= {:reason :domain-too-large :machine :fixture/huge
            :values (+ 2 emit/chunk-def-limit) :chunks (+ 2 emit/chunk-def-limit)
            :limit emit/chunk-def-limit}
           (dissoc refusal :message)))
    (is (str/includes? (str (:message refusal)) ":fixture/huge"))))
