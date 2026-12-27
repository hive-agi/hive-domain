(ns hive-domain.declared-readers-test
  "What the readers of a guard, a premise or an assertion do with one that is
   nil, false or not declared: by what they answer, not by how they are
   written (`hive-domain.declared-test` looks at the source)."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.emit.go-fixtures :as fixtures]
            [hive-domain.emit.go.plan :as plan]
            [hive-domain.emit.tla :as tla]
            [hive-domain.machine :as machine]
            [hive-domain.transition :as transition]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- guarded [declaration guard]
  (if (= ::absent guard) (dissoc declaration :guard) (assoc declaration :guard guard)))

(defn- refusal
  "The answer of `f`, or what it was refused for."
  [f]
  (try (f) (catch clojure.lang.ExceptionInfo e (:reason (ex-data e)))))

(deftest only-a-guard-that-holds-enables
  (let [step {:state-domain [{:on false} {:on true}] :input-domain [:go]
              :updates {:on true}}
        answers (fn [guard]
                  (let [step (guarded step guard)]
                    [(transition/enabled? step {:on false} :go)
                     (transition/enabled? step (transition/domain-index step) {:on false} :go)
                     (transition/step step {:on false} :go)]))]
    (is (= [true true {:on true}] (answers true)))
    (doseq [guard [::absent nil [:literal nil] false [:literal false]]]
      (is (= [false false nil] (answers guard)) (pr-str guard)))))

;; --- TLA+ ------------------------------------------------------------------------

(def ^:private flag-spec
  {:domain/id :flag/v1
   :types {:flag/state [:map {:closed true} [:flag :boolean]] :flag/input [:enum :go]}
   :machines {:flag/machine
              {:state :flag/state :initial {:flag false}
               :transitions {:flag/set {:id :flag/set :state :flag/state :input :flag/input
                                        :input-domain [:go] :guard true
                                        :updates {:flag true}}}}}})

(deftest the-tla-action-states-the-declared-guard
  (let [artifact (domain/compile-unchecked (domain/normalize flag-spec))
        rendered (fn [guard]
                   (tla/render (update-in artifact [:machines :flag/machine :transitions :flag/set]
                                          guarded guard)
                               :flag/machine))
        conjunct (fn [guard]
                   (->> (str/split-lines (:tla (rendered guard)))
                        (drop-while #(not (str/starts-with? % "Action_")))
                        (drop 2) first str/trim))]
    (is (= "/\\ (TRUE)" (conjunct true)))
    (doseq [guard [::absent false [:literal false]]]
      (is (= "/\\ (FALSE)" (conjunct guard)) (pr-str guard)))
    (doseq [guard [nil [:literal nil]]]
      (is (= {:status :unsupported :part :guard}
             (select-keys (rendered guard) [:status :part]))
          (pr-str guard)))))

;; --- Go --------------------------------------------------------------------------

(defn- go-plan
  ([edit] (go-plan edit {}))
  ([edit refusals]
   (plan/machine-plan (edit (fixtures/counter)) :counter/m
                      {:package "counter" :refusals refusals})))

(defn- close-checks
  "The Go checks of the close transition under `guard`."
  [guard refusals]
  (refusal #(->> (go-plan (fn [compiled]
                            (update-in compiled [:machines :counter/m :transitions :counter/close]
                                       guarded guard))
                          refusals)
                 :transitions
                 (filter (comp #{:counter/close} :id))
                 first :checks (mapv :text))))

(deftest the-go-checks-are-those-of-the-declared-guard
  (testing "without a refusal table"
    (is (= [] (close-checks true {})))
    (doseq [guard [::absent false [:literal false]]]
      (is (= ["false"] (close-checks guard {})) (pr-str guard)))
    (is (= :go/unsupported-literal (close-checks nil {}))))
  (testing "a refusal table lines up with the conjuncts that are declared"
    (let [table {:counter/close [:counter/closed]}]
      (is (= ["false"] (close-checks false table)))
      (is (= :go/unsupported-literal (close-checks nil table)))
      (is (= :go/refusal-arity-mismatch (close-checks ::absent table))))))

(deftest the-go-invariant-is-what-the-law-claims
  (let [open [:= [:get [:var :state] :status] :open]
        text (fn [law]
               (-> (go-plan #(assoc-in % [:laws :counter/never-over-two] law))
                   :invariants first :text))]
    (is (= "false" (text {:kind :invariant :assert false :expression true})))
    (is (= "false" (text {:kind :invariant :expression false})))
    (is (= (text {:kind :invariant :expression [:implies open false]})
           (text {:kind :invariant :when open :assert false})))))

;; --- functions bound to a relation law ----------------------------------------------

(defn- declaration [law]
  {:operation :plus/one :expr [:var :arg0]
   :domain {:domain/id :plus/v1
            :types {:plus/number [:int {:min 0 :max 2}]}
            :operations {:plus/one {:input :plus/number :output :plus/number :law :plus/law}}
            :laws {:plus/law (merge {:kind :relation
                                     :assert [:>= [:var :output] [:var :input]]}
                                    law)}}})

(deftest a-function-is-bound-to-what-its-law-declares
  (let [answer (fn [law] (refusal #(get-in (machine/declaration-spec (declaration law))
                                           [:laws :plus/law :assert])))
        context (fn [law]
                  (select-keys (#'machine/function-context
                                (declaration {})
                                (assoc-in (domain/normalize (:domain (declaration {})))
                                          [:laws :plus/law] law))
                               [:asserted :premised]))
        refused :single-expr-method-with-relation-required]
    (testing "the output is substituted in the assertion"
      (is (= [:>= [:var :arg0] [:var :input]] (answer {})))
      (is (= [:>= [:var :arg0] [:var :input]] (answer {:when [:>= [:var :arg0] 1]}))))
    (testing "a premise may not read the output, an assertion must"
      (is (= refused (answer {:when [:>= [:var :output] 1]})))
      (is (= refused (answer {:assert [:>= [:var :input] 0]})))
      (is (= refused (answer {:assert false}))))
    (testing "an absent premise always holds, a declared one is kept as it is"
      (is (= {:asserted false :premised true} (context {:assert false})))
      (doseq [premise [nil false]]
        (is (= {:asserted nil :premised premise} (context {:when premise :assert nil})))))))
