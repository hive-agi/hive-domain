(ns hive-domain.refine-effect-obligations-test
  "The public `rf/all-obligations` returns every side condition `defrefined`
   requires: the rules' conditions and the contract effect condition
   `:refine/op.<op>.effect` of every operation the tree calls. `rf/obligations`
   keeps stating the rules' side conditions alone."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.bootstrap :as boot]
            [hive-domain.core :as domain]
            [hive-domain.examples.refine :as rf]
            [hive-domain.refine.lower :as lower]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- v [x] [:var x])

(def twice-contract
  "An effect-only contract: n := 2k, and its post says so."
  {:params [:k] :pre [:> (v :k) 0] :post [:= (v :n) [:* 2 (v :k)]] :frame #{:n}
   :effect {:n [:* (v :k) 2]}})

(def bump-contract
  "A contract with `:into`: it writes n and names its result n + 1."
  {:params [:k] :pre true :post [:> [:var :refine/ret] [:var :old/n]]
   :frame #{:n} :effect {:n [:+ (v :n) 1]} :result [:+ (v :n) 1]
   :impl 'clojure.core/inc})

(def small-types
  {:t/small {:schema [:int {:min 0 :max 6}]}})

(def twice-tree
  "A tree whose whole statement is a call without `:into`."
  {:pre [:= (v :n) 4] :post [:= (v :n) 8] :frame #{:n} :result (v :n)
   :stmt [:call :user/twice {:k (v :n)}]})

(def bump-tree
  "A tree whose whole statement is a call with `:into`."
  {:pre [:= (v :n) 4] :post [:= (v :x) 5] :frame #{:n :x} :result (v :x)
   :stmt [:call :user/bump {:k (v :n)} :into :x]})

(defn- required-ids
  "The side-condition ids the expansion of `triple` stamps under `opts`: what
   `defrefined` checks and requires."
  [triple opts]
  (-> (lower/expansion (gensym "required-") triple
                       (assoc opts :require-stamp :unproven))
      :stamps keys set))

(defn- stated-ids
  "The ids of every condition `rf/all-conditions` states, which is what
   `defrefined` stamps."
  [triple opts]
  (set (map :id (rf/all-conditions triple opts))))

(defn- typed
  "The options of an expansion over the `:types`, `:vars` and `:contracts` of
   `domain`."
  [{:keys [types] :as domain}]
  (assoc (select-keys domain [:vars :contracts])
         :domain {:domain/id :refine/effects :types types}))

(deftest existing-bootstrap-decisions-have-all-the-required-ids
  (doseq [id (sort (keys (boot/trees)))]
    (testing (str id)
      (let [d (boot/decision id)
            triple (:triple d)
            dom {:types (:types (domain/normalize (:domain d))) :vars (:vars d)}
            required (required-ids triple {})
            pub (rf/all-obligations dom triple)
            rules (rf/obligations dom triple)]
        (is (seq required))
        (is (= required (set (keys pub)))
            "every side condition defrefined requires is in rf/all-obligations")
        (is (= required (set (keys rules)))
            "with no calls, rf/obligations agrees with it")
        (is (= required (stated-ids triple {})))
        (is (every? :theorem-name (vals pub)))))))

(deftest call-trees-include-the-contract-effect-condition
  (let [cases [{:label :twice :tree twice-tree
                :domain {:types small-types :vars {:n :t/small :k :t/small}
                         :contracts {:user/twice twice-contract}}
                :effect :refine/op.user.twice.effect :op :user/twice}
               {:label :bump :tree bump-tree
                :domain {:types small-types :vars {:n :t/small :k :t/small :x :t/small}
                         :contracts {:user/bump bump-contract}}
                :effect :refine/op.user.bump.effect :op :user/bump}]]
    (doseq [{:keys [label tree domain effect op]} cases]
      (testing (str label)
        (let [required (required-ids tree (typed domain))
              pub (rf/all-obligations domain tree)
              rules (rf/obligations domain tree)]
          (is (contains? required effect) (pr-str required))
          (is (contains? required :refine/s.inside)
              "the effect can leave 0..6, so its write has a condition")
          (is (= required (set (keys pub)))
              "the id set equals the side conditions defrefined requires")
          (is (= required (stated-ids tree domain)))
          (is (every? :theorem-name (vals pub)))
          (is (= {:law effect :kind :refinement :rule :contract :path [:op op]}
                 (select-keys (get pub effect) [:law :kind :rule :path])))
          (is (= #{:refine/s.pre :refine/s.post} (set (keys rules)))
              "rf/obligations states the rules' conditions alone"))))))

(deftest all-obligations-is-the-proof-shape-of-all-conditions
  (let [dom {:types small-types :vars {:n :t/small :k :t/small}
             :contracts {:user/twice twice-contract}}
        pub (rf/all-obligations dom twice-tree)
        effect (get pub :refine/op.user.twice.effect)]
    (is (= (set (map :id (rf/all-conditions twice-tree dom))) (set (keys pub))))
    (is (= :refine/op.user.twice.effect (:law effect)))
    (is (= :ready-to-lower (:status effect)))
    (is (re-matches #"refine_[0-9a-f]{12}_op_user_twice_effect"
                    (str (:theorem-name effect))))
    (is (= [:k] (vec (sort (keys (:binders effect)))))
        "only the variables the substituted postcondition still reads")))
