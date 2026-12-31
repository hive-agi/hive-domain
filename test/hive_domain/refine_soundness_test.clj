(ns hive-domain.refine-soundness-test
  "Random small trees under random types. A tree that `defrefined` accepts with
   every condition proven returns, for every input of its types that P allows,
   what the interpreter returns, and Q allows it. A condition counts as proven
   here when it holds for every value of the types of its variables, which is
   what the kernel proves of them."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.test.check.generators :as gen]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.examples.refine :as rf]
            [hive-domain.expr :as expr]
            [hive-domain.proof :as proof]
            [hive-domain.refine.lower :as lower]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- v [x] [:var x])
(def ^:private ret (v :refine/ret))

(def ^:private type-values
  {:t/low [0 1] :t/small [0 1 2 3] :t/signed [-2 -1 0 1 2]})

(def ^:private spec
  {:domain/id :refine/soundness :domain/version "1" :laws {} :machines {} :operations {}
   :types (update-vals type-values
                       (fn [values] {:schema [:int {:min (first values) :max (peek values)}]}))})

(def ^:private normal (domain/normalize spec))

(defn doubled "The function behind `:user/doubled`." [k] (* 2 k))

(def ^:private contracts
  {:user/doubled {:params [:k] :pre true :post [:= ret [:* 2 (v :k)]] :frame #{}
                  :result [:* 2 (v :k)] :impl `doubled}
   :user/bump {:params [] :pre true :post [:= (v :x) [:+ (v (rf/old-var :x)) 1]]
               :frame #{:x} :effect {:x [:+ (v :x) 1]}}})

;; ------------------------------------------------------------- generators

(def ^:private gen-value
  "A value over the arguments; `:min` and `:not` are names an operator has."
  (let [read (gen/elements [(v :a) (v :min) (v :not)])]
    (gen/one-of [read (gen/choose -1 4)
                 (gen/fmap (fn [[op a k]] [op a k])
                           (gen/tuple (gen/elements [:+ :- :min :max]) read (gen/choose 0 2)))
                 (gen/fmap (fn [[a k b]] [:if [:<= a k] a b])
                           (gen/tuple read (gen/choose 0 2) read))])))

(defn- gen-claim [value]
  (gen/frequency [[2 (gen/return true)]
                  [3 (gen/fmap (fn [[op k]] [op value k])
                               (gen/tuple (gen/elements [:<= :>= :not=]) (gen/choose -1 4)))]]))

(def ^:private gen-write
  (gen/fmap (fn [e] [:assign {:x e}]) gen-value))

(defn- gen-then [first-write]
  (gen/let [s1 first-write
            mid (gen-claim (v :x))
            s2 (gen/elements [[:skip] [:assign {:x [:+ (v :x) 1]}] [:assign {:x [:max (v :x) 0]}]
                              [:call :user/bump {}] [:call :user/doubled {:k (v :x)} :into :x]
                              [:loop {:guard [:> (v :x) 0] :inv [:>= (v :x) 0] :variant (v :x)
                                      :body [:assign {:x [:- (v :x) 1]}]}]])]
    [:seq s1 mid s2]))

(def ^:private gen-statement
  (gen/frequency
   [[2 gen-write]
    [4 (gen-then gen-write)]
    [2 (gen/let [k (gen/choose 0 2) s1 gen-write s2 (gen-then gen-write)]
         [:case [[:< (v :a) k] s1] [[:>= (v :a) k] s2]])]
    [1 (gen/fmap (fn [s] [:weaken true s]) (gen-then gen-write))]]))

(def ^:private gen-case
  (gen/let [pre (gen-claim (v :a))
            post (gen-claim ret)
            stmt gen-statement
            types (apply gen/tuple (repeat 5 (gen/elements (keys type-values))))]
    {:triple {:pre pre :post post :frame #{:x} :result (v :x) :stmt stmt}
     :vars (zipmap [:a :min :not :x :k] types)}))

;; --------------------------------------------------------------- the check

(defn- states [domains]
  (reduce (fn [acc [x values]] (for [s acc one values] (assoc s x one))) [{}] domains))

(defn- used-vars
  "`vars` without what the tree and its contracts do not name."
  [{:keys [stmt] :as triple} vars]
  (let [ops (rf/called-ops {:stmt stmt})]
    (select-keys vars (cond-> (rf/variables triple) (ops :user/doubled) (conj :k)))))

(defn- holds-throughout? [{:keys [binders expression]}]
  (every? #(true? (expr/evaluate expression %))
          (states (update-vals binders #(type-values % (range -6 12))))))

(def ^:private believer
  {:prove #(assoc (select-keys % [:theorem :params :prop]) :status :proven)
   :verify (constantly true)})

(defn- obligations [{:keys [triple vars]}]
  (rf/all-obligations {:types (:types normal) :vars vars :contracts contracts} triple))

(defn- bundle-of [obligations]
  (evidence/bundle
   {:domain normal :machines {}
    :laws (update-vals obligations (constantly {:kind :refinement :params {} :assert true}))
    :proofs (into {} (keep (fn [[id o]] (when (holds-throughout? o)
                                          [id (proof/attempt believer o)])))
                  obligations)}
   {:module "refine-soundness"}))

(defn- accepted
  "The function of the tree, or the reason of its refusal."
  [{:keys [triple vars] :as case}]
  (try
    (let [{:keys [form stamps]} (lower/expansion
                                 'sound triple {:domain spec :vars vars :contracts contracts
                                                :bundle (bundle-of (obligations case))})]
      (assert (= #{:proven} (set (map :status (vals stamps)))))
      (eval (list* `fn (drop 2 (second form)))))
    (catch clojure.lang.ExceptionInfo e (:reason (ex-data e)))))

(defn- inputs [{:keys [triple vars]}]
  (filter #(true? (expr/evaluate (:pre triple) %))
          (states (update-vals (dissoc vars :x :k) type-values))))

(defn- interpreted [{:keys [triple]} input]
  (get (rf/run (:stmt triple) input {:contracts contracts}) :x))

(defn- allowed? [{:keys [triple]} input value]
  (true? (expr/evaluate (:post triple) (assoc input :refine/ret value))))

(defn- wrong
  "The first input for which `f` is not the interpreter or breaks Q, or nil."
  [case f]
  (first (for [input (inputs case)
               :let [value (apply f (map input (sort (keys (dissoc (:vars case) :x :k)))))]
               :when (or (not= value (interpreted case input)) (not (allowed? case input value)))]
           {:input input :value value :interpreted (interpreted case input)})))

(defn- only-the-writes-refuse?
  "True when the conditions of the rules and the contracts all hold, and the tree
   still breaks Q: a write left its type."
  [case]
  (let [{inside true others false} (group-by #(= :inside (:rule %)) (vals (obligations case)))]
    (and (seq inside) (every? holds-throughout? others)
         (some #(not (allowed? case % (interpreted case %))) (inputs case)))))

(deftest no-accepted-tree-gives-a-value-its-contract-forbids
  (let [cases (for [seed (range 600)
                    :let [{:keys [triple] :as case} (gen/generate gen-case 10 seed)]]
                (update case :vars #(used-vars triple %)))
        answers (mapv (juxt identity accepted) cases)
        functions (filter (comp fn? second) answers)]
    (doseq [[case f] functions]
      (is (nil? (wrong case f)) (pr-str case)))
    (is (= #{:refine-lower/obligation-below-stamp}
           (set (remove fn? (map second answers))))
        "a tree is refused because a condition does not hold, and for nothing else")
    (testing "the sample has both kinds of tree"
      (is (< 60 (count functions)))
      (is (< 60 (count (remove (comp fn? second) answers)))))
    (testing "and trees that only the rows of the writes keep out"
      (is (< 3 (count (filter only-the-writes-refuse? cases)))))))
