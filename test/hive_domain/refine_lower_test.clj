(ns hive-domain.refine-lower-test
  "defrefined lowers a complete refinement tree to Clojure and stamps every
   side condition in the evidence bundle, on the integer-division tree of the
   layer.

   Each refusal is a typed reason in the ex-data of a compile-time ex-info, so
   a caller can tell a hole from a weak stamp from a
   limit of the layer without reading prose."
  (:require [clojure.edn :as edn]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.examples.refine :as rf]
            [hive-domain.refine.lower :as lower]
            [hive-domain.kernel-skip :as kernel]
            [hive-domain.lower.ansatz :as ansatz])
  (:import [java.io StringWriter]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private test-ns 'hive-domain.refine-lower-test)

;; ------------------------------------------------------------------ domain

(def small (range 0 7))
(def b-values
  "b ranges below 1 too: the tree's P requires b > 0, so a check that must hold
   everywhere needs the divisors the tree excludes."
  (range -1 4))

(def spec
  "The bounded domain the tree is checked and run on: a is 0..6, b is 1..6, so
   the tree leaves the integers for a positive divisor only."
  {:domain/id :refine/lower-test
   :types {:refine/small {:schema [:int {:min 0 :max 6}]}
           :refine/pos {:schema [:int {:min 1 :max 6}]}}
   :laws {} :machines {} :operations {}})

(defn- values
  "The values a variable takes on the bounded domain."
  [x]
  (if (= :b x) b-values small))

;; ------------------------------------------------------------------ trees

(defn- v [x] [:var x])

(def pre [:and [:>= (v :a) 0] [:> (v :b) 0]])

(def post [:and [:= (v :a) [:+ [:* (v :q) (v :b)] (v :r)]]
           [:>= (v :r) 0]
           [:< (v :r) (v :b)]])

(def inv
  "The invariant. The variant needs b > 0 as well."
  [:and [:= (v :a) [:+ [:* (v :q) (v :b)] (v :r)]] [:>= (v :r) 0] [:> (v :b) 0]])

(defn division
  "Integer division by repeated subtraction, as a tree; every condition holds.
   `result` is the variable the generated function returns."
  [result]
  {:pre pre :post post :frame #{:q :r} :result (v result)
   :stmt [:seq [:assign {:q 0 :r (v :a)}] inv
          [:loop {:guard [:>= (v :r) (v :b)] :inv inv :variant (v :r)
                  :body [:assign {:q [:+ (v :q) 1] :r [:- (v :r) (v :b)]}]}]]})

;; ---------------------------------------------------------------- bundles

(def countdown
  "A loop from a to 0 whose conditions the kernel can state: no product of two
   variables, as `division` has."
  {:pre [:>= (v :a) 0] :post [:= (v :r) 0] :frame #{:r} :result (v :r)
   :stmt [:seq [:assign {:r (v :a)}] [:>= (v :r) 0]
          [:loop {:guard [:> (v :r) 0] :inv [:>= (v :r) 0] :variant (v :r)
                  :body [:assign {:r [:- (v :r) 1]}]}]]})

(defn- integers
  "The typing that gives every variable of `triple` and of the contracts of
   `opts` any integer."
  [triple {:keys [contracts]}]
  (into {} (comp (remove rf/reserved?) (map (fn [x] [x :int])))
        (into (rf/variables triple)
              (mapcat (fn [op] (let [{:keys [params frame effect]} (get contracts op)]
                                 (concat params frame (keys effect)))))
              (rf/called-ops triple))))

(defn- stating
  "Condition id -> a certificate that states what the condition of `triple`
   lowers to. The kernel is not asked."
  [domain-spec triple opts]
  (into {} (keep (fn [[id obligation]]
                   (when (= :ready-to-lower (:status obligation))
                     [id (select-keys (ansatz/lower obligation) [:theorem :params :prop])])))
        (rf/all-obligations (merge {:types (:types (domain/normalize domain-spec))
                                    :vars (integers triple opts)}
                                   (select-keys opts [:contracts :rules]))
                            triple)))

(defn- bundle-for
  "An evidence bundle over `domain-spec` whose entries carry `statuses`
   (condition id -> status), each backed by the data the status needs. A
   `:proven` status is backed by a certificate for the `certified` ids only."
  ([triple statuses] (bundle-for spec triple statuses #{}))
  ([domain-spec triple statuses certified] (bundle-for domain-spec triple statuses certified {}))
  ([domain-spec triple statuses certified opts]
   (let [ids (into (set (map :id (rf/side-conditions triple opts))) (keys statuses))
         laws (into {} (map (fn [id] [id {:kind :refinement :params {} :assert true}]))
                    ids)
         artifact {:domain (domain/normalize domain-spec) :laws laws :machines {}}
         tests (into {} (keep (fn [[id s]] (when (= :tested s) [id {:seeds [0] :trials 64}])))
                     statuses)
         certificates (into {} (map (fn [[id statement]]
                                      [id (assoc statement :status :proven :law-id id
                                                 :artifact "fixture")]))
                            (select-keys (stating domain-spec triple opts)
                                         (filter #(= :proven (get statuses %)) certified)))]
     (assoc (evidence/bundle artifact {:module "refine-lower" :tests tests})
            :certificates certificates))))

(defn- claimed
  "`bundle` with every law entry forced to `status`, so a claim the bundle's
   own data would not support can be exercised."
  [bundle status]
  (update bundle :laws
          #(into {} (map (fn [[id entry]]
                           [id (cond-> (assoc entry :status status)
                                 (and (= :proven status)
                                      (contains? (:certificates bundle) id))
                                 (assoc :certificate id))]))
                 %)))

(defn- stamping
  "Every condition of `triple` at `status`."
  ([triple status] (stamping triple status {}))
  ([triple status opts]
   (into {} (map (fn [{:keys [id]}] [id status])) (rf/side-conditions triple opts))))

;; --------------------------------------------------------------- compiling

(defn- compile!
  "Expand and evaluate `defrefined` in this namespace, over the integers when
   `options` has a bundle and no `:vars`. Returns `{:name v}` on success, or the
   ex-data of the refusal."
  ([sym triple] (compile! sym triple {}))
  ([sym triple options]
   (try
     (binding [*ns* (the-ns test-ns) *err* (StringWriter.)]
       (eval (list 'hive-domain.refine.lower/defrefined sym triple
                   (cond->> options
                     (:bundle options) (merge {:vars (integers triple options)})))))
     {:name (ns-resolve test-ns sym)}
     (catch clojure.lang.Compiler$CompilerException e (ex-data (.getCause e)))
     (catch clojure.lang.ExceptionInfo e (ex-data e))
     (catch Throwable e {:thrown (ex-message e)}))))

(defn- refused
  "The reason `compile!` refused with, or nil when it compiled."
  [sym triple options]
  (:reason (compile! sym triple options)))

(defn- ok-options
  "Options that compile `triple` at its own stamps."
  [triple]
  {:domain spec :values values
   :bundle (bundle-for spec triple (stamping triple :tested) #{})})

(def no-evidence
  "Options with no bundle: every stamp is :unproven, so the requirement is
   waived down to what the layer can actually state."
  {:require-stamp :unproven})

;; ------------------------------------------------------------- the lowering

(deftest division-runs-and-equals-quot-and-rem
  (testing "the quotient"
    (let [{:keys [name]} (compile! 'div-quot (division :q) (ok-options (division :q)))]
      (is (some? name) "the complete tree compiles")
      (doseq [a small b (range 1 7)]
        (is (= (quot a b) (name a b)) (pr-str [a b])))))
  (testing "the remainder"
    (let [{:keys [name]} (compile! 'div-rem (division :r) (ok-options (division :r)))]
      (is (some? name))
      (doseq [a small b (range 1 7)]
        (is (= (rem a b) (name a b)) (pr-str [a b]))))))

(deftest the-generated-function-returns-the-result-variable
  (let [{:keys [name]} (compile! 'div-ret (division :q) (ok-options (division :q)))]
    (is (some? name))
    (is (= 3 (name 7 2)))
    (is (= 0 (name 2 3)))))

(deftest the-body-is-the-tree
  (let [triple (division :q)
        form (:form (lower/expansion 'shape triple no-evidence))
        text (pr-str form)
        heads (into #{} (keep #(when (seq? %) (first %))) (tree-seq coll? seq form))]
    (testing "assign becomes assoc, seq a nested let, loop recur: as forms, not text"
      (is (every? heads [`assoc `let `loop 'recur 'if]) (pr-str heads))
      (is (not-any? heads [`cond]) "the tree has no case, so the body has no cond")
      (is (not (str/includes? text ":else"))))
    (testing "the tree's reads survive into the body"
      (is (every? #(str/includes? text (str %)) [:a :b :q :r])))
    (is (= :refine/ret lower/ret-var))))

(deftest a-case-lowers-to-a-cond-with-no-else
  (let [t {:pre true :post [:or [:= (v :q) 1] [:= (v :q) 2]] :frame #{:q}
           :result (v :q)
           :stmt [:case [[:> (v :a) 3] [:assign {:q 1}]]
                  [[:<= (v :a) 3] [:assign {:q 2}]]] }
        {:keys [name]} (compile! 'abs-case t {:domain spec :values values
                                              :require-stamp :unproven})]
    (is (some? name))
    (is (= 1 (name 5)))
    (is (= 2 (name 1)))))

;; ------------------------------------------------------------- the call rule
;;
;; A call needs its `:contracts` (which is the `:contracts` option) and, when
;; its contract names the op's result, `:into`. A lowered call performs its
;; contract's `:effect`, read in the state before the call, and with `:into x`
;; binds the result of the op's function (the contract's `:impl`) to x.

(defn bump
  "The real op behind `:user/bump` under `pure-bump-contract`: 2k."
  [k] (* 2 k))

(defn succ
  "The function behind `bump-contract`'s result: k+1."
  [k] (clojure.core/inc k))

(defn decr
  "The real op behind `:user/decr`: from parameter k, x -> k-1."
  [k] (clojure.core/dec k))

(def bump-contract
  "A contract that names its own result, k+1 with k the old n, and writes n."
  {:params [:k] :pre true :post [:> [:var :refine/ret] [:var :old/n]] :frame #{:n}
   :effect {:n [:+ (v :n) 1]} :result [:+ (v :n) 1]
   :impl 'hive-domain.refine-lower-test/succ})

(def decr-contract
  "A contract for the loop body of `decr-loop`. The op writes nothing of its
   own, so its result goes `:into :x` and x is bound to it."
  {:params [:k] :pre [:> (v :k) 0] :post [:= [:var :refine/ret] [:- (v :k) 1]]
   :frame #{} :result [:- (v :k) 1] :impl 'hive-domain.refine-lower-test/decr})

(def bump-opts
  "Options for a `:user/bump` call; no bundle, so the requirement is waived."
  {:contracts {:user/bump bump-contract} :require-stamp :unproven})

(def calls
  "What the op functions below were called with."
  (atom []))

(defn twice
  "A function behind `:user/twice`: it records k and returns 2k. The call
   without `:into` must NOT run it: the contract's effect is the call."
  [k] (swap! calls conj k) (* 2 k))

(def twice-contract
  "An effect-only contract with a parameter: n := 2k, and its post says so."
  {:params [:k] :pre [:> (v :k) 0] :post [:= (v :n) [:* 2 (v :k)]] :frame #{:n}
   :effect {:n [:* (v :k) 2]}})

(def loose-twice-contract
  "`twice-contract` with the post n > old n, which its effect does not meet:
   from n = 5 with k = 1 the effect writes 2."
  (assoc twice-contract :post [:> (v :n) [:var :old/n]]))

(def twice-opts
  "Options for a `:user/twice` call."
  {:contracts {:user/twice twice-contract} :require-stamp :unproven})

(defn bump-tree
  "A tree whose whole statement is a call with `:into`, and whose post is
   `post`, naming the result as `:refine/ret`."
  ([] (bump-tree [:= [:var :refine/ret] 8]))
  ([post]
   {:pre [:= (v :n) 4] :post post :frame #{:n :x} :result (v :x)
    :stmt [:call :user/bump {:k (v :n)} :into :x]}))

(def pure-bump-contract
  "The contract of the real `bump`: it writes nothing but its result, 2k, so a
   call with `:into` lowers."
  {:params [:k] :pre true :post [:= [:var :refine/ret] [:* 2 (v :k)]] :frame #{}
   :result [:* 2 (v :k)] :impl 'hive-domain.refine-lower-test/bump})

(def pure-bump-opts
  "Options for a `:user/bump` call under `pure-bump-contract`."
  {:contracts {:user/bump pure-bump-contract} :require-stamp :unproven})

(deftest a-call-without-into-applies-its-contracts-effect
  (let [t {:pre [:= (v :n) 4] :post [:= (v :n) 8] :frame #{:n} :result (v :n)
           :stmt [:call :user/twice {:k (v :n)}]}
        _ (reset! calls [])
        {:keys [name] :as outcome} (compile! 'twice-effect t twice-opts)]
    (is (some? name) (pr-str outcome))
    (is (= 8 (name 4)) "n := 2k with k = n")
    (is (= 6 (name 3)))
    (is (= [] @calls) "the call is its contract's effect: no function runs")))

(deftest a-call-with-into-applies-the-effect-and-binds-the-result
  (let [t (assoc (bump-tree [:= [:var :refine/ret] 5]) :result [:+ (v :x) [:* 10 (v :n)]])
        {:keys [name] :as outcome} (compile! 'bump-into t bump-opts)]
    (is (some? name) (pr-str outcome))
    (is (= 55 (name 4)) "x is k+1 = 5 and n is old n + 1 = 5")))

(deftest a-call-in-a-seq-hands-its-writes-to-the-next-statement
  (let [t {:pre true :post [:= (v :n) 2] :frame #{:y :n} :result [:+ (v :n) (v :y)]
           :stmt [:seq [:assign {:y 1}] [:= (v :y) 1] [:call :user/twice {:k (v :y)}]]}
        {:keys [name] :as outcome} (compile! 'twice-seq t twice-opts)]
    (is (some? name) (pr-str outcome))
    (is (= 3 (name 0)) "n = 2 * y written by the call, y = 1 kept")
    (is (= 3 (name 7)) "whatever n was before the call")))

(deftest a-call-with-into-binds-its-result-into-the-target
  (let [{:keys [name]} (compile! 'pure-bump-into (bump-tree) pure-bump-opts)]
    (is (some? name))
    (is (= 8 (name 4)) "with :into the result is bound to the target")))

(deftest a-call-passes-its-arguments-in-the-contracts-params-order
  (let [contract {:params [:b :a] :pre true :post [:= [:var :refine/ret] [:- (v :b) (v :a)]]
                  :frame #{} :result [:- (v :b) (v :a)] :impl 'clojure.core/-}
        t {:pre true :post true :frame #{:x} :result (v :x)
           :stmt [:call :user/minus {:a 1 :b 10} :into :x]}
        {:keys [name] :as outcome} (compile! 'minus-order t {:contracts {:user/minus contract}
                                                            :require-stamp :unproven})]
    (is (some? name) (pr-str outcome))
    (is (= 9 (name)) "b - a with b = 10, a = 1: the :params order, not the key order")))

(deftest an-op-named-like-a-variable-is-not-shadowed
  (let [contract {:params [:k] :pre true :post true :frame #{} :result [:* 2 (v :k)]
                  :impl 'hive-domain.refine-lower-test/bump}
        t {:pre true :post true :frame #{:x} :result (v :x)
           :stmt [:call :user/n {:k (v :n)} :into :x]}
        {:keys [name] :as outcome} (compile! 'shadowed-op t {:contracts {:user/n contract}
                                                            :require-stamp :unproven})]
    (is (some? name) (pr-str outcome))
    (is (= 30 (name 15)) "the op is called by its qualified symbol, not the local n")))

(deftest a-call-as-a-loop-body-keeps-the-recur-target-a-state
  (let [t {:pre [:>= (v :n) 0] :post [:= (v :x) 0] :frame #{:n :x} :result (v :x)
           :stmt [:seq [:assign {:x (v :n)}] [:var :n]
                  [:loop {:guard [:> (v :x) 0] :inv [:>= (v :x) 0] :variant (v :x)
                          :body [:call :user/decr {:k (v :x)} :into :x]}]]}
        {:keys [name]} (compile! 'decr-loop t
                                 {:contracts {:user/decr decr-contract}
                                  :require-stamp :unproven})]
    (is (some? name) "a call as a loop body compiles")
    (is (= 0 (name 3))
        "the loop decrements x to 0: recur takes the state the call yielded")))

;; ------------------------------------------- conformance, every call shape
;;
;; The interpreter `rf/run` and the code `defrefined` lowers to, on the same
;; inputs, compared on the WHOLE final frame. The lowered function returns one
;; Expr, so each frame variable is read through its own lowered function: the
;; tree with that variable as `:result`.

(defn noop
  "The real op behind `:user/noop`: its contract writes nothing."
  [k] k)

(defn dbl
  "The real op behind `:user/dbl`: 2k, its contract's `:result`."
  [k] (* 2 k))

(defn spread
  "The real op behind `:user/spread`: k, its contract's `:result`."
  [k] k)

(defn tick
  "The real op behind `:user/tick`: k-1, its contract's `:result`."
  [k] (clojure.core/dec k))

(def conformance-contracts
  "Every op of the conformance shapes, by the frame variables its contract
   writes besides an `:into` target: none (`noop`, `dbl`, `decr`), one
   (`twice`, `bump`, `tick`), two (`spread`). Each `:into` op names its
   function with `:impl`."
  {:user/noop {:params [:k] :pre true :post true :frame #{}}
   :user/dbl {:params [:k] :pre true :post [:= [:var :refine/ret] [:* 2 (v :k)]]
              :frame #{} :result [:* 2 (v :k)] :impl 'hive-domain.refine-lower-test/dbl}
   :user/decr decr-contract
   :user/twice twice-contract
   :user/bump bump-contract
   :user/tick {:params [:k] :pre [:> (v :k) 0] :post true :frame #{:c}
               :effect {:c [:+ (v :c) 1]} :result [:- (v :k) 1]
               :impl 'hive-domain.refine-lower-test/tick}
   :user/tock {:params [:k] :pre [:> (v :k) 0] :post true :frame #{:c :d}
               :effect {:c [:+ (v :c) 1] :d [:+ (v :d) (v :k)]} :result [:- (v :k) 1]
               :impl 'hive-domain.refine-lower-test/tick}
   :user/spread {:params [:k] :pre true :post true :frame #{:n :m}
                 :effect {:n [:+ (v :n) (v :k)] :m [:+ (v :m) 1]} :result (v :k)
                 :impl 'hive-domain.refine-lower-test/spread}
   :user/swap {:params [] :pre true
               :post [:and [:= (v :a) [:var :old/b]] [:= (v :b) [:var :old/a]]]
               :frame #{:a :b} :effect {:a (v :b) :b (v :a)}}
   :user/add-g {:params [:k] :pre true :post true :frame #{:n}
                :effect {:n [:+ (v :g) (v :k)]}}})

(def call-shapes
  "One tree per call shape, the inputs it runs on, and `:outside`: the
   variables its contract writes besides the call's `:into` target, by op.
   Every shape lowers, and its lowered code agrees with the interpreter."
  [{:id :no-into/writes-nothing :outside {}
    :tree {:pre true :post true :frame #{:n} :stmt [:call :user/noop {:k (v :n)}]}
    :inputs [{:n 1} {:n 4}]}
   {:id :no-into/writes-one-twice :outside {:user/twice #{:n}}
    :tree {:pre [:= (v :n) 4] :post [:= (v :n) 4] :frame #{:n}
           :stmt [:call :user/twice {:k (v :n)}]}
    :inputs [{:n 4} {:n 1}]}
   {:id :no-into/writes-two :outside {:user/spread #{:n :m}}
    :tree {:pre true :post true :frame #{:n :m} :stmt [:call :user/spread {:k 3}]}
    :inputs [{:n 0 :m 0} {:n 2 :m 5}]}
   {:id :into/writes-only-its-result :outside {}
    :tree {:pre true :post true :frame #{:x} :stmt [:call :user/dbl {:k (v :n)} :into :x]}
    :inputs [{:n 0} {:n 4}]}
   {:id :into/writes-one-bump :outside {:user/bump #{:n}}
    :tree (bump-tree)
    :inputs [{:n 4} {:n 0}]}
   {:id :into/writes-two :outside {:user/spread #{:n :m}}
    :tree {:pre true :post true :frame #{:n :m :x}
           :stmt [:call :user/spread {:k 3} :into :x]}
    :inputs [{:n 0 :m 0} {:n 2 :m 5}]}
   {:id :seq/writes-only-its-result :outside {}
    :tree {:pre true :post true :frame #{:x :y}
           :stmt [:seq [:assign {:y (v :n)}] true [:call :user/dbl {:k (v :y)} :into :x]]}
    :inputs [{:n 1} {:n 3}]}
   {:id :seq/writes-one :outside {:user/twice #{:n}}
    :tree {:pre true :post [:= (v :y) 1] :frame #{:y :n}
           :stmt [:seq [:assign {:y 1}] true [:call :user/twice {:k (v :y)}]]}
    :inputs [{:n 4} {:n 0}]}
   {:id :case/writes-only-its-result :outside {}
    :tree {:pre true :post true :frame #{:x}
           :stmt [:case [[:> (v :n) 2] [:call :user/dbl {:k (v :n)} :into :x]]
                  [[:<= (v :n) 2] [:assign {:x 0}]]]}
    :inputs [{:n 1} {:n 4}]}
   {:id :case/writes-one :outside {:user/twice #{:n}}
    :tree {:pre true :post true :frame #{:n}
           :stmt [:case [[:> (v :n) 2] [:call :user/twice {:k (v :n)}]]
                  [[:<= (v :n) 2] [:skip]]]}
    :inputs [{:n 1} {:n 4}]}
   {:id :loop/writes-only-its-result :outside {}
    :tree {:pre [:>= (v :n) 0] :post [:= (v :x) 0] :frame #{:n :x}
           :stmt [:seq [:assign {:x (v :n)}] [:var :n]
                  [:loop {:guard [:> (v :x) 0] :inv [:>= (v :x) 0] :variant (v :x)
                          :body [:call :user/decr {:k (v :x)} :into :x]}]]}
    :inputs [{:n 0} {:n 3}]}
   {:id :loop/writes-one :outside {:user/tick #{:c}}
    :tree {:pre [:>= (v :n) 0] :post true :frame #{:x :c}
           :stmt [:seq [:assign {:x (v :n) :c 0}] true
                  [:loop {:guard [:> (v :x) 0] :inv [:>= (v :x) 0] :variant (v :x)
                          :body [:call :user/tick {:k (v :x)} :into :x]}]]}
    :inputs [{:n 0} {:n 3}]}
   {:id :seq/writes-two :outside {:user/spread #{:n :m}}
    :tree {:pre true :post true :frame #{:n :m :x :y}
           :stmt [:seq [:assign {:y (v :n)}] true [:call :user/spread {:k (v :y)} :into :x]]}
    :inputs [{:n 1 :m 0} {:n 3 :m 7}]}
   {:id :case/writes-two :outside {:user/spread #{:n :m}}
    :tree {:pre true :post true :frame #{:n :m}
           :stmt [:case [[:> (v :n) 2] [:call :user/spread {:k 2}]]
                  [[:<= (v :n) 2] [:skip]]]}
    :inputs [{:n 1 :m 0} {:n 4 :m 1}]}
   {:id :loop/writes-two :outside {:user/tock #{:c :d}}
    :tree {:pre [:>= (v :n) 0] :post true :frame #{:x :c :d}
           :stmt [:seq [:assign {:x (v :n) :c 0 :d 0}] true
                  [:loop {:guard [:> (v :x) 0] :inv [:>= (v :x) 0] :variant (v :x)
                          :body [:call :user/tock {:k (v :x)} :into :x]}]]}
    :inputs [{:n 0} {:n 3}]}
   {:id :weaken/writes-one :outside {:user/twice #{:n}}
    :tree {:pre [:> (v :n) 0] :post true :frame #{:n}
           :stmt [:weaken true [:call :user/twice {:k (v :n)}]]}
    :inputs [{:n 1} {:n 3}]}
   {:id :no-into/writes-two-that-read-each-other :outside {:user/swap #{:a :b}}
    :tree {:pre true :post true :frame #{:a :b} :stmt [:call :user/swap {}]}
    :inputs [{:a -1 :b 0} {:a 2 :b 5}]}
   {:id :no-into/reads-state-the-tree-never-names :outside {:user/add-g #{:n}}
    :tree {:pre true :post true :frame #{:n} :stmt [:call :user/add-g {:k 1}]}
    :inputs [{:n 0 :g 5} {:n 3 :g -2}]}])

(defn- shape [id] (first (filter #(= id (:id %)) call-shapes)))

(defn- interpreted-frame
  "The frame of `tree` after the interpreter ran it from `input`, or its fault."
  [{:keys [tree]} input]
  (let [out (rf/run (:stmt tree) input {:contracts conformance-contracts})]
    (if (rf/fault out)
      out
      (into (sorted-map) (map (fn [x] [x (get out x)])) (:frame tree)))))

(defn- lowered-fns
  "Frame variable -> the function `defrefined` lowers the shape's tree to with
   that variable as `:result`; or `{:refused ex-data}` for the first refusal."
  [{:keys [tree]}]
  (reduce (fn [acc x]
            (let [out (compile! (gensym "conformance-") (assoc tree :result (v x))
                                {:contracts conformance-contracts :require-stamp :unproven})]
              (if (:name out) (assoc acc x (:name out)) (reduced {:refused out}))))
          (sorted-map) (sort (:frame tree))))

(defn- lowered-frame
  "The frame the lowered functions `fns` end in from `input`, each function
   called over its own argument vector read out of `input`."
  [fns input]
  (into (sorted-map)
        (map (fn [[x f]]
               (let [arglist (first (:arglists (meta f)))]
                 (is (every? #(contains? input (keyword (name %))) arglist)
                     (str "the input supplies every argument " (pr-str arglist)))
                 [x (apply f (map #(get input (keyword (name %))) arglist))])))
        fns))

(deftest interpreter-and-lowered-code-agree-on-the-whole-frame-for-every-call-shape
  (doseq [{:keys [id inputs outside] :as shape} call-shapes]
    (testing (str id)
      (let [fns (lowered-fns shape)]
        (is (nil? (:refused fns)) (str "every call shape lowers: " (pr-str (:refused fns))))
        (when-not (:refused fns)
          (doseq [input inputs]
            (let [interpreted (interpreted-frame shape input)]
              (is (nil? (rf/fault interpreted)) (pr-str interpreted))
              (is (= interpreted (lowered-frame fns input))
                  (str "interpreter = lowered, from " (pr-str input))))))))))

(deftest the-two-measured-cases
  (testing "twice: the interpreter and the lowered code both double n"
    (is (= {:n 8} (interpreted-frame (shape :no-into/writes-one-twice) {:n 4})))
    (is (= {:n 8} (lowered-frame (lowered-fns (shape :no-into/writes-one-twice)) {:n 4}))))
  (testing "bump :into: both write n and bind x"
    (is (= {:n 5 :x 5} (interpreted-frame (shape :into/writes-one-bump) {:n 4})))
    (is (= {:n 5 :x 5} (lowered-frame (lowered-fns (shape :into/writes-one-bump)) {:n 4})))))

(deftest a-calls-effect-writes-are-simultaneous
  (testing "swap a := b, b := a: both writes read the state before the call"
    (let [swap (shape :no-into/writes-two-that-read-each-other)]
      (is (= {:a 0 :b -1} (interpreted-frame swap {:a -1 :b 0})))
      (is (= {:a 0 :b -1} (lowered-frame (lowered-fns swap) {:a -1 :b 0}))
          "a write applied in sequence would leave {:a 0 :b 0}")
      (is (= {:a 5 :b 2} (lowered-frame (lowered-fns swap) {:a 2 :b 5}))))))

(deftest state-an-effect-reads-is-an-argument-even-when-the-tree-never-names-it
  (let [t (assoc (:tree (shape :no-into/reads-state-the-tree-never-names)) :result (v :n))
        opts {:contracts conformance-contracts :require-stamp :unproven}
        prepared (#'lower/prepare 'reads-g t opts)
        {:keys [name] :as outcome} (compile! 'reads-g t opts)]
    (is (= '[g n] (:args prepared)) "g is read by add-g's effect only, and is an argument")
    (is (some? name) (pr-str outcome))
    (is (= 6 (name 5 0)) "n := g + k with g = 5, k = 1")
    (is (= -1 (name -2 3)))))

(def cap-contract
  "An effect whose only literal is inside the contract: n := 1 when k > 30,
   else 0. No side condition keeps the literal: the post is true."
  {:params [:k] :pre true :post true :frame #{:n}
   :effect {:n [:if [:> (v :k) 30] 1 0]}})

(deftest a-literal-of-a-called-contract-must-be-in-the-domain
  (let [t {:pre true :post true :frame #{:n} :result (v :n)
           :stmt [:call :user/cap {:k (v :m)}]}
        opts {:contracts {:user/cap cap-contract} :require-stamp :unproven}
        {:keys [reason variable literal] :as outcome}
        (compile! 'cap-small t (assoc opts :values {:k [0 1] :m [0 1] :n [0 1]}))]
    (is (= :refine-lower/domain-inadequate reason) (pr-str outcome))
    (is (= [:k 30] [variable literal])
        "the literal 30 the contract compares k with is named, though no condition keeps it")
    (is (some? (:name (compile! 'cap-wide t (assoc opts :values {:k [0 1 30] :m [0 1] :n [0 1]}))))
        "with 30 among k's values the same tree lowers")))

(def golden-rule-premises
  "The rule-premises snapshot of pull request 108, the table hive-ansatz
   carries as its lockstep copy."
  "test/hive_domain/golden/rule-premises.edn")

(deftest the-rule-table-hash-is-the-hash-of-the-golden-rule-premises
  (let [golden (edn/read-string (slurp golden-rule-premises))]
    (is (= rf/rule-premises (:snapshot/table golden)) "the golden is the live table")
    (is (= (evidence/sha256 (evidence/canonical-form (:snapshot/table golden)))
           (lower/rule-table-hash))
        "the hash is taken over the rule table, not a constant")
    (is (= "sha256:791f1830b5430299cd6306a03593c5f3c7792e0baf1257789b556da120b89be7"
           (lower/rule-table-hash))
        "pinned: a change to rule-premises changes it")))

(deftest a-bundle-must-carry-the-effect-condition-of-every-called-op
  (let [t {:pre [:= (v :n) 4] :post [:= (v :n) 8] :frame #{:n} :result (v :n)
           :stmt [:call :user/twice {:k (v :n)}]}
        opts {:contracts {:user/twice twice-contract}}
        effect-id :refine/op.user.twice.effect
        rule-statuses (stamping t :tested opts)
        without (bundle-for spec t rule-statuses #{} opts)
        with (bundle-for spec t (assoc rule-statuses effect-id :tested) #{} opts)]
    (is (not (contains? rule-statuses effect-id)) "the rules state no effect condition")
    (let [{:keys [reason obligation stamp] :as outcome}
          (compile! 'twice-no-effect-stamp t (assoc opts :domain spec :bundle without))]
      (is (= :refine-lower/obligation-below-stamp reason) (pr-str outcome))
      (is (= effect-id obligation) "the op's effect condition is named")
      (is (= :unproven stamp)))
    (let [{:keys [name] :as outcome}
          (compile! 'twice-effect-stamp t (assoc opts :domain spec :bundle with))]
      (is (some? name) (pr-str outcome))
      (is (= :tested (:status (get (lower/stamps name) effect-id)))))))

(deftest the-effect-stamp-names-the-trusted-function
  (testing "a call with :into: its op's function is trusted, and the stamp says which"
    (let [{:keys [name] :as outcome} (compile! 'bump-trusted (bump-tree [:= [:var :refine/ret] 5])
                                               bump-opts)
          stamps (lower/stamps name)
          effect (get stamps :refine/op.user.bump.effect)]
      (is (some? name) (pr-str outcome))
      (is (= '[hive-domain.refine-lower-test/succ] (:trusted-impls effect)))
      (is (= "contract checked, implementation trusted" (:evidence effect)))
      (is (not-any? :trusted-impls (vals (dissoc stamps :refine/op.user.bump.effect)))
          "only the op's effect stamp carries the trust")))
  (testing "a call without :into runs no function, so nothing is trusted"
    (let [t {:pre [:= (v :n) 4] :post [:= (v :n) 8] :frame #{:n} :result (v :n)
             :stmt [:call :user/twice {:k (v :n)}]}
          effect (get (lower/stamps (:name (compile! 'twice-untrusted t twice-opts)))
                      :refine/op.user.twice.effect)]
      (is (not (contains? effect :trusted-impls)))
      (is (= "contract checked" (:evidence effect))))))

(def dotted-contracts
  "Two ops whose names differ only in where the dot and the slash are."
  {:a.b/c {:params [] :pre true :post true :frame #{:x} :effect {:x 1}}
   :a/b.c {:params [] :pre true :post true :frame #{:y} :effect {:y 2}}})

(deftest every-called-op-has-its-own-effect-condition-id
  (let [id #'lower/op-condition-id
        ops [:a.b/c :a/b.c :a.b.c :a/b_c :a_b/c :a_/b :a/_b :a._d/b :a/._db :user/twice :twice]]
    (is (apply distinct? (map id ops)) (pr-str (map id ops)))
    (is (every? qualified-keyword? (map id ops)))
    (is (= (map id ops) (map (comp #(edn/read-string %) pr-str id) ops))
        "every id reads back as itself, so a bundle on disk keeps it")
    (is (= :refine/op.user.twice.effect (id :user/twice)) "an op with no dot or underscore keeps its id")
    (is (= :refine/op.twice.effect (id :twice))))
  (let [t {:pre true :post true :frame #{:x :y} :result [:+ (v :x) (v :y)]
           :stmt [:seq [:call :a.b/c {}] true [:call :a/b.c {}]]}
        opts {:contracts dotted-contracts :require-stamp :unproven}
        {:keys [name] :as outcome} (compile! 'dotted-ops t opts)
        conditions (#'lower/all-conditions t (select-keys opts [:contracts]))]
    (is (some? name) (pr-str outcome))
    (is (= 3 (name 0 0)) "x := 1 and y := 2, whatever they were")
    (is (= (count conditions) (count (lower/stamps name)))
        "one stamp per obligation: no two obligations share a stamp")))

(def square-contract
  "n := k(k+1), whose post n != 30 fails at k = 5. The literal 30 is compared
   with n; the substitution moves the boundary onto k."
  {:params [:k] :pre true :post [:not= (v :n) 30] :frame #{:n}
   :effect {:n [:* (v :k) [:+ (v :k) 1]]}})

(deftest an-adequate-domain-is-necessary-not-sufficient
  ;; Documented limit. The domain is
  ;; adequate by the rule: every variable has two values and the literal 30
  ;; is among n's. The tree still LOWERS, and the lowered function breaks the
  ;; op's post at m = 5, because the effect condition reads k(k+1) != 30 and
  ;; the rule never asks for k's boundary 5. :domain-inadequate refuses a
  ;; domain that cannot carry a check; it does not prove that one can.
  (let [t {:pre true :post true :frame #{:n} :result (v :n)
           :stmt [:call :user/sq {:k (v :m)}]}
        {:keys [name] :as outcome}
        (compile! 'square-limit t {:contracts {:user/sq square-contract} :require-stamp :unproven
                                   :values {:k [0 1] :n [0 1 30] :m [0 1]}})]
    (is (some? name) (str "the adequate-by-rule domain lowers the wrong contract: " (pr-str outcome)))
    (is (= 30 (apply name (map {'m 5 'n 0} (first (:arglists (meta name))))))
        "and the lowered code breaks the post the check passed, from m = 5")
    (is (= :refine-lower/refuted
           (refused 'square-wide t {:contracts {:user/sq square-contract} :require-stamp :unproven
                                    :values (fn [_] (range 0 31))}))
        "a domain that reaches k = 5 refutes it")))

(deftest the-domain-refusal-says-it-is-necessary-not-sufficient
  (let [e (try (lower/expansion 'small-domain-msg
                                {:pre true :post [:= (v :x) 5] :frame #{:x} :result (v :x)
                                 :stmt [:assign {:x 5}]}
                                (assoc no-evidence :values (fn [_] (range 0 3))))
               nil
               (catch clojure.lang.ExceptionInfo e e))]
    (is (= :refine-lower/domain-inadequate (:reason (ex-data e))))
    (is (str/includes? (str (ex-message e)) "necessary, not sufficient") (str (ex-message e)))))

(deftest the-result-variable-is-not-an-argument
  (let [prepared (#'lower/prepare 'bump-args (bump-tree) pure-bump-opts)
        {:keys [name]} (compile! 'bump-args (bump-tree) pure-bump-opts)]
    (is (= '[n] (:args prepared))
        ":refine/ret is proof data: only the variable the tree reads is an argument")
    (is (not-any? #(= 'ret %) (:args prepared)))
    (is (= 1 (-> name meta :arglists first count)) "so the function takes one argument")))

(deftest a-wrong-call-post-is-refuted-with-a-real-counterexample
  (let [t (bump-tree [:= [:var :refine/ret] 99])
        {:keys [reason obligation counterexample]
         :as outcome} (compile! 'bad-call t (assoc pure-bump-opts :values (fn [_] (range 0 10))))
        expression (:expression (first (filter #(= obligation (:id %))
                                               (rf/side-conditions t {:contracts (:contracts pure-bump-opts)}))))]
    (is (= :refine-lower/refuted reason) (pr-str outcome))
    (is (= :refine/s.post obligation) "the call's own postcondition is named")
    (is (some? counterexample))
    (is (false? (boolean (hive-domain.expr/evaluate expression counterexample)))
        "the counterexample really falsifies the obligation")))

(deftest a-wrong-rule-set-reaches-the-checking
  (let [wrong (assoc rf/rules :skip
                     (fn [_ _ _ path]
                       [{:id (rf/condition-id path :skip) :rule :skip :path path
                         :expression false}]))
        t {:pre true :post [:= (v :q) 1] :frame #{:q} :result (v :q)
           :stmt [:seq [:skip] [:var :q] [:assign {:q 1}]]}
        {:keys [reason obligation]} (compile! 'wrong-rules t
                                              {:rules wrong :require-stamp :unproven
                                               :values values})]
    (is (= :refine-lower/refuted reason) "the :rules option is honoured")
    (is (= :refine/s.1.skip obligation))))

;; ------------------------------------------------------------- refusals

(deftest a-tree-with-a-hole-does-not-compile
  (let [open (assoc-in (division :q) [:stmt 1] [:hole :init])
        {:keys [reason hole path]} (compile! 'holed open {:domain spec})]
    (is (= :refine-lower/hole reason))
    (is (= :init hole) "the hole is named")
    (is (= [1] path) "and where it is")))

(deftest a-wrong-invariant-does-not-compile-with-its-counterexample
  (testing "an invariant P does not establish is refuted, with a real counterexample"
    (let [bad [:and [:= (v :a) [:+ [:* (v :q) (v :b)] (v :r)]] [:>= (v :r) 1]]
          wrong (assoc-in (division :q) [:stmt 2] bad)
          {:keys [reason obligation counterexample]} (compile! 'wrong-inv wrong {:domain spec :values values})
          expression (:expression (first (filter #(= obligation (:id %))
                                                (rf/side-conditions wrong))))]
      (is (= :refine-lower/refuted reason))
      (is (qualified-keyword? obligation) "the obligation is named")
      (is (some? counterexample) "the refutation carries the state that breaks it")
      (is (false? (boolean (hive-domain.expr/evaluate expression counterexample)))
          "the counterexample really falsifies the obligation named")))
  (testing "a body that does not decrease the variant is refuted"
    (let [wrong (assoc-in (division :q) [:stmt 3 1 :body] [:assign {:q [:+ (v :q) 1]}])
          {:keys [reason obligation counterexample]} (compile! 'no-dec wrong {:domain spec :values values})
          expression (:expression (first (filter #(= obligation (:id %))
                                                (rf/side-conditions wrong))))]
      (is (= :refine-lower/refuted reason))
      (is (qualified-keyword? obligation) "the failing obligation is named")
      (is (false? (boolean (hive-domain.expr/evaluate expression counterexample)))
          (str "the counterexample falsifies it: " (pr-str counterexample))))))

(deftest a-refused-side-condition-does-not-compile
  (let [{:keys [reason refusal]} (compile! 'outside (assoc (division :q) :frame #{})
                                           {:domain spec})]
    (is (= :refine-lower/refused-condition reason))
    (is (= :outside-frame (:reason refusal)))))

(deftest an-obligation-below-its-stamp-does-not-compile
  (let [t (division :q)
        statuses (assoc (stamping t :tested) :refine/s.3.bound :unproven)
        {:keys [reason obligation stamp required]} (compile! 'weak t {:domain spec :values values
                                                                     :bundle (bundle-for spec t statuses #{})})]
    (is (= :refine-lower/obligation-below-stamp reason))
    (is (= :refine/s.3.bound obligation) "the obligation is named")
    (is (= :unproven stamp))
    (is (= :tested required)))
  (testing "an obligation the bundle does not state at all is unproven"
    (let [t (division :q)
          statuses (dissoc (stamping t :tested) :refine/s.3.init)
          {:keys [reason stamp]} (compile! 'absent t {:domain spec :values values
                                                     :bundle (bundle-for spec t statuses #{})})]
      (is (= :refine-lower/obligation-below-stamp reason))
      (is (= :unproven stamp))))
  (testing "a higher requirement refuses what the default accepts"
    (let [t (division :q)
          bundle (bundle-for spec t (stamping t :tested) #{})]
      (is (nil? (refused 'req-tested t {:domain spec :values values :bundle bundle})))
      (is (= :refine-lower/obligation-below-stamp
             (refused 'req-proven t {:domain spec :values values :bundle bundle
                                     :require-stamp :proven}))))))

(deftest a-proven-claim-without-a-certificate-is-not-proven
  (let [t countdown
        statuses (stamping t :proven)
        bundle (claimed (bundle-for spec t statuses #{}) :proven)
        all (into #{} (map :id (rf/side-conditions t)))
        full (claimed (bundle-for spec t statuses all) :proven)]
    (is (some #(= :refine/s.3.bound (peek (:path %))) (evidence/audit bundle))
        "the bundle claims proven and its own data says otherwise")
    (is (= :refine-lower/stamps-stale
           (refused 'claim t {:domain spec :values values :bundle bundle
                              :require-stamp :proven}))
        "the claim is not backed, so the bundle is stale")
    (testing "with a certificate for every condition it is trusted"
      (if (lower/rules-artifact-present?)
        (is (nil? (refused 'claim-ok t {:domain spec :values values :bundle full
                                        :require-stamp :proven
                                        :rules-proof {:rule-table-hash (lower/rule-table-hash)
                                                      :certificate lower/rules-certificate}}))
            "no refusal when every obligation is backed by a certificate, and the rules are proven")
        (kernel/skip! "a :proven tree over proven rules was not lowered"))
      (is (= :refine-lower/rules-unproven
             (refused 'claim-rules t {:domain spec :values values :bundle full
                                      :require-stamp :proven}))
          "certified obligations over evidence-only rules are not :proven"))
    (testing "a certificate for a condition the kernel cannot state proves nothing"
      (let [t (division :q)
            ids (map :id (rf/side-conditions t))
            invented (claimed (assoc (bundle-for spec t (stamping t :proven) #{}) :certificates
                                     (merge (zipmap ids (repeat {:theorem 't :params [] :prop true}))
                                            (stating spec t {})))
                              :proven)]
        (is (= [:refine-lower/stamps-stale :no-theorem]
               ((juxt :reason :problem)
                (compile! 'claim-invented t {:domain spec :bundle invented}))))))))

(deftest a-bundle-on-another-spec-hash-is-stale
  (let [t (division :q)
        elsewhere (assoc spec :types (assoc (:types spec) :refine/small
                                            {:schema [:int {:min 0 :max 9}]}))
        {:keys [reason stamps]} (compile! 'moved t
                                          {:domain spec
                                           :bundle (bundle-for elsewhere t (stamping t :tested) #{})})]
    (is (= :refine-lower/stamps-stale reason))
    (is (seq stamps) "the refusal carries the stamps it would have written")
    (is (every? #(= :stale (:status %)) (vals stamps)))))

(deftest a-bundle-of-another-lowering-version-is-stale
  (let [t (division :q)
        bundle (bundle-for spec t (stamping t :tested) #{})
        refused (fn [b] (select-keys (compile! 'relowered t {:domain spec :bundle b}) [:reason :stamps]))]
    (is (= {} (refused bundle)) "the bundle made now is accepted")
    (doseq [old [(dissoc bundle :lowering/version)
                 (update bundle :lowering/version dec)
                 (update bundle :lowering/version inc)]
            :let [{:keys [reason stamps]} (refused old)]]
      (is (= :refine-lower/stamps-stale reason))
      (is (seq stamps))
      (is (every? #(= :stale (:status %)) (vals stamps))))))

;; ------------------------------------------- the two limits of the layer

(def seq-body
  "Amendment rule 9: a loop body that is a :seq cannot pass its :dec premise."
  {:pre [:>= (v :x) 0] :post [:= (v :x) 0] :frame #{:x} :result (v :x)
   :stmt [:loop {:guard [:> (v :x) 0] :inv [:>= (v :x) 0] :variant (v :x)
                 :body [:seq [:skip] [:> (v :x) 0] [:assign {:x [:- (v :x) 1]}]]}]})

(deftest a-seq-loop-body-is-refused-by-name
  (let [{:keys [reason path]} (compile! 'seq-body seq-body {:domain spec})]
    (is (= :refine-lower/loop-body-seq reason))
    (is (= [] path))))

(defn- wrapped
  "`stmt` under `n` layers of `tag`. The wrapper's own expression is a
   tautology, so the tree still passes everything but the limit."
  [tag n stmt]
  (reduce (fn [s _] [tag [:>= (v :x) 0] s]) stmt (range n)))

(defn- wrapped-seq-loop
  "`seq-body` with its seq body wrapped in `n` layers of `tag`, so a limit that
   only looks at the body's first element is escaped."
  [tag n]
  (update-in seq-body [:stmt 1 :body] #(wrapped tag n %)))

(deftest a-wrapped-seq-loop-body-is-still-refused
  (doseq [[tag n] [[:weaken 1] [:strengthen 1] [:weaken 2] [:strengthen 3]]]
    (testing (pr-str [tag n])
      (let [{:keys [reason path]} (compile! 'wrapped (wrapped-seq-loop tag n) {:domain spec})]
        (is (= :refine-lower/loop-body-seq reason)
            "the limit sees the seq under the wrappers, and names its own reason")
        (is (= [] path) "the loop is named")))))

(deftest a-wrapped-seq-loop-body-is-refused-by-its-own-reason-with-values
  (let [{:keys [reason]} (compile! 'wrapped-v (wrapped-seq-loop :weaken 1)
                                   {:domain spec :values values})]
    (is (= :refine-lower/loop-body-seq reason)
        "a refutation does not stand in for the limit")))

(deftest a-wrapped-seq-body-still-compiles-when-it-is-not-a-loop-body
  (let [t {:pre true :post true :frame #{:x} :result (v :x)
           :stmt (wrapped :weaken 1 [:seq [:skip] [:var :x] [:assign {:x 1}]])}
        {:keys [name]} (compile! 'wrapped-plain t (assoc no-evidence :domain spec))]
    (is (some? name) "the wrapped seq body compiles outside a loop")
    (is (= 1 (name)) "and it runs: only the loop limit was ever about a seq")))

(deftest an-invalid-function-name-is-refused-by-its-own-reason
  (doseq [sym [:not-a-symbol 'wrapped:ns/fn 'if]]
    (testing (pr-str sym)
      (let [data (try (#'lower/prepare sym (division :q) {:domain spec})
                      (catch clojure.lang.ExceptionInfo e (ex-data e)))]
        (is (= :refine-lower/invalid-name (:reason data))
            "a bad name is its own reason, not :hole")))))

(def nested-loop
  "A loop inside a loop: the inner midpoint may not name the snapshot."
  {:pre true :post true :frame #{:x :y} :result (v :x)
   :stmt [:loop {:guard [:> (v :x) 0] :inv [:>= (v :x) 0] :variant (v :x)
                 :body [:loop {:guard [:> (v :y) 0] :inv [:>= (v :y) 0] :variant (v :y)
                               :body [:assign {:y [:- (v :y) 1]}]}]}]})

(deftest a-nested-loop-is-refused-by-name
  (let [{:keys [reason path]} (compile! 'nested nested-loop {:domain spec})]
    (is (= :refine-lower/nested-loop reason))
    (is (= [:body] path) "the nested loop is named by its path")))

(deftest the-refusal-reasons-are-a-closed-set
  (is (= #{:hole :invalid-name :refused-condition :refuted :stamps-stale
           :obligation-below-stamp :loop-body-seq :nested-loop :effect-outside-frame
           :unknown-implementation :domain-inadequate :rules-unproven
           :namespaced-argument :read-before-write :vars-required :vars-refused}
         lower/refusal-reasons)))

(def outside-frame-opts
  "`bump-contract` with its frame emptied and a post that reads no old value:
   the rule layer states it, and its effect on n leaves the frame."
  {:contracts {:user/bump (assoc bump-contract :frame #{} :post true)}
   :require-stamp :unproven})

(deftest a-refused-call-leaves-no-stamp-and-no-code
  (let [sym 'refused-call-stamps
        qualified (symbol (str test-ns) (str sym))
        t (bump-tree)
        outcome (compile! sym t outside-frame-opts)]
    (is (= :refine-lower/effect-outside-frame (:reason outcome)) (pr-str outcome))
    (is (not (contains? outcome :stamps)) "the refusal carries no stamps")
    (is (nil? (ns-resolve test-ns sym)) "no function is defined")
    (is (nil? (ns-resolve test-ns (symbol (str sym "__stamps__")))) "no stamps var either")
    (is (= {} (lower/stamps qualified)) "nothing is recorded under the name")
    (is (= :stale (lower/currency qualified t)) "so the name reads stale, never current")
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"outside its :frame"
                          (lower/expansion sym t outside-frame-opts))
        "the expansion refuses as the macro does, with no form and no stamps")))

;; ------------------------------------------------------ stamps and staleness

(deftest side-conditions-enter-the-bundle-with-their-stamp-and-the-spec-hash
  (let [t (division :q)
        bundle (bundle-for spec t (stamping t :tested) #{})
        {:keys [name]} (compile! 'stamped t {:domain spec :bundle bundle})
        recorded (lower/stamps name t)
        hash (evidence/spec-hash (domain/normalize spec))]
    (is (some? name))
    (is (= (set (map :id (rf/side-conditions t))) (set (keys recorded)))
        "one stamp per side condition, by its id")
    (is (every? #(= hash (:spec-hash %)) (vals recorded)) "each stamp carries the spec hash")
    (is (every? #(= :tested (:status %)) (vals recorded)) "and the bundle's status")
    (is (every? :tree-hash (vals recorded)) "and the tree hash it belongs to")
    (is (= :current (lower/currency name t)))))

(deftest a-changed-tree-makes-its-stamps-stale
  (let [t (division :q)
        {:keys [name]} (compile! 'changed t (assoc no-evidence :domain spec :values values))
        changed (update t :pre conj [:>= (v :a) 2])]
    (is (= :current (lower/currency name t)))
    (is (= :stale (lower/currency name changed)))
    (testing "every stamp of the changed tree reads stale, keeping what it was"
      (let [recorded (lower/stamps name changed)]
        (is (= (set (map :id (rf/side-conditions changed))) (set (keys recorded))))
        (is (every? #(= :stale (:status %)) (vals recorded)))
        (is (every? #(= :unproven (:was %)) (vals recorded)))))
    (testing "asking never changes what the original tree reads"
      (is (= :current (lower/currency name t))))))

(deftest a-stale-stamp-does-not-raise-a-status
  (let [t (division :q)
        bundle (bundle-for spec t (stamping t :tested) #{})
        {:keys [name]} (compile! 'never-up t {:domain spec :bundle bundle})
        changed (assoc t :post (conj post [:> (v :q) 0]))]
    (let [recorded (lower/stamps name changed)]
      (is (every? #(= :stale (:status %)) (vals recorded))
          "staleness is a currency change, never an upgrade")
      (is (every? #(= :tested (:was %)) (vals recorded))
          "and it keeps what the status was"))))

;; ------------------------------------------- the contract of a called op

(deftest a-call-tree-is-stamped-by-the-conditions-the-checking-states
  (let [t {:pre [:= (v :n) 4] :post [:= (v :n) 8] :frame #{:n} :result (v :n)
           :stmt [:call :user/twice {:k (v :n)}]}
        {:keys [name]} (compile! 'twice-stamped t twice-opts)
        ids (set (keys (lower/stamps name)))]
    (is (= #{:refine/s.pre :refine/s.post :refine/op.user.twice.effect} ids)
        "the call's pre and post, and the effect condition of its op; never :s.call")
    (is (= :current (lower/currency name t (select-keys twice-opts [:contracts]))))
    (testing "a changed contract makes the stamps stale"
      (is (= :stale (lower/currency name t {:contracts {:user/twice
                                                       (assoc twice-contract :pre true)}}))))))

(deftest an-effect-that-does-not-meet-its-post-is-refuted
  (let [t {:pre [:= (v :n) 4] :post true :frame #{:n} :result (v :n)
           :stmt [:call :user/twice {:k (v :n)}]}
        {:keys [reason obligation counterexample] :as outcome}
        (compile! 'loose-twice t {:contracts {:user/twice loose-twice-contract}
                                  :require-stamp :unproven
                                  :values (fn [_] (range -1 7))})]
    (is (= :refine-lower/refuted reason) (pr-str outcome))
    (is (= :refine/op.user.twice.effect obligation) "the op's own contract is named")
    (is (false? (boolean (hive-domain.expr/evaluate
                          [:implies [:> (v :k) 0] [:> [:* (v :k) 2] (v :n)]]
                          counterexample)))
        "the counterexample really breaks post[n := 2k]")))

(deftest an-effect-outside-the-contracts-frame-is-refused
  (doseq [[label stmt path] [["at the root" [:call :user/bump {:k (v :n)} :into :x] []]
                             ["inside a case, under weaken"
                              [:case [[:> (v :n) 2] [:weaken true [:call :user/bump {:k (v :n)} :into :x]]]
                               [[:<= (v :n) 2] [:skip]]]
                              [1 2]]]]
    (testing label
      (let [{:keys [reason op vars] :as outcome}
            (compile! 'outside-frame {:pre true :post true :frame #{:n :x} :result (v :x)
                                      :stmt stmt}
                      outside-frame-opts)]
        (is (= :refine-lower/effect-outside-frame reason) (pr-str outcome))
        (is (= [:user/bump #{:n}] [op vars]))
        (is (= path (:path outcome)))))))

(deftest a-call-with-into-and-no-function-is-refused
  (let [contract (dissoc pure-bump-contract :impl)
        t {:pre true :post true :frame #{:x} :result (v :x)
           :stmt [:call :user/nothing-here {:k 1} :into :x]}
        {:keys [reason op] :as outcome}
        (compile! 'no-impl t {:contracts {:user/nothing-here contract} :require-stamp :unproven})]
    (is (= :refine-lower/unknown-implementation reason) (pr-str outcome))
    (is (= :user/nothing-here op))))

;; ------------------------------------------- the check domain is adequate

(def counter
  "A tree whose post names the literal 5: x := 5."
  {:pre true :post [:= (v :x) 5] :frame #{:x} :result (v :x) :stmt [:assign {:x 5}]})

(deftest a-domain-without-a-compared-literal-is-inadequate
  (let [{:keys [reason variable literal] :as outcome}
        (compile! 'small-domain counter (assoc no-evidence :values (fn [_] (range 0 3))))]
    (is (= :refine-lower/domain-inadequate reason) (pr-str outcome))
    (is (= [:x 5] [variable literal]) "the literal the tree compares x with is named"))
  (is (some? (:name (compile! 'wide-domain counter (assoc no-evidence :values (fn [_] (range 0 7))))))
      "with 5 among the values the same tree lowers"))

(deftest a-domain-with-too-few-values-is-inadequate
  (let [t {:pre true :post [:>= (v :x) 0] :frame #{:x} :result (v :x) :stmt [:assign {:x 0}]}]
    (testing "a variable with one value"
      (let [{:keys [reason variable problem]} (compile! 'one-value t (assoc no-evidence :values {:x [0]}))]
        (is (= :refine-lower/domain-inadequate reason))
        (is (= [:x :too-few-values] [variable problem]))))
    (testing "a variable with none"
      (let [{:keys [reason problem]} (compile! 'no-values t (assoc no-evidence :values {}))]
        (is (= :refine-lower/domain-inadequate reason))
        (is (= :no-values problem))))
    (testing ":min-values is the caller's to raise"
      (is (= :refine-lower/domain-inadequate
             (refused 'three t (assoc no-evidence :values {:x [0 1]} :min-values 3)))))))

;; ------------------------------------------- the rules are evidence

(defn- proven-bundle
  "A bundle where every obligation of `triple` is proven with a certificate."
  ([triple] (proven-bundle triple {}))
  ([triple opts]
   (claimed (bundle-for spec triple (stamping triple :proven opts)
                        (into #{} (map :id (rf/side-conditions triple opts))) opts)
            :proven)))

(declare real-rules-proof)

(deftest a-proven-tree-needs-proven-rules
  (let [t countdown
        options {:domain spec :values values :bundle (proven-bundle t) :require-stamp :proven}]
    (let [{:keys [reason rule-table-hash] :as outcome} (compile! 'proven-on-evidence t options)]
      (is (= :refine-lower/rules-unproven reason) (pr-str outcome))
      (is (= (lower/rule-table-hash) rule-table-hash)))
    (testing "a proof of another rule table does not count"
      (is (= :refine-lower/rules-unproven
             (refused 'proof-elsewhere t (assoc options :rules-proof {:rule-table-hash "sha256:00"
                                                                     :certificate {}})))))
    (testing "the hive-ansatz certificate of these rules lowers it, and every stamp says so"
      (if (lower/rules-artifact-present?)
        (let [{:keys [name] :as outcome}
              (compile! 'proven-rules t (assoc options :rules-proof (real-rules-proof)))]
          (is (some? name) (pr-str outcome))
          (is (every? #(= :proof (:rules %)) (vals (lower/stamps name)))))
        (kernel/skip! "the certificate's bytes were not hashed, so the :proof path was not measured")))
    (testing "a custom rule set is never covered by the proof"
      (is (= :refine-lower/rules-unproven
             (refused 'custom-rules t (assoc options :rules rf/rules
                                             :bundle (proven-bundle t {:rules rf/rules})
                                             :rules-proof (real-rules-proof))))))))

(defn- real-rules-proof
  "The rules proof naming the certificate hive-ansatz 0.1.6 produces."
  []
  {:rule-table-hash (lower/rule-table-hash) :certificate lower/rules-certificate})

(def foreign-certificates
  "Rules proofs that are not the hive-ansatz certificate of this rule table."
  {"an empty certificate" {:rule-table-hash (lower/rule-table-hash) :certificate {}}
   "a map with a wrong rule-table hash"
   {:rule-table-hash (str "sha256:" (apply str (repeat 64 "a")))
    :certificate lower/rules-certificate}
   "a well-formed hive-ansatz ArtifactRef for another theorem"
   {:rule-table-hash (lower/rule-table-hash)
    :certificate {:law-id :demo/law :theorem 'hs-cbc-skip-sound
                  :artifact (str "sha256:" (apply str (repeat 64 "b"))) :prover :ansatz}}
   "the hive-ansatz descriptor with another artifact hash"
   {:rule-table-hash (lower/rule-table-hash)
    :certificate (assoc lower/rules-certificate :certificate/sha256
                        (str "sha256:" (apply str (repeat 64 "c"))))}
   "the hive-ansatz descriptor of another rule-premises snapshot"
   {:rule-table-hash (lower/rule-table-hash)
    :certificate (assoc lower/rules-certificate :certificate/rule-premises-sha256
                        (apply str (repeat 64 "d")))}
   "the hive-ansatz descriptor with a theorem missing"
   {:rule-table-hash (lower/rule-table-hash)
    :certificate (update lower/rules-certificate :certificate/theorems pop)}})

(deftest only-the-hive-ansatz-certificate-of-these-rules-is-a-proof
  (let [t countdown
        options {:domain spec :values values :bundle (proven-bundle t) :require-stamp :proven}]
    (doseq [[label proof] foreign-certificates]
      (testing label
        (let [{:keys [reason] :as outcome} (compile! 'foreign-proof t (assoc options :rules-proof proof))]
          (is (= :refine-lower/rules-unproven reason) (pr-str outcome)))
        (let [{:keys [name]} (compile! 'foreign-proof-tested t (assoc (ok-options t) :rules-proof proof))]
          (is (every? #(= :evidence (:rules %)) (vals (lower/stamps name)))
              "a stamp never says :proof, nor :claimed, for it"))))
    (testing "the real descriptor is :proof only when the artifact bytes hash to it"
      (let [{:keys [name]} (compile! 'real-proof-tested t (assoc (ok-options t) :rules-proof (real-rules-proof)))]
        (is (every? #(= (if (lower/rules-artifact-present?) :proof :claimed) (:rules %))
                    (vals (lower/stamps name)))
            "without hive-ansatz on the classpath the descriptor is a claim, never a proof")))
    (when-not (lower/rules-artifact-present?)
      (testing "and a claim does not lower a :proven tree"
        (is (= :refine-lower/rules-unproven
               (refused 'claimed-proof t (assoc options :rules-proof (real-rules-proof)))))))))

(deftest the-certificate-bytes-decide-between-proof-claim-and-evidence
  (let [basis #'lower/rules-basis
        sha (:certificate/sha256 lower/rules-certificate)]
    (is (= :proof (basis (real-rules-proof) nil sha)) "bytes that hash to the certificate")
    (is (= :claimed (basis (real-rules-proof) nil nil)) "no certificate file on the classpath")
    (is (= :evidence (basis (real-rules-proof) nil (str "sha256:" (apply str (repeat 64 "e")))))
        "a file whose bytes are not the certificate's is not a proof, nor a claim")
    (is (= :evidence (basis {:rule-table-hash (lower/rule-table-hash) :certificate {}} nil sha))
        "an empty certificate stays evidence even beside the real bytes")
    (is (= :evidence (basis (real-rules-proof) rf/rules sha)) "a custom rule set")))

(deftest the-certificate-descriptor-names-hive-ansatz-0-1-6
  (is (= {:certificate/prover :hive-ansatz
          :certificate/version "0.1.6"
          :certificate/resource "hive_ansatz/cbc/rules_soundness.cbor"
          :certificate/sha256 "sha256:1c1da6300a0cace403533ecb13e1b9e8dfe7a959d0c595c5d6468b55a9cfd035"
          :certificate/theorems '[hs-cbc-skip-sound hs-cbc-assign-sound hs-cbc-seq-sound
                                  hs-cbc-case-sound hs-cbc-loop-sound hs-cbc-call-sound
                                  hs-cbc-weaken-sound hs-cbc-strengthen-sound]
          :certificate/rule-premises-sha256
          "2fa561b8cdd297f924f895d18084fec3bce10450652e7800998fdbd882b7f8a0"}
         lower/rules-certificate))
  (is (= (:snapshot/sha256 (edn/read-string (slurp golden-rule-premises)))
         (:certificate/rule-premises-sha256 lower/rules-certificate))
      "the certificate was produced for the golden rule-premises snapshot"))

(deftest every-stamp-names-its-rules-and-keeps-what-it-was
  (let [t (division :q)
        {:keys [name]} (compile! 'evidence-rules t (ok-options t))]
    (is (every? #(= :evidence (:rules %)) (vals (lower/stamps name)))
        "without a rules proof the stamps rest on evidence")
    (is (every? #(= :tested (:was %)) (vals (lower/stamps name)))
        ":was is on every stamp, current ones included")))
