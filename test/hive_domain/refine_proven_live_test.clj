(ns hive-domain.refine-proven-live-test
  "Trees whose side conditions the real kernel discharges, lowered with
   `:require-stamp :proven` and then run: a stamped function returns a value its
   postcondition allows, or there is no function."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.examples.refine :as rf]
            [hive-domain.kernel-skip :as kernel]
            [hive-domain.proof :as proof]
            [hive-domain.refine.lower :as lower]
            [hive-domain.tools :as tools]
            [hive-domain.old-name :as old-name])
  (:import [java.io File]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- v [x] [:var x])
(def ^:private ret (v :refine/ret))
(defn- up-to [n] {:schema [:int {:min 0 :max n}]})

(def ^:private types
  {:t/low (up-to 1) :t/small (up-to 3) :t/int {:schema :int} :t/flag {:schema :boolean}
   :t/tag {:schema [:enum :p :q]}})

(defn- with-kernel
  "`f` of the kernel's ports over a certificate folder that is deleted
   afterwards, or a skip that says `reason`."
  [reason f]
  (let [store (.toFile (Files/createTempDirectory "refine-proven" (make-array FileAttribute 0)))]
    (try (if-let [ports (tools/ansatz-ports store)] (f ports) (kernel/skip! reason))
         (finally (run! #(.delete ^File %) (reverse (file-seq store)))))))

(defn- proven-bundle
  "The evidence bundle of `triple` with what the kernel answers for each of its
   obligations."
  [ports spec vars contracts triple]
  (let [normal (domain/normalize spec)
        obligations (rf/all-obligations (cond-> {:types (:types normal) :vars vars}
                                          contracts (assoc :contracts contracts))
                                        triple)
        backend (proof/ansatz-backend ports)]
    (evidence/bundle {:domain normal :machines {}
                      :laws (update-vals obligations
                                         (constantly {:kind :refinement :params {} :assert true}))
                      :proofs (into (sorted-map)
                                    (map (fn [[id o]] [id (proof/attempt backend o)]))
                                    obligations)}
                     {:module "refine-proven"})))

(def ^:private spec
  {:domain/id :refine/proven :domain/version "1" :types types
   :laws {} :machines {} :operations {}})

(defn- lowered
  "`{:value :stamps}` of the function `triple` lowers to at `:proven`, called
   with `args`, or the data of its refusal. `bundle` is what the kernel proves
   of the tree when none is given; `values` are checked when given."
  [ports {:keys [vars contracts triple args bundle values]}]
  (let [sym (gensym "proven")]
    (try
      (binding [*ns* (the-ns 'hive-domain.refine-proven-live-test)]
        (let [f (eval (:form (lower/expansion
                              sym triple
                              (cond-> {:domain spec :vars vars :contracts contracts
                                       :require-stamp :proven
                                       :bundle (or bundle (proven-bundle ports spec vars contracts triple))
                                       :rules-proof {:rule-table-hash (lower/rule-table-hash)
                                                     :certificate lower/rules-certificate}}
                                values (assoc :values values)))))]
          {:value (apply f args)
           :stamps (set (map (juxt :status :rules) (vals (lower/stamps f))))}))
      (catch clojure.lang.ExceptionInfo e
        (dissoc (ex-data e) :error :stamps :spec-hash :bundle-hash :unsupported :stamp :required
                :path :reads)))))

(defn- bumped
  "`x` := a, then one more by a call. `mid` holds between the two, and the
   contract names the value of `x` before the call `old`."
  [x old mid post]
  {:vars {:a :t/small x :t/int}
   :contracts {:user/bump {:params [] :pre [:>= (v x) 0] :post [:= (v x) [:+ (v old) 1]]
                           :frame #{x} :effect {x [:+ (v x) 1]}}}
   :triple {:pre [:>= (v :a) 0] :post post :frame #{x} :result (v x)
            :stmt [:seq [:assign {x (v :a)}] mid [:call :user/bump {}]]}
   :args [3]})

(def ^:private proven #{[:proven :proof]})

(deftest ^:kernel a-variable-has-the-type-it-is-declared-with
  (with-kernel "no tree over namespaced variables was proven"
    (fn [ports]
      (let [x :order/count
            at-most-two (fn [old] (bumped x old [:>= (v x) 0] [:<= ret 2]))]
        (testing "the function returns 4 for a = 3, so a post that allows 2 is not proven"
          (is (= {:reason :refine-lower/obligation-below-stamp :obligation :refine/s.3.post}
                 (lowered ports (at-most-two (rf/old-var x))))))
        (testing "the old name of another variable is refused"
          (is (= {:reason :refine-lower/refused-condition
                  :refusal {:reason :reserved-name :op :user/bump :vars #{:old/count}}}
                 (lowered ports (at-most-two :old/count)))))
        (testing "a right tree is still proven"
          (is (= {:value 4 :stamps proven}
                 (lowered ports (bumped x (rf/old-var x) [:= (v x) (v :a)]
                                        [:= ret [:+ (v :a) 1]])))))))))

(defn- bundle-of-0-5-3
  "The bundle 0.5.3 made: an old name had no namespace, and a certificate does
   not have the expression it proves."
  [ports {:keys [vars contracts triple]}]
  (-> (with-redefs [rf/old-var (fn [x] (keyword "old" (name x)))
                    old-name/base-name (fn [x] (if (= "old" (namespace x)) (keyword (name x)) x))]
        (proven-bundle ports spec vars contracts triple))
      (update :certificates update-vals #(dissoc % :expression))))

(deftest ^:kernel a-bundle-of-0-5-3-proves-no-tree-with-an-old-name-it-confused
  (with-kernel "no bundle in the form of 0.5.3 was proven"
    (fn [ports]
      (let [x :order/count
            at-most-two (fn [old] (bumped x old [:>= (v x) 0] [:<= ret 2]))
            false-bundle (bundle-of-0-5-3 ports (assoc-in (at-most-two :old/count) [:vars :count] :t/low))
            plain (bumped :total :old/total [:= (v :total) (v :a)] [:= ret [:+ (v :a) 1]])]
        (is (= #{:proven} (set (map :status (vals (:laws false-bundle)))))
            "the kernel proves what 0.5.3 stated, which is not the tree")
        (is (= {:reason :refine-lower/stamps-stale :problem :other-tree :obligation :refine/s.3.post}
               (lowered ports (assoc (at-most-two (rf/old-var x)) :bundle false-bundle))))
        (testing "a tree without such a name needs no new proof"
          (is (= {:value 4 :stamps proven}
                 (lowered ports (assoc plain :bundle (bundle-of-0-5-3 ports plain))))))))))

(defn- copied
  "`x` := a, nothing, then the result x, at most 1."
  [vars pre]
  {:vars vars :args [3]
   :triple {:pre pre :post [:<= ret 1] :frame #{:x} :result (v :x)
            :stmt [:seq [:assign {:x (v :a)}] [:<= (v :x) 1] [:skip]]}})

(deftest ^:kernel a-write-outside-its-type-is-never-proven
  (with-kernel "no narrowing write was given to the kernel"
    (fn [ports]
      (let [narrow {:a :t/small :x :t/low}
            open (assoc-in (copied narrow true) [:triple :stmt 2] true)]
        (is (= {:reason :refine-lower/obligation-below-stamp :obligation :refine/s.1.inside}
               (lowered ports open))
            "the function returns 3 for a = 3")
        (is (= {:value 1 :stamps proven}
               (lowered ports (assoc (copied narrow [:<= (v :a) 1]) :args [1]))))))))

(deftest ^:kernel a-proof-for-narrower-types-proves-nothing-for-wider-ones
  (with-kernel "no bundle was proven for other types"
    (fn [ports]
      (let [given (copied {:a :t/small :x :t/int} true)
            low (copied {:a :t/low :x :t/int} true)
            bundle (proven-bundle ports spec (:vars low) nil (:triple low))]
        (is (= #{:proven} (set (map :status (vals (:laws bundle))))))
        (is (= {:reason :refine-lower/stamps-stale :problem :other-types :obligation :refine/s.1.assign}
               (lowered ports (assoc given :bundle bundle)))
            "the function returns 3 for a = 3")))))

(deftest ^:kernel a-declared-boolean-that-values-contradicts-is-refused
  (with-kernel "no tree over declared Booleans was proven"
    (fn [ports]
      (let [either [:or (v :x) (v :z)]
            given {:vars {:x :t/flag :y :t/flag :z :t/flag} :args [false true]
                   :values {:x [true false] :y [true false] :z [true false]}
                   :triple {:pre true :frame #{:y} :result (v :y) :stmt [:assign {:y either}]
                            :post [:and [:implies either ret] [:implies ret either]]}}]
        (is (= {:value true :stamps proven} (lowered ports given)))
        (is (= {:reason :refine-lower/vars-refused :problem :value-outside-type
                :variable :x :type :t/flag :value 1}
               (lowered ports (update-in given [:values :x] conj 1))))))))

(deftest ^:kernel an-argument-named-like-a-call-is-proven-and-right
  (with-kernel "no tree with an argument named like an operator was proven"
    (fn [ports]
      (doseq [op [:min :max :not :assoc :cond :let]
              :let [expected [:if [:not (v :b)] [:min (v :a) 2] [:max (v :a) 1]]
                    names (sort [:a :b op])
                    given {:vars {:a :t/small :b :t/flag :y :t/int op :t/tag}
                           :triple {:pre [:or [:= (v op) :p] [:= (v op) :q]]
                                    :post [:= ret expected] :frame #{:y} :result (v :y)
                                    :stmt [:case [[:not (v :b)] [:assign {:y [:min (v :a) 2]}]]
                                           [(v :b) [:assign {:y [:max (v :a) 1]}]]]}}
                    bundle (proven-bundle ports spec (:vars given) nil (:triple given))]
              a (range 4) b [true false]]
        (is (= {:value (if b (max a 1) (min a 2)) :stamps proven}
               (lowered ports (assoc given :bundle bundle :args (map {:a a :b b op :p} names))))
            (pr-str [op a b]))))))

(defn- one-arm
  "Writes `x` in one arm of a case; the other arm runs `otherwise`."
  [x otherwise]
  {:vars {:a :t/small x :t/small} :contracts {}
   :triple {:pre [:>= (v x) 0] :post [:>= ret 0] :frame #{x} :result (v x)
            :stmt [:case [[:> (v :a) 0] [:assign {x 1}]] [[:<= (v :a) 0] otherwise]]}
   :args [0]})

(deftest ^:kernel a-variable-read-before-it-is-written-is-never-proven
  (with-kernel "no tree that reads a variable early was proven"
    (fn [ports]
      (doseq [x [:x :m/x]]
        (testing (str x)
          (is (= {:reason :refine-lower/read-before-write :vars #{x}}
                 (lowered ports (one-arm x [:skip]))))
          (is (= {:value 2 :stamps proven}
                 (lowered ports (one-arm x [:assign {x 2}])))
              "written in both arms"))))))
