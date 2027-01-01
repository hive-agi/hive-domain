(ns hive-domain.refine-recorded-test
  "A proven row of a bundle counts for the tree it was proven for. A row made by
   0.5.3 or older does not say which one that was."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.bootstrap :as boot]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.examples.refine :as rf]
            [hive-domain.proof :as proof]
            [hive-domain.refine.lower :as lower]
            [hive-domain.old-name :as old-name]
            [hive-domain.refine.theorem-names :as theorem-names]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- v [x] [:var x])

(def ^:private spec
  {:domain/id :refine/recorded :domain/version "1"
   :types {:t/small {:schema [:int {:min 0 :max 3}]} :t/wide {:schema [:int {:min 0 :max 4}]}}
   :laws {} :machines {} :operations {}})

(def ^:private believer
  "A backend that proves what it is asked: no test here is about the kernel."
  {:prove #(assoc (select-keys % [:theorem :params :prop]) :status :proven)
   :verify (constantly true)})

(defn- contracts [x]
  {:user/bump {:params [] :pre [:>= (v x) 0] :post [:= (v x) [:+ (v (rf/old-var x)) 1]]
               :frame #{x} :effect {x [:+ (v x) 1]}}})

(defn- bumped
  "`x` := a, then one more by a call; the result is at most `most`."
  [x most]
  {:pre [:>= (v :a) 0] :post [:<= (v :refine/ret) most] :frame #{x} :result (v x)
   :stmt [:seq [:assign {x (v :a)}] [:>= (v x) 0] [:call :user/bump {}]]})

(defn- bundle-of [x triple]
  (let [normal (domain/normalize spec)
        obligations (rf/all-obligations {:types (:types normal) :vars {:a :t/small x :t/wide}
                                         :contracts (contracts x)} triple)]
    (evidence/bundle {:domain normal :machines {}
                      :laws (update-vals obligations
                                         (constantly {:kind :refinement :params {} :assert true}))
                      :proofs (update-vals obligations #(proof/attempt believer %))}
                     {:module "refine-recorded"})))

(defn- as-of-0-5-3
  "`bundle` in the form 0.5.3 wrote: version 1, and no certificate has the
   expression it proves."
  [bundle]
  (-> (assoc bundle :bundle/version 1)
      (update :certificates update-vals #(dissoc % :expression))))

(defn- outcome
  "The statuses of the stamps of `triple` under `bundle`, or its refusal."
  [x triple bundle]
  (try
    (->> (lower/expansion 'recorded triple {:domain spec :bundle bundle :contracts (contracts x)
                                            :vars {:a :t/small x :t/wide}})
         :stamps vals (map :status) set)
    (catch clojure.lang.ExceptionInfo e
      (assoc (select-keys (ex-data e) [:reason :problem])
             :prove-again? (str/includes? (ex-message e) "prove it again")
             :stamps (set (map :status (vals (:stamps (ex-data e)))))))))

(defn- stale [problem]
  {:reason :refine-lower/stamps-stale :problem problem :prove-again? true :stamps #{:stale}})

(defn- confused
  "The bundle 0.5.3 made for a tree over `x`: an old name lost its namespace."
  [x triple]
  (with-redefs [rf/old-var (fn [x] (keyword "old" (name x)))
                old-name/base-name (fn [x] (if (= "old" (namespace x)) (keyword (name x)) x))]
    (let [normal (domain/normalize spec)
          obligations (rf/all-obligations {:types (:types normal) :contracts (contracts x)
                                           :vars {:a :t/small x :t/wide (keyword (name x)) :t/small}}
                                          triple)]
      (as-of-0-5-3
       (evidence/bundle {:domain normal :machines {}
                         :laws (update-vals obligations
                                            (constantly {:kind :refinement :params {} :assert true}))
                         :proofs (update-vals obligations #(proof/attempt believer %))}
                        {:module "refine-recorded"})))))

(deftest a-row-that-does-not-say-what-it-proves
  (doseq [x [:count :order/count]
          :let [triple (bumped x 4)
                bundle (as-of-0-5-3 (bundle-of x triple))]]
    (testing (str x ": its theorem says it, so it counts for its tree")
      (is (= #{:proven} (outcome x triple bundle))))
    (testing (str x ": and for no other")
      (is (= (stale :other-tree) (outcome x (bumped x 2) bundle)))))
  (testing "one that confused the old value of a namespaced variable"
    (let [x :order/count triple (bumped x 4)]
      (is (= (stale :other-tree) (outcome x triple (confused x triple)))))))

(deftest a-row-that-says-what-it-proves-counts-for-that-alone
  (doseq [x [:count :order/count]
          :let [bundle (bundle-of x (bumped x 4))]]
    (is (= #{:proven} (outcome x (bumped x 4) bundle)))
    (is (= (stale :other-tree) (outcome x (bumped x 2) bundle)))
    (testing "read back from disk"
      (let [file (doto (java.io.File/createTempFile "recorded" ".edn") .deleteOnExit)]
        (evidence/write! (.getPath file) bundle)
        (is (= #{:proven} (outcome x (bumped x 4) (evidence/read (.getPath file)))))))))

(deftest a-bundle-counts-however-its-maker-printed
  (let [x :count triple (bumped x 4)
        bundles (for [maps? [true false]]
                  (binding [*print-namespace-maps* maps? *print-length* 2 *print-level* 2]
                    (bundle-of x triple)))]
    (is (apply = (bundle-of x triple) bundles))
    (is (= #{:proven} (binding [*print-namespace-maps* false *print-length* 2]
                        (outcome x triple (first bundles)))))
    (testing "0.5.3 outside clojure.main gave its theorems other names"
      (let [old (as-of-0-5-3 (binding [theorem-names/*namespace-maps* false] (bundle-of x triple)))]
        (is (not= (as-of-0-5-3 (bundle-of x triple)) old))
        (is (= #{:proven} (outcome x triple old)))
        (is (= (stale :other-tree) (outcome x (bumped x 2) old)))))))

(deftest a-tested-row-is-not-asked-what-it-proves
  (let [x :order/count
        triple (bumped x 4)
        proven (bundle-of x triple)
        tested (evidence/bundle {:domain (domain/normalize spec) :machines {}
                                 :laws (update-vals (:laws proven)
                                                    (constantly {:kind :refinement :params {} :assert true}))}
                                {:module "refine-recorded"
                                 :tests (update-vals (:laws proven) (constantly {:seeds [0] :trials 8}))})]
    (is (= #{:tested} (outcome x triple tested)))))

(deftest the-bootstrap-bundles-stay-current
  (is (not-any? :expression (vals (:certificates (boot/read-bundle :stamp-below?))))
      "0.5.3 made this one, before a certificate had its expression")
  (doseq [id (keys (boot/trees))
          :let [d (boot/decision id)
                options (dissoc (boot/options d) :require-stamp :rules-proof)]]
    (testing (str id)
      (is (= #{:proven} (set (map :status (vals (:stamps (lower/expansion 'boot (:triple d)
                                                                          options))))))))))
