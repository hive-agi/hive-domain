(ns hive-domain.evidence-ownership-mutants
  "Mutation check for the evidence-ownership fix (card 20261221204655-7cc44822).

   Each mutant reverts ONE part of the fix in its source file, reloads that
   namespace, runs the tests of `hive-domain.evidence-ownership-test` that must
   catch it, prints the outcome, and restores the source and the namespace. The
   deftest passes only when every mutant is killed by one of its matching tests.

   Not part of any gate (it rewrites source files while it runs). Run it by
   hand on the offload cluster, naming the dev dir and this namespace:
     clojure -J-Xmx1400m -J-Dhive.kg.backend=datascript \\
       -J-Dhive.domain.kernel=required -M:test:test-tla:test-kernel \\
       -d dev -n hive-domain.evidence-ownership-mutants"
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is]]
            [clojure.test :as t]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private test-ns 'hive-domain.evidence-ownership-test)

(def ^:private mutants
  [{:id :law-errors-in-check
    :file "src/hive_domain/core.cljc"
    :from "          (into (oid/law-errors domain))\n"
    :to ""
    :why "(1a) check no longer refuses a law id in the generated space"
    :tests '[a-law-under-the-id-of-an-obligation-is-refused
             a-reserved-law-id-is-refused-that-collides-with-nothing]}

   {:id :duplicate-against-every-law
    :file "src/hive_domain/proof.clj"
    :from "  (let [generated (machine-obligations artifact)\n        laws (into {} (map (fn [[id law]] [id {:law id :kind (:kind law)}])) (:laws artifact))]\n    (oid/distinct-index laws generated)\n    (into (obligations artifact) generated)))"
    :to "  (oid/distinct-index (obligations artifact) (machine-obligations artifact)))"
    :why "(1a) a proof run no longer sees a law without an obligation colliding with a machine's generated id"
    :tests '[a-law-under-the-id-of-an-obligation-is-refused]}

   {:id :owned-any-slot
    :file "src/hive_domain/evidence/ownership.clj"
    :from "  (and (= law-id (:certificate entry))\n       (not (oid/generated? law-id))\n       (contains? (:certificates bundle) law-id)))"
    :to "  (and (not (oid/generated? law-id))\n       (contains? (:certificates bundle) (:certificate entry))))"
    :why "(2) a law row may name any certificate of the bundle"
    :tests '[no-law-row-borrows-a-certificate]}

   {:id :owned-generated-slot
    :file "src/hive_domain/evidence/ownership.clj"
    :from "  (and (= law-id (:certificate entry))\n       (not (oid/generated? law-id))\n       (contains? (:certificates bundle) law-id)))"
    :to "  (and (= law-id (:certificate entry))\n       (contains? (:certificates bundle) law-id)))"
    :why "(1b) a law under the id of a generated obligation owns that obligation's slot"
    :tests '[a-law-row-under-the-id-of-an-obligation-owns-nothing]}

   {:id :statement-of-the-law
    :file "src/hive_domain/evidence/ownership.clj"
    :from "        :when (and law (= :proven (:status entry))\n                   (not (and (owned? bundle id entry)\n                             (proof/states-obligation?\n                              (law-obligation spec premises id law)\n                              (get-in bundle [:certificates id])))))]"
    :to "        :when (and law (= :proven (:status entry))\n                   (not (owned? bundle id entry)))]"
    :why "(2) given the spec, a copied certificate in the law's own slot is believed"
    :tests '[no-law-row-borrows-a-certificate a-vacuous-law-is-not-proven-by-its-own-theorem]}

   {:id :rows-of-the-spec
    :file "src/hive_domain/evidence/ownership.clj"
    :from "  (let [declared (declared-rows spec)\n        recorded (recorded-rows bundle)]\n    (for [path (sort-by pr-str (into (set (keys declared)) (keys recorded)))\n          :let [claim (when (contains? recorded path) (get recorded path))\n                support (when (contains? declared path) (get declared path))]\n          :when (or (not= (contains? recorded path) (contains? declared path))\n                    (not= claim support))]\n      {:path path :claimed claim :supported support})))"
    :to "  [])"
    :why "(2) a bundle may have other rows than its spec, or miss one, or relabel one"
    :tests '[a-bundle-has-the-rows-of-its-spec-and-no-other
             the-rows-of-a-bundle-are-exactly-the-rows-of-its-spec]}

   {:id :absent-row-is-the-keyword-missing
    :file "src/hive_domain/evidence/ownership.clj"
    :from "  (let [declared (declared-rows spec)\n        recorded (recorded-rows bundle)]\n    (for [path (sort-by pr-str (into (set (keys declared)) (keys recorded)))\n          :let [claim (when (contains? recorded path) (get recorded path))\n                support (when (contains? declared path) (get declared path))]\n          :when (or (not= (contains? recorded path) (contains? declared path))\n                    (not= claim support))]\n      {:path path :claimed claim :supported support})))"
    :to "  (let [declared (declared-rows spec)\n        recorded (recorded-rows bundle)]\n    (for [path (sort-by pr-str (into (set (keys declared)) (keys recorded)))\n          :let [claimed (get recorded path :missing)\n                supported (get declared path :missing)]\n          :when (not= claimed supported)]\n      {:path path :claimed claimed :supported supported})))"
    :why "(A of the PR 200 review) absence is a keyword a row's kind may carry"
    :tests '[a-row-of-kind-missing-is-not-an-absent-row
             the-rows-of-a-bundle-are-exactly-the-rows-of-its-spec]}

   {:id :kindless-row-counts-as-not-liveness
    :file "src/hive_domain/evidence.clj"
    :from "        proven? (and (some? kind)\n                     (not (liveness-kinds kind))"
    :to "        proven? (and (not (liveness-kinds kind))"
    :why "(B of the PR 200 review) a row without a kind is read as no liveness row"
    :tests '[a-row-without-a-kind-is-never-proven]}

   {:id :invariant-owns-its-obligations
    :file "src/hive_domain/evidence/joint.clj"
    :from "    {:proven? (and (boolean (seq obligations))\n                   (every? #(oid/owned-by? % :inductive machine-id invariant-id) obligations)\n                   (every? some? certificates)"
    :to "    {:proven? (and (boolean (seq obligations))\n                   (every? some? certificates)"
    :why "(1c) a machine invariant row counts the obligations of another invariant"
    :tests '[a-machine-row-owns-the-obligations-it-lists
             a-machine-row-names-only-obligations-of-its-own-machine]}

   {:id :result-under-its-own-id
    :file "src/hive_domain/evidence.clj"
    :from "  (boolean (and (= id (:law result))\n                (= :proven (:status result)) (true? (:verified? result))"
    :to "  (boolean (and (= :proven (:status result)) (true? (:verified? result))"
    :why "(1c) evidence/bundle reads a proof result under a row it does not name"
    :tests '[a-result-of-another-subject-stamps-no-law
             a-foreign-result-takes-no-machine-obligation-slot]}

   {:id :index-under-its-own-id
    :file "src/hive_domain/proof.clj"
    :from "                (when (and (= id law) (= :proven status) (true? verified?))"
    :to "                (when (and (= :proven status) (true? verified?))"
    :why "(1c) proof/certificate-index files a certificate under a row its result does not name"
    :tests '[a-result-of-another-subject-stamps-no-law
             a-foreign-result-takes-no-machine-obligation-slot]}])

(defn- find-all
  "Start offsets of every non-overlapping occurrence of `needle` in `text`."
  [text needle]
  (loop [from 0 acc []]
    (let [i (.indexOf ^String text ^String needle (int from))]
      (if (neg? i)
        acc
        (recur (+ i (count needle)) (conj acc i))))))

(defn- namespace-of [file]
  (-> file
      (str/replace-first "./" "")
      (str/replace-first "src/" "")
      (str/replace #"\.(clj|cljc|cljs)$" "")
      (str/replace "/" ".")
      (str/replace "_" "-")
      symbol))

(defn- reload! [ns-sym]
  (require ns-sym :reload))

(defn- run-test
  "Pass/fail/error counts and the first three failure messages of deftest var `v`."
  [v]
  (let [acc (atom {:pass 0 :fail 0 :error 0 :messages []})]
    (binding [t/report (fn [m]
                         (case (:type m)
                           :pass (swap! acc update :pass inc)
                           :fail (do (swap! acc update :fail inc)
                                     (swap! acc update :messages conj
                                            (str (:message m) " | expected: " (pr-str (:expected m))
                                                 " | actual: " (pr-str (:actual m)))))
                           :error (do (swap! acc update :error inc)
                                      (swap! acc update :messages conj
                                             (str (:message m) " | error: "
                                                  (or (some-> (:actual m) class .getName)
                                                      (ex-message (:actual m))))))
                           nil))]
      (try
        (t/test-vars [v])
        (catch Throwable e
          (swap! acc update :error inc)
          (swap! acc update :messages conj (str "threw: " (ex-message e))))))
    @acc))

(defn- run-mutant
  [{:keys [id file from to why tests]}]
  (let [f (io/file file)
        original (slurp f)
        n (count (find-all original from))
        ns-sym (namespace-of file)]
    (println (str "MUTA " (name id) " start matches=" n " file=" file " why=" why))
    (if (not= 1 n)
      (do (println (str "MUTA " (name id) " BROKEN: the revert text matched " n " times"))
          {:id id :killed? false :broken? true})
      (try
        (spit f (str/replace original from to))
        (reload! ns-sym)
        (let [results (into {}
                            (for [tname tests
                                  :let [v (ns-resolve test-ns tname)
                                        _ (println (str "MUTA " (name id) " test " tname))
                                        r (run-test v)]]
                              [tname r]))
              killed? (boolean (some (fn [r] (pos? (+ (:fail r) (:error r)))) (vals results)))]
          (doseq [[tname r] results]
            (println (str "MUTA " (name id) " " tname " pass=" (:pass r)
                          " fail=" (:fail r) " error=" (:error r)
                          " -> " (if (pos? (+ (:fail r) (:error r))) "FAILS" "PASSES")))
            (doseq [m (take 3 (:messages r))]
              (println (str "MUTA " (name id) " msg " tname ": "
                            (subs (str m) 0 (min 240 (count (str m))))))))
          (println (str "MUTA " (name id) " " (if killed? "KILLED" "SURVIVED")))
          {:id id :killed? killed? :results results})
        (finally
          (spit f original)
          (reload! ns-sym))))))

(deftest every-part-of-the-fix-is-killed-by-its-test
  (require test-ns)
  (let [outcomes (doall (map run-mutant mutants))]
    (println (str "MUTA-SUMMARY total=" (count outcomes)
                  " killed=" (count (filter :killed? outcomes))
                  " survived=" (str/join "," (map (comp name :id) (remove :killed? outcomes)))))
    (flush)
    (is (= [] (filterv #(not (:killed? %)) outcomes))
        (str "mutants that survived or could not be applied: "
             (pr-str (mapv (comp name :id) (remove :killed? outcomes)))))))
