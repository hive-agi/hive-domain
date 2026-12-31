(ns hive-domain.evidence-ownership-mutants
  "Mutation check for the rules of what counts as a proof: whose certificate it
   is, the joint retry, and the ranking proof of a temporal law.

   Each mutant reverts ONE rule in its source files, reloads their namespaces,
   runs the tests that must catch it, prints the outcome, and restores the
   sources and the namespaces. The deftest passes only when every mutant is
   killed by one of its matching tests.

   Not part of any gate (it rewrites source files while it runs). Run it by
   hand on the offload cluster, naming the dev dir and this namespace:
     clojure -J-Xmx1400m -J-Dhive.kg.backend=datascript \\
       -J-Dhive.domain.kernel=required -M:test:test-tla:test-kernel \\
       -d dev -n hive-domain.evidence-ownership-mutants"
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is]]
            [clojure.test :as t]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private test-ns 'hive-domain.evidence-ownership-test)

(def ^:private mutants
  "Each reverts one rule by `:edits`, `[file from to]`. A rule that two places
   hold is reverted in both. A test without a namespace is one of `test-ns`."
  (let [core "src/hive_domain/core.cljc"
        proof "src/hive_domain/proof.clj"
        evidence "src/hive_domain/evidence.clj"
        ownership "src/hive_domain/evidence/ownership.clj"
        joint "src/hive_domain/evidence/joint.clj"
        ranking "src/hive_domain/lower/liveness.cljc"
        owned "  (and (= law-id (:certificate entry))\n       (not (oid/generated? law-id))\n       (contains? (:certificates bundle) law-id)))"
        rows "  (let [declared (declared-rows spec)\n        recorded (recorded-rows bundle)]\n    (for [path (sort-by pr-str (into (set (keys declared)) (keys recorded)))\n          :let [claim (when (contains? recorded path) (get recorded path))\n                support (when (contains? declared path) (get declared path))]\n          :when (or (not= (contains? recorded path) (contains? declared path))\n                    (not= claim support))]\n      {:path path :claimed claim :supported support})))"]
    [{:id :law-errors-in-check
      :edits [[core "          (into (oid/law-errors domain))\n" ""]]
      :why "check no longer refuses a law id in the generated space"
      :tests '[a-law-under-the-id-of-an-obligation-is-refused
               a-reserved-law-id-is-refused-that-collides-with-nothing]}

     {:id :duplicate-against-every-law
      :edits [[proof "    (oid/distinct-index laws generated)\n" ""]]
      :why "a proof run no longer sees a law without an obligation colliding with a generated id"
      :tests '[a-law-under-the-id-of-an-obligation-is-refused]}

     {:id :owned-any-slot
      :edits [[ownership owned "  (and (not (oid/generated? law-id))\n       (contains? (:certificates bundle) (:certificate entry))))"]
              [ownership "(or (nil? certificate) (= law certificate))" "true"]]
      :why "a law row may name any certificate of the bundle"
      :tests '[no-law-row-borrows-a-certificate]}

     {:id :owned-generated-slot
      :edits [[ownership owned "  (and (= law-id (:certificate entry))\n       (contains? (:certificates bundle) law-id)))"]
              [ownership "  (and (not (oid/generated? law-id))\n       (cond\n" "  (and true\n       (cond\n"]]
      :why "a law under the id of a generated obligation owns that obligation's slot"
      :tests '[a-law-row-under-the-id-of-an-obligation-owns-nothing]}

     {:id :statement-of-the-law
      :edits [[ownership "(proof/states-obligation?\n               (law-obligation spec premises id law)\n               (get-in bundle [:certificates id]))" "true"]]
      :why "given the spec, a copied certificate in the law's own slot is believed"
      :tests '[no-law-row-borrows-a-certificate a-vacuous-law-is-not-proven-by-its-own-theorem]}

     {:id :rows-of-the-spec
      :edits [[ownership rows "  [])"]]
      :why "a bundle may have other rows than its spec, or miss one, or relabel one"
      :tests '[a-bundle-has-the-rows-of-its-spec-and-no-other
               the-rows-of-a-bundle-are-exactly-the-rows-of-its-spec]}

     {:id :absent-row-is-the-keyword-missing
      :edits [[ownership rows "  (let [declared (declared-rows spec)\n        recorded (recorded-rows bundle)]\n    (for [path (sort-by pr-str (into (set (keys declared)) (keys recorded)))\n          :let [claimed (get recorded path :missing)\n                supported (get declared path :missing)]\n          :when (not= claimed supported)]\n      {:path path :claimed claimed :supported supported})))"]]
      :why "absence is a keyword a row's kind may carry"
      :tests '[a-row-of-kind-missing-is-not-an-absent-row
               the-rows-of-a-bundle-are-exactly-the-rows-of-its-spec]}

     {:id :kindless-row-counts-as-not-liveness
      :edits [[evidence "(and (some? kind)\n                     (ownership/row-valid?" "(and (ownership/row-valid?"]]
      :why "a row without a kind is read as no liveness row"
      :tests '[a-row-without-a-kind-is-never-proven]}

     {:id :invariant-owns-its-obligations
      :edits [[joint "                   (every? #(oid/owned-by? % :inductive machine-id invariant-id) obligations)\n" ""]
              [ownership "(every? #(oid/owned-by? % :inductive machine law) obligations)" "true"]]
      :why "a machine invariant row counts the obligations of another invariant"
      :tests '[a-machine-row-owns-the-obligations-it-lists
               a-machine-row-names-only-obligations-of-its-own-machine]}

     {:id :result-under-its-own-id
      :edits [[proof "       (= id (:law declared) (:law result))\n       (contains? #{nil id} (:law-id certificate))\n" ""]]
      :why "a proof result is read under a row it does not name"
      :tests '[a-result-of-another-subject-stamps-no-law
               a-foreign-result-takes-no-machine-obligation-slot]}

     {:id :retried-proof-is-foreign
      :edits [[proof "(remove #{:assumes} inductive-keys)" "inductive-keys"]]
      :why "a step proven again from fewer invariants is not the invariant's own"
      :tests '[hive-domain.joint-induction-test/a-bundle-proven-again-is-held-to-the-hypotheses-it-records]}

     {:id :retry-takes-ranking-results
      :edits [["src/hive_domain/joint_retry.cljc" "(filter (comp :invariant val) results)"
               "(filter (comp :machine val) results)"]]
      :why "the retry reads ranking results as those of an invariant without a name"
      :tests '[hive-domain.liveness-refusal-test/the-retry-says-nothing-of-a-ranking-obligation]}

     {:id :vacuous-response
      :edits [["src/hive_domain/premise.cljc" "(or (:invariant %) (:liveness %))" "(:invariant %)"]]
      :why "a temporal law whose premise never holds keeps its ranking obligations"
      :tests '[hive-domain.liveness-refusal-test/a-response-to-what-never-happens-is-not-proven]}

     {:id :fairness-not-named
      :edits [[evidence "(ownership/names-fairness? bundle law machine entry)" "true"]]
      :why "a temporal row is proven without naming a fairness"
      :tests '[hive-domain.liveness-refusal-test/a-proven-temporal-law-names-the-fairness-it-assumes]}

     {:id :any-fairness-named
      :edits [[ownership "         (= (:assumes-fairness entry) (assumed-fairness spec manifest law-id machine-id))\n" ""]]
      :why "given the spec, a temporal row may name another fairness"
      :tests '[hive-domain.liveness-refusal-test/a-proven-temporal-law-names-the-fairness-it-assumes]}

     {:id :ranking-statement-believed
      :edits [[ownership "        ctx (assoc ctx :law-id law-id)]" "        ctx ctx]"]]
      :why "given the spec, a ranking certificate is not compared with its theorem"
      :tests '[hive-domain.liveness-refusal-test/a-ranking-certificate-counts-for-its-own-row-alone]}

     {:id :absent-guard-is-enabled
      :edits [[ranking "(declared/guard declaration false)" "(declared/guard declaration true)"]]
      :why "a transition without a guard counts as always enabled"
      :tests '[hive-domain.liveness-refusal-test/a-transition-without-a-guard-is-never-a-witness]}

     {:id :variant-need-not-fall
      :edits [[ranking "(if strict? :< :<=)" ":<="]]
      :why "a helpful move may leave the variant as it is"
      :tests '[hive-domain.liveness-refusal-test/the-kernel-refuses-a-wrong-ranking-variant]}

     {:id :variant-without-a-bound
      :edits [[ranking "[:>= v 0]" "[:>= v v]"]]
      :why "the variant may fall below zero"
      :tests '[hive-domain.liveness-refusal-test/the-kernel-refuses-a-wrong-ranking-variant]}

     {:id :pending-may-be-left
      :edits [[ranking "(if (true? p) decrease [:and (prime p) decrease])" "decrease"]]
      :why "a move may leave the premise without reaching the goal"
      :tests '[hive-domain.liveness-ownership-test/leaving-p-without-reaching-q-cannot-prove-response]}]))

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

(defn- mutated
  "`texts` (file -> source) with every edit applied, or nil when the text an
   edit replaces is not there exactly once."
  [texts edits]
  (reduce (fn [found [file from to]]
            (if (= 1 (count (find-all (get found file) from)))
              (update found file str/replace from to)
              (reduced nil)))
          texts edits))

(defn- test-var
  "The var of test `sym`, one of `test-ns` when it has no namespace."
  [sym]
  (requiring-resolve (if (namespace sym) sym (symbol (name test-ns) (name sym)))))

(defn- write-all!
  "Write `texts` (file -> source) and reload their namespaces."
  [texts]
  (doseq [[file text] texts] (spit file text))
  (doseq [file (keys texts)] (reload! (namespace-of file))))

(defn- run-mutant
  [{:keys [id edits why tests]}]
  (let [originals (into {} (map (fn [[file]] [file (slurp file)])) edits)
        say (fn [& words] (println (str "MUTA " (name id) " " (str/join " " words))))
        broken? #(pos? (+ (:fail %) (:error %)))]
    (say "why:" why)
    (if-let [texts (mutated originals edits)]
      (try
        (write-all! texts)
        (let [results (into {} (map (fn [sym] [sym (run-test (test-var sym))])) tests)
              killed? (boolean (some broken? (vals results)))]
          (doseq [[sym {:keys [pass fail error messages] :as result}] results]
            (say sym "pass" pass "fail" fail "error" error (if (broken? result) "FAILS" "PASSES"))
            (doseq [m (take 3 messages)] (say "msg" (subs m 0 (min 240 (count m))))))
          (say (if killed? "KILLED" "SURVIVED"))
          {:id id :killed? killed?})
        (finally (write-all! originals)))
      (do (say "BROKEN: a text to replace is not there exactly once")
          {:id id :killed? false}))))

(deftest every-part-of-the-fix-is-killed-by-its-test
  (let [unchanged (into {} (map (fn [sym] [sym (run-test (test-var sym))]))
                        (distinct (mapcat :tests mutants)))
        outcomes (mapv run-mutant mutants)
        survived (mapv (comp name :id) (remove :killed? outcomes))]
    (println (str "MUTA-SUMMARY total=" (count outcomes)
                  " killed=" (count (filter :killed? outcomes))
                  " survived=" (str/join "," survived)))
    (flush)
    (is (= {} (into {} (remove (fn [[_ {:keys [pass fail error]}]]
                                 (and (pos? pass) (zero? (+ fail error)))))
                    unchanged))
        "every matching test passes on the unchanged sources")
    (is (= [] survived) "mutants that survived or could not be applied")))
