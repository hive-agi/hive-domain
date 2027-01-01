(ns cwn-mutants
  "Probe: apply each mutant that once survived the tests
   to hive-domain.refine.lower with alter-var-root,
   run hive-domain.refine-lower-test, restore the var, and print the failures.
   Run: hive-clj -J-Xmx2g -M:dev:test -i dev/cwn_mutants.clj (main-opts of
   :test are not used with -i)."
  (:require [clojure.string :as str]
            [clojure.test :as t]
            [hive-domain.examples.refine :as refine]
            [hive-domain.expr :as expr]
            [hive-domain.refine.lower :as lower]
            [hive-domain.refine-lower-test]))

(defn- private [s] (ns-resolve 'hive-domain.refine.lower s))

(def read-form (private 'read-form))
(def effect-bindings (private 'effect-bindings))
(def compared-literals (private 'compared-literals))
(def status-of (private 'status-of))
(def rank @(private 'rank))

(defn- m7-call-form
  "Effect writes applied in sequence: each reads the state the earlier ones left."
  [{:keys [contracts impls] :as env} state [_ op args _ target]]
  (let [contract (get contracts op)
        after (reduce (fn [acc [x e]]
                        (let [g (gensym "seqw")]
                          (list 'let [g acc] (list 'assoc g x (read-form env g e)))))
                      state (effect-bindings contract args))]
    (if target
      (let [result (gensym "result")]
        (list 'let [result (list* (get impls op)
                                  (map (fn [p] (read-form env state (get args p))) (:params contract)))]
              (list 'assoc after target result)))
      after)))

(defn- m12-domain-problems
  "domain-problems that ignores the literals of called contracts."
  [triple conditions _contracts values least]
  (concat
   (for [x (sort (disj (into (refine/variables triple)
                             (mapcat (comp expr/variables-in :expression))
                             conditions)
                       refine/ret-var))
         :let [n (count (values x))]
         :when (< n least)]
     {:variable x :problem (if (zero? n) :no-values :too-few-values) :count n :least least})
   (for [[x k] (compared-literals [triple (map :expression conditions)])
         :when (and (not= refine/ret-var x) (not (contains? (set (values x)) k)))]
     {:variable x :problem :literal-out-of-domain :literal k})))

(defn- m17-below-stamp!
  "below-stamp! that checks only the rules' conditions, not the effect ones."
  [triple bundle level opts]
  (when-let [{:keys [id]} (first (filter (fn [c] (< (get rank (status-of bundle c) -1)
                                                    (get rank level -1)))
                                         (refine/side-conditions triple opts)))]
    (throw (ex-info "below" {:error :x :reason :refine-lower/obligation-below-stamp
                             :obligation id :stamp (status-of bundle {:id id})
                             :required level}))))

(def mutants
  [[:M7 (private 'call-form) m7-call-form]
   [:M12 (private 'domain-problems) m12-domain-problems]
   [:M14 #'lower/rule-table-hash (constantly (str "sha256:" (apply str (repeat 64 "0"))))]
   [:M16 (private 'effect-reads) (constantly #{})]
   [:M17 (private 'below-stamp!) m17-below-stamp!]
   [:N3-any-map (private 'rules-basis)
    (fn [rules-proof custom-rules & _]
      (if (and (nil? custom-rules) (map? (:certificate rules-proof))
               (= (lower/rule-table-hash) (:rule-table-hash rules-proof)))
        :proof :evidence))]
   [:N3-no-bytes (private 'rules-basis)
    (fn [rules-proof custom-rules & _]
      (if (and (nil? custom-rules) (= lower/rules-certificate (:certificate rules-proof))
               (= (lower/rule-table-hash) (:rule-table-hash rules-proof)))
        :proof :evidence))]
   [:N2-no-trust (private 'contract-evidence) (constantly {:evidence "contract checked"})]
   [:N4-old-id (private 'op-condition-id)
    (fn [op] (keyword "refine" (str "op." (str/replace (subs (str op) 1) "/" ".") ".effect")))]])

(defn- run-once []
  (let [out (java.io.StringWriter.)
        summary (binding [t/*test-out* out] (t/run-tests 'hive-domain.refine-lower-test))]
    [(select-keys summary [:test :fail :error])
     (->> (str out) str/split-lines
          (filter #(or (str/starts-with? % "FAIL in") (str/starts-with? % "ERROR in")))
          distinct vec)]))

(println :baseline (run-once))
(doseq [[id v mutant] mutants]
  (let [original @v]
    (alter-var-root v (constantly mutant))
    (try (println id :mutated (run-once))
         (finally (alter-var-root v (constantly original))))
    (println id :restored (first (run-once)))))
(shutdown-agents)
