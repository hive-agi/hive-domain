;; Where the time of a mutant run goes. See README.md beside this file.
(ns profile
  (:require [clojure.pprint :as pprint]
            [clojure.string :as str]
            [hive-domain.case-export :as export]
            [hive-domain.check-machine]
            [hive-domain.core :as domain]
            [hive-domain.deadlock]
            [hive-domain.mutant-speed-fixture :as fixture]
            [hive-domain.mutate]
            [hive-domain.premise]
            [hive-domain.state-domain]
            [hive-domain.stateful]
            [clojure.walk :as walk]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def timed-vars
  '[hive-domain.core/structural-errors hive-domain.core/machine-errors
    hive-domain.core/machine-dead-ends hive-domain.core/compile-sections
    hive-domain.check-machine/report hive-domain.premise/report
    hive-domain.state-domain/finite-domain
    hive-domain.stateful/machine
    hive-domain.mutate/guard-mutants hive-domain.mutate/explore
    hive-domain.mutate/invariant-violations hive-domain.mutate/dead-ends
    hive-domain.mutate/relation-violations])

(def metrics (atom {}))
(def frames (volatile! ()))

(defn- timed
  "`f`, adding each call and its time without nested timed calls to `metrics`."
  [label f]
  (fn [& args]
    (let [start (System/nanoTime)
          nested (volatile! 0)]
      (vswap! frames conj nested)
      (try
        (apply f args)
        (finally
          (vswap! frames rest)
          (let [elapsed (- (System/nanoTime) start)]
            (when-let [parent (first @frames)] (vswap! parent + elapsed))
            (swap! metrics update label
                   (fn [[calls nanos]]
                     [(inc (or calls 0)) (+ (or nanos 0) (- elapsed @nested))]))))))))

(defn- own-frames [^Thread thread]
  (into [] (comp (map #(.getClassName ^StackTraceElement %))
                 (filter #(str/starts-with? % "hive_domain."))
                 (map #(str/join "/" (take 2 (str/split (clojure.lang.Compiler/demunge %) #"/"))))
                 (distinct))
        (.getStackTrace thread)))

(defn- sampled
  "`[result samples]` of `f` run on this thread, its stack read every 5 ms."
  [f]
  (let [thread (Thread/currentThread)
        running (atom true)
        samples (atom [])
        sampler (doto (Thread. #(while @running
                                  (swap! samples conj (own-frames thread))
                                  (Thread/sleep 5)))
                  (.setDaemon true)
                  .start)
        result (f)]
    (reset! running false)
    (.join sampler)
    [result @samples]))

(defn- shares [samples]
  (->> (frequencies (mapcat identity samples))
       (sort-by (comp - val))
       (take 22)
       (mapv (fn [[label n]] [label (format "%.1f%%" (/ (* 100.0 n) (max 1 (count samples))))]))))

(defn- plain
  "`artifact` with every leaf that is no EDN value (a function, a schema
   object) replaced by its kind: such a leaf hashes by identity."
  [artifact]
  (walk/postwalk (fn [x]
                   (cond
                     (fn? x) :fn
                     (or (nil? x) (coll? x) (keyword? x) (symbol? x) (string? x)
                         (number? x) (boolean? x) (char? x)) x
                     :else (.getName (class x))))
                 artifact))

(defn- stage [label f]
  (reset! metrics {})
  (let [start (System/nanoTime)
        [result samples] (sampled f)
        seconds (/ (- (System/nanoTime) start) 1e9)]
    (println (format "== %s: %.2f s" label seconds))
    (doseq [[k [calls nanos]] (sort-by (comp - second val) @metrics)]
      (println (format "   %-45s %6d calls %8.2f s" k calls (/ nanos 1e9))))
    (println "   on the stack:" (shares samples))
    (flush)
    result))

(doseq [target timed-vars]
  (if-let [v (find-var target)]
    (alter-var-root v #(timed target %))
    (println "not in this version:" target)))

(let [spec (stage "build the spec" fixture/spec)
      _ (stage "check, first" #(domain/check spec))
      _ (stage "check, second" #(domain/check spec))
      compiled (stage "compile-domain" #(domain/compile-domain spec))
      machines (stage "judge every mutated machine" #(fixture/machine-verdicts compiled))
      specs (stage "check the spec again per mutant of :caixa/machine"
                   #(fixture/spec-verdicts spec :caixa/machine))
      exports (stage "export the cases of every machine"
                     #(mapv (fn [id] (export/export-cases compiled id))
                            (sort (keys (:machines compiled)))))
      verdicts {:machines machines :specs specs}]
  (doseq [[id {:keys [dropped negated]}] machines]
    (println id "domain" (count (get-in compiled [:machines id :state-domain]))
             "drops" (count dropped) "killed" (count (filter :killed? dropped))
             "negations" (:mutants negated)
             "states per mutant" (sort (map :states dropped))))
  (println "spec mutants" (count specs) "killed" (count (filter :killed? specs)))
  (println "cases" (mapv (comp count :cases) exports) :exports-hash (hash exports))
  (println :compiled-hash (hash (plain compiled)))
  (when-let [file (System/getenv "MUTANT_COMPILED")]
    (spit file (with-out-str (pprint/pprint (plain compiled)))))
  (println :verdicts-hash (hash verdicts))
  (when-let [file (System/getenv "MUTANT_VERDICTS")]
    (spit file (with-out-str (pprint/pprint verdicts))))
  (shutdown-agents))
