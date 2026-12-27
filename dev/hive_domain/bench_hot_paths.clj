(ns hive-domain.bench-hot-paths
  "Wall-clock samples for the CbC interpreter and proof pipeline."
  (:require [clojure.java.io :as io]
            [hive-domain.core :as domain]
            [hive-domain.deadlock :as deadlock]
            [hive-domain.evidence :as evidence]
            [hive-domain.examples.caixa :as caixa]
            [hive-domain.examples.outbound :as outbound]
            [hive-domain.examples.parcela :as parcela]
            [hive-domain.examples.todo :as todo]
            [hive-domain.fs :as fs]
            [hive-domain.module :as module]
            [hive-domain.mutate :as mutate]
            [hive-domain.proof :as proof]
            [hive-domain.recife-port :as recife-port]
            [hive-domain.stateful :as stateful]
            [hive-domain.transition :as transition]
            [hive-domain.workspace :as workspace])
  (:import [java.lang.management ManagementFactory]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- load-now []
  (let [host (ManagementFactory/getOperatingSystemMXBean)]
    {:load-1m (.getSystemLoadAverage host)
     :processors (.getAvailableProcessors host)}))

(defn- sample [n f]
  (let [load (load-now)
        start (System/nanoTime)
        result (reduce (fn [_ _] (f)) nil (range n))]
    {:ms/op (/ (- (System/nanoTime) start) 1e6 n)
     :load load :result result}))

(defn- measure! [label n warmups reps f]
  (dotimes [_ warmups] (sample n f))
  (let [samples (vec (repeatedly reps #(sample n f)))
        times (sort (map :ms/op samples))]
    (prn {:bench label :ops/sample n :warmups warmups :ms/op (mapv :ms/op samples)
          :median-ms/op (nth times (quot reps 2)) :load (mapv :load samples)
          :result (:result (peek samples))})
    (flush)))

(defn- largest-transition [artifacts]
  (last (sort-by (fn [[_ id declaration]] [(count (:state-domain declaration)) id])
                 (for [[label artifact] artifacts
                       machine (vals (:machines artifact))
                       [id declaration] (:transitions machine)]
                   [label id declaration]))))

(defn- step-bench! [artifacts]
  (let [[label id {:keys [state-domain input-domain] :as declaration}]
        (largest-transition artifacts)
        index (transition/domain-index declaration)
        ;; The last enabled case by domain order, not a miss or an early hit.
        [state input] (first (for [state (rseq (vec state-domain))
                                   input input-domain
                                   :when (transition/step declaration index state input)]
                               [state input]))]
    (when-not state (throw (ex-info "No step for bench" {:transition id})))
    (prn {:step-example label :transition id :domain-size (count state-domain)})
    (measure! :step/scan 1000 4 7 #(boolean (transition/step declaration state input)))
    (measure! :step/indexed 10000 4 7 #(boolean (transition/step declaration index state input)))))

(defn- baseline-compile
  [spec]
  (domain/compile-unchecked (domain/validate! spec)))

(defn- paired! [label n before after]
  (dotimes [_ 2] (sample n before) (sample n after))
  (let [pairs (mapv (fn [i]
                      (if (even? i)
                        [(sample n before) (sample n after)]
                        (let [a (sample n after)] [(sample n before) a])))
                    (range 5))]
    (prn {:paired label :ops/sample n
          :before (mapv first pairs) :after (mapv second pairs)})
    (flush)))

(defn- explore-stateful [machine]
  ;; Same exhaustive graph (including domain exits) that mutants use.
  (let [explore (ns-resolve 'hive-domain.mutate 'explore)]
    (count (:states (explore (stateful/machine machine))))))

(defn- profile! [spec]
  (let [machine (first (vals (:machines (domain/compile-domain spec))))
        vars [#'stateful/machine #'deadlock/dead-end? #'transition/domain-index
              (ns-resolve 'hive-domain.mutate 'explore)
              (ns-resolve 'hive-domain.mutate 'relation-violations)]
        totals (atom {})
        wraps (into {} (for [v vars :let [f @v k (symbol v)]]
                         [v (fn [& args]
                              (let [start (System/nanoTime)
                                    result (apply f args)
                                    elapsed (- (System/nanoTime) start)]
                                (swap! totals update k (fnil (fn [[n t]] [(inc n) (+ t elapsed)]) [0 0]))
                                result))]))]
    (measure! [:outbound :validation] 1 1 3 #(boolean (domain/validate! spec)))
    (let [normalized (domain/validate! spec)]
      (measure! [:outbound :compile-unchecked] 1 1 3
                #(count (:machines (domain/compile-unchecked normalized)))))
    (measure! [:outbound :mutant-profile] 1 0 1
              #(with-redefs-fn wraps (fn [] (count (mutate/unjustified machine)))))
    (prn {:profile-inclusive-ms (update-vals @totals (fn [[n t]] {:calls n :ms (/ t 1e6)}))})))

(defn- workloads! [specs artifacts]
  (step-bench! artifacts)
  (doseq [[label spec] (select-keys specs [:todo :outbound])
          :let [machine (first (vals (get-in artifacts [label :machines])))
                exploration-machine (assoc machine :initial ((:init (stateful/machine machine))))]]
    (measure! [label :compile-domain] 1 2 5 #(count (:machines (domain/compile-domain spec))))
    (measure! [label :reachable] 10 3 7 #(count (:states (deadlock/reachable exploration-machine))))
    (measure! [label :explore] 3 3 7 #(explore-stateful machine))
    (measure! [label :unjustified] 1 2 5 #(count (mutate/unjustified machine)))))

(defn- paired-workloads! [specs]
  (doseq [[label spec] (select-keys specs [:todo :outbound])
          :let [machine (first (vals (:machines (domain/compile-domain spec))))
                mutants #(count (mutate/unjustified machine))]]
    (paired! [label :compile-domain] 1
             #(count (:machines (baseline-compile spec)))
             #(count (:machines (domain/compile-domain spec))))
    (paired! [label :unjustified] 1
             #(with-redefs [deadlock/dead-end-predicate (fn [m _] (partial deadlock/dead-end? m))]
                (mutants))
             mutants)))

(defn- temp-dir []
  (.toFile (Files/createTempDirectory "hive-cbc-bench" (make-array FileAttribute 0))))

(defn- prove! [label spec]
  (let [root (temp-dir)
        label-name (name label)
        dir (io/file root label-name)
        module-ns (symbol (str "bench.generated." label-name))]
    (fs/write-text! (io/file dir "domain-gen.edn")
                    (pr-str {:namespace module-ns :domain-version "0.1.0"}))
    (fs/write-text! (io/file dir "VERSION") "0.1.0\n")
    (fs/write-text! (io/file dir "src-generated" "bench" "generated" (str label-name ".cljc"))
                    (str "(ns " module-ns ")\n(def spec " (pr-str spec) ")\n"))
    (let [[mod] (module/discover root)
          store (io/file (module/output-dir mod) "certificates")
          ports (workspace/ansatz-ports store)]
      (when-not ports (throw (ex-info "Kernel missing; use the test-kernel alias" {})))
      (let [backend (proof/ansatz-backend ports)
            versions (workspace/tool-versions)
            {:keys [file] :as result}
            (workspace/prove-module! mod backend
                                     {:model-check (recife-port/port) :mutants mutate/unjustified}
                                     {:versions versions})
            bundle (evidence/read file)]
        (assoc (select-keys result [:statuses :verdict :audit :equivalent])
               :tools (:tools bundle) :bundle-file (str file))))))

(defn -main [& [mode]]
  (let [specs (array-map :todo (todo/spec) :outbound outbound/spec
                         :caixa (caixa/spec) :parcela (parcela/spec))]
    (prn {:java (System/getProperty "java.version") :max-heap (.maxMemory (Runtime/getRuntime))
          :load (load-now)})
    (cond
      (= mode "workloads") (workloads! specs (update-vals specs domain/compile-domain))
      (= mode "profile") (profile! (:outbound specs))
      (= mode "paired") (paired-workloads! specs)
      (contains? #{"prove-todo" "prove-outbound"} mode)
      (let [label (keyword (subs mode (count "prove-")))]
        (measure! [label :prove-module!] 1 0 1 #(prove! label (get specs label))))
      :else (throw (ex-info "Use workloads, profile, paired, prove-todo, or prove-outbound" {:mode mode})))))
