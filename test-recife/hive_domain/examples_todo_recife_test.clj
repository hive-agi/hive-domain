(ns hive-domain.examples-todo-recife-test
  "The todo machine model-checked through the recife lowering and hive-recife.
   Run from a warm :test:recife-test REPL started after `mkdir -p classes`.
   The over-limit twin declares no state domain, so its domain is the whole
   todo state type (4096 values) the compiler derives. The emitter writes each
   domain once, in chunks of at most `emit/chunk-nodes` nodes, so that
   namespace compiles and TLC checks it."
  (:require [clojure.test :refer [deftest is]]
            [hive-domain.core :as domain]
            [hive-domain.emit.recife :as emit]
            [hive-domain.examples.todo :as todo]
            [hive-domain.fs :as fs]
            [hive-domain.module :as module]
            [hive-domain.transition :as transition]
            [hive-recife.core :as recife]
            [recife.core :as r]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private machine-id :todo/list)

(defn- reachable-states
  "Every state reachable from the initial state of `spec`'s machine."
  [spec]
  (let [{:keys [transitions]} (get-in (domain/compile-domain spec) [:machines machine-id])
        initial (get-in spec [:machines machine-id :initial])
        successors (fn [state]
                     (for [[_ step] transitions
                           input (:input-domain step)
                           :let [after (transition/step step state input)]
                           :when after]
                       after))]
    (loop [seen #{initial} frontier [initial]]
      (if (empty? frontier)
        seen
        (let [fresh (distinct (remove seen (mapcat successors frontier)))]
          (recur (into seen fresh) (vec fresh)))))))

(defn- emit-and-load! [fixture spec]
  (let [source-ns (symbol (str "hive-domain.recife-fixtures." (name fixture)))
        module {:name (name fixture)
                :dir (java.io.File. "classes")
                :config {:namespace source-ns :output-dir "."}}]
    (fs/write-text! (module/spec-file module)
                    (str (pr-str (list 'ns source-ns)) "\n"
                         (pr-str (list 'def 'spec spec)) "\n"))
    (let [[{:keys [namespace]}] (emit/emit! module)]
      (require namespace :reload)
      ((ns-resolve namespace 'model-spec)))))

(defn- check-safety! [model]
  ;; Every todo removed with all ids used is a terminal state, so deadlock is
  ;; not checked here; safety only.
  (recife/check! model (fn [{:keys [init-state components]}]
                         (r/run-model init-state (set components)
                                      {:run-local true :workers 1 :no-deadlock true}))))

(deftest ^:integration tlc-agrees-with-the-explorer-on-the-correct-machine
  (let [spec (todo/spec)
        result (check-safety! (emit-and-load! :todo-correct spec))]
    (is (= :ok (:status result)) (pr-str (dissoc result :details)))
    (is (= 28 (count (reachable-states spec)) (get-in result [:details :distinct-states])))))

(deftest ^:integration tlc-finds-the-over-limit-trace
  ;; The twin as declared: no :state-domain, so the derived 4096-value state
  ;; type is the domain every transition carries.
  (let [spec (todo/twin-spec :over-limit)
        {:keys [status details]} (check-safety! (emit-and-load! :todo-over-limit spec))
        trace (mapv #(select-keys (:hive-domain/state %) [:slot-1 :slot-2 :slot-3 :live])
                    (get-in details [:counterexample :states]))]
    (is (= :fail status))
    (is (= :safety (get-in details [:counterexample :violation-type])))
    (is (= [{:slot-1 :free :slot-2 :free :slot-3 :free :live 0}
            {:slot-1 :open :slot-2 :free :slot-3 :free :live 1}
            {:slot-1 :open :slot-2 :open :slot-3 :free :live 2}
            {:slot-1 :open :slot-2 :open :slot-3 :open :live 3}]
           trace)
        "add-1, add-2, add-3: the third add goes over the limit")))

(defn- aot-compile!
  "AOT-compiles `namespace` into a fresh temporary directory, as recife does
   before a TLC run. Returns the number of class files written."
  [namespace]
  (let [out (.toFile (java.nio.file.Files/createTempDirectory
                      "hive-domain-aot" (make-array java.nio.file.attribute.FileAttribute 0)))]
    (binding [*compile-path* (str out)]
      (compile namespace))
    (count (filter #(.isFile ^java.io.File %) (file-seq out)))))

(deftest ^:integration the-whole-state-type-compiles-and-checks
  ;; The correct machine with its declared 28-state domain dropped, so every
  ;; transition carries the whole todo state type (4096 values): the domain
  ;; the old one-literal rendering could not compile.
  (let [spec (update-in (todo/spec) [:machines machine-id] dissoc :state-domain)
        plan (get-in (domain/compile-domain spec) [:machines machine-id :recife :plan])
        model (emit-and-load! :todo-whole-type spec)
        namespace 'hive-domain.recife-fixtures.todo-whole-type.model.list
        result (check-safety! model)]
    (is (= 4096 (count (:state-domain (val (first (:transitions plan)))))))
    (is (pos? (aot-compile! namespace)))
    (is (= (:transitions plan) @(ns-resolve namespace 'transitions)))
    (is (= :ok (:status result)) (pr-str (dissoc result :details)))
    (is (= 28 (get-in result [:details :distinct-states])))))
