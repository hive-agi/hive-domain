(ns hive-domain.emit.web.python-edge-test
  "Machines at the edge of what Python can say: names Python or its dataclasses
   read, characters a source file cannot hold, nesting its parser refuses, and
   records, enums and machines with next to nothing in them.

   A test that runs the text is skipped, with one `SKIP:` line, when there is no
   python3 on PATH."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [are deftest is testing]]
            [hive-domain.emit.web.fixtures :as fixtures]
            [hive-domain.emit.web.host :as host]
            [hive-domain.emit.web.python :as python]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private a [:get [:var :state] :a])

(def ^:private counting
  "The parts of a machine that counts `:a` from 0 to 3."
  {:fields [[:a [:int {:min 0 :max 3}]]]
   :initial {:a 0}
   :transitions {:edge/go {:guard [:< a 3] :updates {:a [:+ a 1]}}}})

(defn- spec
  "A machine of the parts given, every transition over one input with no field."
  [{:keys [version types fields initial transitions input-type]
    :or {version "0.1.0" input-type :edge/nothing}}]
  {:domain/id :edge/v1
   :domain/version version
   :types (merge {input-type [:map {:closed true}]
                  :edge/state (into [:map {:closed true}] fields)}
                 types)
   :laws {}
   :machines
   {:edge/m
    {:state :edge/state
     :initial initial
     :transitions
     (into {}
           (map (fn [[id parts]]
                  [id (merge {:id id :state :edge/state :input input-type :input-domain [{}]
                              :guard true :updates {}}
                             parts)]))
           transitions)}}})

(defn- enum-spec
  "A machine over one enum of `members` that steps from the first to the last."
  [members]
  (spec {:types {:edge/kind (into [:enum] members)}
         :fields [[:a :edge/kind]]
         :initial {:a (first members)}
         :transitions {:edge/go {:guard [:= a (first members)] :updates {:a (peek members)}}}}))

(defn- guarded [guard]
  (spec (assoc counting :transitions {:edge/go {:guard guard}})))

(defn- render
  ([spec] (render spec 'demo.edge))
  ([spec module] (python/render (fixtures/lowered spec) :edge/m {:module module})))

(defn- text-of [spec]
  (first (vals (:files (render spec)))))

(defn- emitted
  "What `emit!` answers for `spec` with `module`, its file put in a directory that is gone."
  ([spec] (emitted spec 'demo.edge))
  ([spec module]
   (host/with-directory {}
     #(python/emit! (fixtures/lowered spec) :edge/m {:module module} %))))

(def ^:private python?
  (delay (some? (host/program-path "python3"))))

(defmacro ^:private with-python [& body]
  `(if @python?
     (do ~@body)
     (println "SKIP: no python3 on PATH, a live Python edge test did not run")))

(defn- passes
  ([spec] (passes spec 'demo.edge))
  ([spec module]
   (let [{:keys [status] :as answer} (emitted spec module)]
     (is (= :emitted status) (pr-str (select-keys answer [:reason :step :lines]))))))

;; --- names -------------------------------------------------------------------

(deftest a-name-the-dataclasses-read-is-refused
  (are [space taken parts]
       (= [:web/reserved-name space [taken]]
          ((juxt :reason :space :names) (render (spec (merge counting parts)))))
    :values "hash" {:transitions {:edge/hash {}}}
    :values "super" {:transitions {:edge/super {}}}
    :types "NotImplemented" {:input-type :edge/not-implemented}))

(deftest a-package-that-hides-what-the-text-imports-is-refused
  ;; render cannot know Python's standard library: the gate asks the Python that
  ;; runs the text, and names the package.
  (with-python
    (doseq [module ['enum.edge 'typing.edge 'collections.edge 'dataclasses.edge]]
      (testing module
        (is (= :python/invalid-module (:reason (emitted (spec counting) module))))))
    (passes (spec counting) 'demo.enum)))

(deftest a-name-of-the-text-itself-is-no-trap
  (with-python
    (testing "transitions called like a parameter or a local"
      (passes (spec (assoc counting :transitions
                           (into {} (map #(vector (keyword "edge" %)
                                                  {:guard [:< a 3] :updates {:a [:+ a 1]}}))
                                 ["state" "input" "problem" "refusal" "after" "take" "value"
                                  "transition" "match" "case" "print" "id"])))))
    (testing "fields called like a builtin, a soft keyword or a word of the dataclasses"
      (doseq [field [:type :match :self :cls :hash :tuple :MISSING :name :value]]
        (passes (spec {:fields [[field [:int {:min 0 :max 1}]]]
                       :initial {field 0}
                       :transitions {:edge/go {:guard [:< [:get [:var :state] field] 1]
                                               :updates {field 1}}}}))))
    (testing "members called like an attribute of an enum, or like nothing at all"
      (doseq [members [[:name :value :mro] [:_ignore_ :_missing_ :__init__] [:none :true :false]
                       [:1 :2]]]
        (passes (enum-spec members))))))

;; --- characters ----------------------------------------------------------------

(deftest a-character-a-source-cannot-hold-is-escaped
  (with-python
    (doseq [code [0 7 11 13 27 127 0x85 0x2028]
            :let [text (str "a" (char code) "b")]]
      (testing code
        (passes (enum-spec [(keyword text) :c]))
        (passes (spec (assoc counting :version text)))))
    (passes (spec (assoc counting :version "\"\"\" \\ \\")))))

;; --- expressions ---------------------------------------------------------------

(deftest a-boolean-is-not-compared-with-a-literal
  (let [b [:get [:var :state] :b]
        flags (spec {:fields [[:b :boolean]]
                     :initial {:b false}
                     :transitions {:edge/on {:guard [:= b false] :updates {:b [:not= b true]}}
                                   :edge/off {:guard [:= true b] :updates {:b [:= false b]}}}})]
    (is (nil? (re-find #"(==|!=) (True|False)|(True|False) (==|!=)" (text-of flags))))
    (with-python (passes flags))))

(deftest an-expression-python-cannot-parse-is-refused-by-name
  (let [sum (fn [n] (guarded [:<= 0 (into [:+] (repeat n a))]))]
    (is (= {:status :unsupported :reason :python/nested-too-deep :emitter :python/core
            :machine :edge/m :depth 201 :limit 200}
           (render (sum 201))))
    (with-python (passes (sum 200)))
    (testing "an update stands inside one call more"
      (let [choice (fn [n] (spec (assoc counting :transitions
                                        {:edge/go {:updates {:a (reduce (fn [other k]
                                                                          [:if [:= a (mod k 4)] 1 other])
                                                                        a (range n))}}})))]
        (is (= :python/nested-too-deep (:reason (render (choice 200)))))
        (with-python (passes (choice 199)))))))

;; --- next to nothing -------------------------------------------------------------

(deftest a-machine-of-next-to-nothing-runs
  (with-python
    (testing "a state with no field" (passes (spec {:initial {} :transitions {:edge/go {}}})))
    (testing "no transition" (passes (spec (dissoc counting :transitions))))
    (testing "one member" (passes (enum-spec [:only])))
    (testing "one transition and no invariant" (passes (spec counting)))))

;; --- what the text says ------------------------------------------------------------

(deftest the-limits-of-an-integer-are-said-at-its-class
  (is (str/includes? (text-of (spec (assoc counting
                                             :fields (conj (:fields counting)
                                                           [:last-b [:int {:min -2 :max 9}]])
                                             :initial {:a 0 :last-b -2})))
                     "\"\"\"The record edge/state: a from 0 to 3, last_b from -2 to 9.\"\"\"")))

(defn- with-program
  "Call `f` where `python3` is a shell script that prints `line`."
  [line f]
  (host/with-directory {"python3" (str "#!/bin/sh\necho '" line "'\n")}
    (fn [dir]
      (let [program (io/file dir "python3")]
        (.setExecutable program true)
        (binding [host/*programs* {"python3" (str program)}] (f))))))

(deftest a-python-too-old-for-the-text-is-no-gate
  (is (= {:status :unsupported :reason :python/gate-unavailable :emitter :python/core
          :program "python3" :version "3.8.20" :needs "3.10"}
         (with-program "{\"step\": \"version\", \"version\": \"3.8.20\"}"
           #(emitted (spec counting))))))
