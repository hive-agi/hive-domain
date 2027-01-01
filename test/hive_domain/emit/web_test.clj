(ns hive-domain.emit.web-test
  "How a language is found, and what the entry does with whatever one answers. The
   emitter here is a toy: the texts of the real ones have tests of their own."
  (:require [clojure.java.io :as io]
            [clojure.test :refer [are deftest is testing]]
            [hive-domain.emit.go-fixtures :as go-fixtures]
            [hive-domain.emit.web :as web]
            [hive-domain.emit.web.cljc :as cljc]
            [hive-domain.emit.web.fixtures :as fixtures]
            [hive-domain.emit.web.host :as host]
            [hive-domain.emit.web.port :as port])
  (:import [java.net URL URLClassLoader]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private in-temp-dir (partial host/with-directory {}))

(defn- files-in [dir]
  (into (sorted-set)
        (comp (filter #(.isFile %)) (map #(str (.relativize (.toPath dir) (.toPath %)))))
        (file-seq dir)))

(defn- toy
  "An emitter of two files whose gate is `gate`, a function of what it is given."
  [gate]
  (reify port/ICoreEmitter
    (emitter-id [_] :toy/core)
    (target [_] fixtures/text-target)
    (described [_ {:keys [module] :as options}]
      (when-not module (port/refuse! :toy/core :toy/no-module {}))
      (select-keys options [:module]))
    (texts [_ plan claims options]
      {:code (pr-str [(:module options) (:machine plan) (mapv :id (:transitions plan))])
       :claims (pr-str (sort (keys claims)))
       :unwritten "seen by the gate alone"})
    (files [_ texts {:keys [module]}]
      {(str module "/b.toy") (:code texts) (str module "/a.toy") (:claims texts)})
    (gate! [_ built] (gate built))))

(def ^:private accepting (toy (constantly {:cases 0 :checks 0})))

(def ^:private options {:module "toy" :refusals go-fixtures/counter-refusals})

(def not-an-emitter "A var an index of these tests names." {:emitter-id :toy/core})

;; --- which language ----------------------------------------------------------

(defn- with-indexes
  "Call `f` where one more classpath entry for each of `indexes` names emitters."
  [indexes f]
  (in-temp-dir
   (fn [dir]
     (let [thread (Thread/currentThread)
           before (.getContextClassLoader thread)
           roots (map-indexed (fn [n index]
                                (let [file (io/file dir (str n) web/index-resource)]
                                  (io/make-parents file)
                                  (spit file (pr-str index))
                                  (io/as-url (io/file dir (str n)))))
                              indexes)]
       (with-open [loader (URLClassLoader. (into-array URL (doall roots)) before)]
         (try (.setContextClassLoader thread loader)
              (f)
              (finally (.setContextClassLoader thread before))))))))

(deftest a-jar-brings-its-language
  (is (= 'hive-domain.emit.web.cljc/emitter (:cljc (web/installed))))
  (with-indexes [{:toy `not-an-emitter}]
    #(is (= `not-an-emitter (:toy (web/installed)))))
  (is (not (contains? (web/installed) :toy))))

(deftest a-language-is-a-keyword-or-an-emitter
  (is (identical? cljc/emitter (web/emitter :cljc)))
  (is (identical? accepting (web/emitter accepting))))

(defn- asked [language]
  (web/render language (go-fixtures/counter) :counter/m options))

(deftest a-language-that-cannot-be-had-is-refused-by-name
  (testing "no jar brings it"
    (is (= {:status :unsupported :reason :web/unknown-language :language :cobol
            :known (vec (keys (web/installed)))}
           (asked :cobol))))
  (testing "two jars bring it, and not the same"
    (with-indexes [{:cljc 'other.lib/emitter}]
      #(is (= {:reason :web/language-held-twice :language :cljc
               :holders #{'other.lib/emitter 'hive-domain.emit.web.cljc/emitter}}
              (update (select-keys (asked :cljc) [:reason :language :holders]) :holders set)))))
  (testing "one jar on the classpath twice is one holder"
    (with-indexes [{:cljc 'hive-domain.emit.web.cljc/emitter}]
      #(is (identical? cljc/emitter (web/emitter :cljc)))))
  (testing "what it names is something else"
    (with-indexes [{:toy `not-an-emitter :gone `no-such-var}]
      #(are [language holder] (= {:reason :web/not-an-emitter :language language :holder holder}
                                 (select-keys (asked language) [:reason :language :holder]))
         :toy `not-an-emitter
         :gone `no-such-var))))

;; --- one machine -------------------------------------------------------------

(deftest the-keyword-and-the-namespace-of-a-language-answer-the-same
  (let [options {:namespace 'demo.counter :refusals go-fixtures/counter-refusals}]
    (is (= (cljc/render (go-fixtures/counter) :counter/m options)
           (web/render :cljc (go-fixtures/counter) :counter/m options)))))

(deftest a-rendered-core-is-data
  (let [{:keys [export-header] :as answer} (asked accepting)]
    (is (= {:status :rendered :emitter :toy/core :machine :counter/m :module "toy"
            :files {"toy/a.toy" "(:header :plan-hash)"
                    "toy/b.toy" (pr-str ["toy" :counter/m [:counter/bump :counter/close]])}}
           (dissoc answer :export-header)))
    (is (= [18 true] ((juxt :count :exhaustive?) export-header)))))

(deftest every-file-is-written-after-the-gate
  (in-temp-dir
   (fn [dir]
     (let [given (atom nil)
           gate (fn [built]
                  (reset! given (assoc built :there (files-in dir)))
                  {:cases 18 :checks 40})
           answer (web/emit! (toy gate) (go-fixtures/counter) :counter/m
                             (assoc options :dir dir))]
       (is (= {:status :emitted :gate {:cases 18 :checks 40} :files nil}
              (merge {:files nil} (select-keys answer [:status :gate :files]))))
       (is (= #{:compiled :plan :export :options :texts :there} (set (keys @given))))
       (is (= #{:code :claims :unwritten} (set (keys (:texts @given)))))
       (is (= #{} (:there @given)))
       (is (= #{"toy/a.toy" "toy/b.toy"} (files-in dir)))
       (is (= ["(:header :plan-hash)" (get-in @given [:texts :code])]
              (map slurp (:written answer))))))))

(deftest a-refusal-is-data-and-writes-nothing
  (in-temp-dir
   (fn [dir]
     (are [expected emitter machine-id options]
          (let [answer (web/emit! emitter (go-fixtures/counter) machine-id
                                  (merge {:dir dir} options))]
            (and (= expected (select-keys answer (keys expected)))
                 (= :unsupported (:status answer))
                 (not (contains? answer :written))
                 (= #{} (files-in dir))))
       {:reason :toy/gate-refused :emitter :toy/core :step :replay}
       (toy (fn [_] (port/refuse! :toy/core :toy/gate-refused {:step :replay}))) :counter/m options
       ;; the options are looked at before the machine
       {:reason :toy/no-module :emitter :toy/core} accepting :counter/nope {}
       {:reason :web/no-directory :emitter :toy/core :machine :counter/m}
       accepting :counter/m (assoc options :dir nil)
       {:reason :web/unknown-machine} accepting :counter/nope options
       {:reason :toy/export-not-exhaustive :emitter :toy/core :machine :counter/m :cases 3}
       accepting :counter/m (assoc options :limit 1)))))

(deftest a-refusal-before-the-language-is-asked-still-names-the-emitter
  (let [answer (web/emit! :cljc (go-fixtures/counter) :counter/m
                          {:namespace 'demo.counter :dir nil})]
    (is (= {:status :unsupported :reason :web/no-directory :emitter :cljc/core
            :machine :counter/m}
           answer))))

(deftest a-fault-in-an-emitter-is-not-a-refusal
  (are [fault] (thrown-with-msg? Exception (re-pattern "broken")
                                 (web/emit! (toy (fn [_] (throw fault))) (go-fixtures/counter)
                                            :counter/m (assoc options :dir "target/never")))
    (ex-info "broken" {:status :other})
    (IllegalStateException. "broken")))
