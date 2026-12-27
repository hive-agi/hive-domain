(ns hive-domain.emit.web.host-test
  "The place a gate runs its tools in. The programs here are `sh` and files this
   test writes, so no test needs the tools of a language."
  (:require [clojure.java.io :as io]
            [clojure.test :refer [are deftest is testing]]
            [hive-domain.emit.web.host :as host]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- refusal-of [f]
  (try (f) nil (catch clojure.lang.ExceptionInfo e (ex-data e))))

(def ^:private in-temp-dir (partial host/with-directory {}))

(deftest a-program-is-looked-up-before-it-runs
  (in-temp-dir
   (fn [dir]
     (let [program (doto (io/file dir "program") (spit "") (.setExecutable true))
           plain (doto (io/file dir "plain") (spit ""))]
       (is (.isAbsolute (io/file (host/program! :toy/core "sh"))))
       (is (= (.getAbsolutePath program)
              (binding [host/*programs* {"tool" (str program)}] (host/program! :toy/core "tool"))))
       (are [programs asked]
            (= {:status :unsupported :reason :toy/gate-unavailable :emitter :toy/core :program asked}
               (refusal-of #(binding [host/*programs* programs] (host/program! :toy/core asked))))
         {} "no-such-program-of-hive-domain"
         ;; a choice that is no program is not replaced by the one on PATH
         {"sh" (str (io/file dir "absent"))} "sh"
         {"sh" (str dir)} "sh"
         {"sh" (str plain)} "sh")))))

(deftest a-run-has-a-directory-of-its-own
  (testing "with its files, gone afterwards"
    (let [seen (host/with-directory {"a.txt" "a" "deep/er/b.txt" "b"}
                 (fn [dir]
                   (is (= ["a" "b"] (map #(slurp (io/file dir %)) ["a.txt" "deep/er/b.txt"])))
                   dir))]
      (is (not (.exists seen)))))
  (testing "gone after a throw too"
    (let [seen (atom nil)]
      (is (= {:here true} (refusal-of #(host/with-directory {"a" ""}
                                         (fn [dir]
                                           (reset! seen dir)
                                           (throw (ex-info "" {:here true})))))))
      (is (not (.exists @seen)))))
  (testing "absolute, whatever the root is, since programs start inside it"
    (let [root (io/file "target" "host-test")]
      (.mkdirs root)
      (binding [host/*root* (str root)]
        (host/with-directory {}
          (fn [dir]
            (is (.isAbsolute dir))
            (is (= (.getAbsoluteFile root) (.getParentFile dir)))))))))

(defn- run-sh [script]
  (in-temp-dir #(host/run-program! :toy/core [(host/program! :toy/core "sh") "-c" script] %
                                   {:step :replay})))

(deftest a-process-is-answered-or-refused
  (let [answer (run-sh "echo one; echo; echo two >&2; exit 3")]
    (is (= 3 (:exit answer)))
    (is (= ["one" "two"] (host/output-lines answer))))
  (is (= ["no newline" "at the end"]
         (host/output-lines (run-sh "printf 'no newline'; printf 'at the end' >&2"))))
  (testing "past its bound"
    (binding [host/*timeout-ms* 300]
      (is (= {:status :unsupported :reason :toy/gate-timeout :emitter :toy/core
              :step :replay :timeout-ms 300}
             (refusal-of #(run-sh "sleep 20"))))))
  (testing "never started"
    (is (= [:toy/gate-unavailable :replay]
           ((juxt :reason :step)
            (refusal-of #(host/run-program! :toy/core ["sh" "-c" "true"] "no/such/directory"
                                            {:step :replay})))))))
