(ns hive-domain.recife-port-test
  "What a model check prints, with stand-ins for recife and hive-recife. The
   same with the real ones: test-recife, `hive-domain.law-names-tlc-test`."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.law-names-fixture :as fixture]
            [hive-domain.recife-port :as recife-port]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private dump "Compiling tla-edn override operators ... {a b}")

(defn- checked
  "`{:answer :printed}` of a check whose recife run is `run-model`; a throw is
   the answer. The lowered namespace needs recife to load, so it is not."
  [run-model]
  (let [answer (atom nil)
        artifact (domain/compile-domain fixture/two-lows)
        ports {:class-dir (java.io.File. "target")
               :check (fn [spec run] (run spec))
               :run-model run-model}]
    (with-redefs [recife-port/load-model-spec! (constantly {:init-state {} :components []})]
      (let [printed (with-out-str
                      (reset! answer (try (recife-port/check! ports artifact fixture/machine)
                                          (catch Throwable error error))))]
        {:answer @answer :printed printed}))))

(deftest a-run-that-answers-prints-nothing
  (let [{:keys [answer printed]} (checked (fn [_ _ _] (println dump) {:status :ok}))]
    (is (= :ok (:status answer)))
    (is (= "" printed))))

(deftest a-run-that-throws-shows-what-it-printed
  (doseq [error [(ex-info "no model" {}) (StackOverflowError. "too deep")]]
    (testing (str (class error))
      (let [{:keys [answer printed]} (checked (fn [_ _ _] (println dump) (throw error)))]
        (is (identical? error answer))
        (is (str/includes? printed dump))))))
