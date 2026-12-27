(ns hive-domain.fs-test
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.fs :as fs]
            [hive-domain.proto])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- with-dir [f]
  (let [dir (.toFile (Files/createTempDirectory "fs-test" (make-array FileAttribute 0)))]
    (try (f dir)
         (finally (run! io/delete-file (reverse (file-seq dir)))))))

(def ^:private formless ["" "\n" ";; nothing yet\n" "#_{:a 1}\n"])

(deftest a-file-without-a-form-reads-as-an-empty-map
  (with-dir
    (fn [dir]
      (let [file (io/file dir "config.edn")]
        (is (= {} (fs/read-edn-file file)) "a missing file")
        (doseq [text formless]
          (spit file text)
          (is (= {} (fs/read-edn-file file)) (pr-str text)))
        (testing "a present form is returned as it is, falsy ones too"
          (doseq [value [{:a 1} nil false]]
            (spit file (str ";; head\n" (pr-str value) "\n;; tail\n"))
            (is (= value (fs/read-edn-file file)) (pr-str value))))
        (testing "a second or broken form is still refused with its line"
          (doseq [text ["{:a 1}\n{:b 2}" "\n{:a}"]]
            (spit file text)
            (is (= {:error ::fs/invalid-edn :file (.getPath file) :line 2}
                   (try (fs/read-edn-file file)
                        (catch clojure.lang.ExceptionInfo e (ex-data e))))
                (pr-str text))))))))

(deftest tooling-sync-accepts-empty-config-files
  (doseq [text formless]
    (with-dir
      (fn [dir]
        (let [files (mapv #(io/file dir % "config.edn") [".clj-kondo" ".lsp"])]
          (run! #(fs/write-text! % text) files)
          (#'hive-domain.proto/sync-tooling! dir (io/file dir "src-generated") 'example.uci {})
          (let [[kondo lsp] (mapv fs/read-edn-file files)]
            (is (contains? (:config-in-ns kondo) 'example.uci) (pr-str text))
            (is (= #{"src-generated"} (:source-paths lsp)) (pr-str text))))))))
