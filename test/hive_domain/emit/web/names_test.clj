(ns hive-domain.emit.web.names-test
  (:require [clojure.edn :as edn]
            [clojure.test :refer [are deftest is testing]]
            [hive-domain.emit.web.names :as names]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(deftest a-name-is-spelled-in-three-ways
  (are [x upper lower hyphened] (= [upper lower hyphened]
                                   [(names/pascal x) (names/camel x) (names/kebab x)])
    :lesson/last-read "LastRead" "lastRead" "last-read"
    :lastRead         "LastRead" "lastRead" "lastRead"
    :save_valid?      "SaveValid" "saveValid" "save-valid"
    :2nd-try          "X2ndTry" "x2ndTry" "x2nd-try"
    :?                "X" "x" "x")
  (testing "the parts are joined as words"
    (is (= "InvariantLastRead" (names/pascal "invariant" :a/last-read)))
    (is (= "lastReadRefusal" (names/camel :a/last-read "refusal")))
    (is (= "last-read-refusal" (names/kebab :a/last-read "refusal")))
    (is (= "VerdictNone" (names/member-constructor :site/verdict :none)))
    (is (= "RefusalAtLimit" (names/refusal-constructor :a/at-limit)))))

(deftest a-string-literal-reads-back
  (doseq [text ["" "plain" "a \"quoted\" word" "back\\slash" "tab\tline\nreturn\r"]]
    (is (= text (edn/read-string (names/string-literal text)))))
  (is (= "\"a\\tb\\rc\\nd\"" (names/string-literal "a\tb\rc\nd"))))

(deftest text-helpers
  (is (= "a/b-c" (names/keyword-text :a/b-c)))
  (is (= ["a" "c"] (names/collisions ["c" "a" "b" "c" "a"])))
  (is (= "a\nb" (names/lines ["a" "b"])))
  (is (= "a\n\nb\n" (names/sections "\n\n" ["a" "" nil "b"]))))
