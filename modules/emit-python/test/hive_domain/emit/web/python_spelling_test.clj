(ns hive-domain.emit.web.python-spelling-test
  (:require [clojure.test :refer [are deftest is]]
            [hive-domain.emit.web.python.spelling :as spelling]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(deftest a-name-is-spelled-as-a-value-and-as-a-constant
  (are [x value constant] (= [value constant] ((juxt spelling/snake spelling/constant) x))
    :lesson/last-read "last_read" "LAST_READ"
    :lastRead         "lastRead" "LASTREAD"
    :None             "none" "NONE"
    :save_valid?      "save_valid" "SAVE_VALID"
    :2nd-try          "x2nd_try" "X2ND_TRY"
    :?                "x" "X")
  (is (= "last_read_refusal" (spelling/snake :a/last-read "refusal"))))
