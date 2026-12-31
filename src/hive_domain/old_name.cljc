(ns hive-domain.old-name
  "The name a contract gives the value of a variable before a call.

   `:x` is `:old/x` and `:order/count` is `:old.order/count`, so two variables
   have two old names and `base-name` reads each back to its variable.")

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private root "old")
(def ^:private prefix (str root "."))

(defn old-name
  "The name of the value of `x` before a call."
  [x]
  (keyword (if-let [n (namespace x)] (str prefix n) root) (name x)))

(defn- prefixed? [n]
  (and (< (count prefix) (count n)) (= prefix (subs n 0 (count prefix)))))

(defn old?
  "True when `x` is the old name of some variable."
  [x]
  (let [n (when (keyword? x) (namespace x))]
    (boolean (and n (or (= root n) (prefixed? n))))))

(defn base-name
  "The variable whose old name `x` is; `x` itself when it is no old name."
  [x]
  (cond (not (old? x)) x
        (= root (namespace x)) (keyword (name x))
        :else (keyword (subs (namespace x) (count prefix)) (name x))))
