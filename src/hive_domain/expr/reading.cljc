(ns hive-domain.expr.reading
  "When two values read the same in an expression.

   Clojure's `=` does not say so. `(= '(:= 1 2) [:= 1 2])` is true, and Expr
   reads the vector as an application and the list as a literal. `0.5` equals
   `(float 0.5)`, and a hash set finds only one of them.")

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- host-type
  "The host type of `x`. `clojure.core/type` answers the `:type` of its
   metadata first, which no expression reads."
  [x]
  #?(:clj (class x) :cljs (type x)))

(def ^:private plain-types
  "The host types whose equal values read the same. Boolean is none on the JVM:
   a boxed false that is not `false` is true in a condition."
  #?(:clj #{nil Long Character String clojure.lang.Keyword clojure.lang.Symbol
            java.util.UUID java.util.Date}
     :cljs #{nil js/String Keyword Symbol UUID js/Date}))

(defn- plain?
  "True for a value that `=` and its host type tell from every other."
  [x]
  (or (true? x) (false? x) (contains? plain-types (host-type x))))

(defn- exact-number?
  "True for a number its text tells from every other of its host type. A NaN is
   none: it equals itself only when it is the same object."
  [x]
  #?(:clj (or (integer? x) (ratio? x) (decimal? x)
              (and (float? x) (not (Double/isNaN (double x)))))
     :cljs (and (number? x) (not (js/isNaN x)))))

(defn- number-text [x]
  #?(:clj (str x)
     :cljs (if (and (zero? x) (neg? (/ 1 x))) "-0" (str x))))

(defn- order-of
  "The comparator a sorted collection finds its members with, or nil."
  [x]
  (when (sorted? x)
    #?(:clj (.comparator ^clojure.lang.Sorted x)
       :cljs (-comparator x))))

(defn as-read
  "A key of the EDN value `x`: two values with equal keys read the same in every
   expression. The key holds the host type at every depth, so the converse
   fails: an equal list and lazy sequence have different keys. A value of a kind
   not listed here gets a new key each time, equal to no other."
  [x]
  (cond
    (plain? x) [(host-type x) x]
    (exact-number? x) [(host-type x) (number-text x)]
    (map? x) [(host-type x) (order-of x)
              (into #{} (map (fn [[k v]] [(as-read k) (as-read v)])) x)]
    (set? x) [(host-type x) (order-of x) (into #{} (map as-read) x)]
    (sequential? x) [(host-type x) (mapv as-read x)]
    :else #?(:clj (Object.) :cljs (js-obj))))
