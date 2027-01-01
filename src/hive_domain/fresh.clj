(ns hive-domain.fresh
  "Process-local identity tracking for immutable proof values."
  (:import [java.lang.ref WeakReference]
           [java.util ArrayList]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn registry [] (ArrayList.))

(defn seen?
  "Only the exact value recorded here is recognized; equal copies are not."
  [^ArrayList registry value]
  (locking registry
    (let [it (.iterator registry)]
      (loop [seen false]
        (if (.hasNext it)
          (let [v (.get ^WeakReference (.next it))]
            (when (nil? v) (.remove it))
            (recur (or seen (and (some? v) (identical? v value)))))
          seen)))))

(defn remember! [^ArrayList registry value]
  (locking registry
    (when-not (seen? registry value)
      (.add registry (WeakReference. value))))
  value)
