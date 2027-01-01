(ns hive-domain.exact-memo
  "Remember what a function answered for a value, where equal is not enough.

   A list equals the vector with its elements and a Float can equal a Double,
   but a check tells them apart. The key is therefore the value with the kind
   of each part, so two values share an answer only when no check can tell one
   from the other.")

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- pattern-source
  "The text of a regular expression, which equals only itself, else nil."
  [value]
  #?(:clj (when (instance? java.util.regex.Pattern value)
            [(str value) (.flags ^java.util.regex.Pattern value)])
     :cljs (when (regexp? value) (str value))))

(defn- kind
  "The class of `value`, whatever its metadata says."
  [value]
  #?(:clj (class value) :cljs (type value)))

(defn exact
  "`value` with the kind of each part written beside it. Two values have equal
   `exact` forms when they are equal and each part is of the same kind."
  [value]
  (cond
    (record? value) [(kind value) (into {} (map (fn [[k v]] [(exact k) (exact v)])) value)]
    (map? value) [:map (into {} (map (fn [[k v]] [(exact k) (exact v)])) value)]
    (vector? value) [:vector (mapv exact value)]
    (set? value) [:set (into #{} (map exact) value)]
    (sequential? value) [:list (mapv exact value)]
    :else [(kind value) (or (pattern-source value) value)]))

(defn- kept
  "`entries`, newest first, with `entry` in front and at most `size` of them."
  [entries entry size]
  (into [entry] (take (dec size)) (remove #(= (:key entry) (:key %)) entries)))

(defn remembering
  "`(fn [value])` answering `(f value)`, with the last `size` answers kept. A
   call that throws is not kept."
  [f size]
  (let [entries (atom [])]
    (fn [value]
      (let [k (exact value)]
        (if-let [found (some #(when (= k (:key %)) %) @entries)]
          (:answer found)
          (let [answer (f value)]
            (swap! entries kept {:key k :answer answer} size)
            answer))))))
