(ns hive-domain.lower.obligation-id
  "Identities of the proof obligations a machine generates.

   An id is text derived from other ids, and obligations are kept in maps by
   id, so two obligations under one id would leave one of them unproven and
   unseen. `machine-id` is injective, and `distinct-index` refuses a duplicate
   whatever the ids are made of."
  (:require [clojure.string :as str]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private prefix "hive-domain.obligation.")

(defn generated?
  "True for an id in the space `machine-id` writes to."
  [id]
  (and (keyword? id) (str/starts-with? (or (namespace id) "") prefix)))

(defn law-errors
  "One error per law of `domain` whose id lies in the space of generated ids:
   what is proven of an obligation would be read as proven of the law."
  [{:keys [laws]}]
  (vec (for [id (sort (keys laws)) :when (generated? id)]
         {:kind :law :subject [:law id] :reason :reserved-law-id})))

(m/=> law-errors [:=> [:cat :map] [:vector [:map [:kind [:= :law]]
                                            [:subject [:tuple [:= :law] :keyword]]
                                            [:reason [:= :reserved-law-id]]]]])

(defn- escaped
  "`text` in letters and digits alone: every other character, and `x` itself,
   is `x<hex>x`, one UTF-16 unit at a time."
  [text]
  (apply str (for [i (range (count text))
                   :let [c (subs text i (inc i))]]
               (if (re-matches #"[A-WY-Za-wy-z0-9]" c)
                 c
                 (str "x" #?(:clj (Integer/toHexString (int (first c)))
                             :cljs (.toString (.charCodeAt c 0) 16)) "x")))))

(defn- token
  "One part of an id, starting with a letter that says what it encodes. The
   namespace and the name of a keyword are escaped apart: `xsx` between them is
   no escape, since `s` is not a hex digit. `(str k)` would not do, because a
   name may hold a slash too."
  [part]
  (cond
    (qualified-keyword? part) (str "q" (escaped (namespace part)) "xsx" (escaped (name part)))
    (keyword? part) (str "u" (escaped (name part)))
    :else (str "k" (escaped (str part)))))

(defn machine-id
  "The id of one claim `category` makes of `law` on `machine`. `parts` name the
   claim within that owner, for example the step and its input position. No
   token holds a `.` or a `_`, so different subjects have different ids, and
   different theorem names (`hive-domain.lower.ansatz/theorem-symbol`)."
  [category machine law parts]
  (keyword (str prefix (name category) "." (token machine) "." (token law))
           (str/join "_" (map token parts))))

(defn owned-by?
  "True when the id belongs to this category and subject."
  [id category machine law]
  (= (namespace id) (namespace (machine-id category machine law []))))

(defn distinct-index
  "`index` with the `[id obligation]` pairs of `entries`. Throws `::duplicate`,
   naming both owners, when an id is already taken: no row replaces another."
  [index entries]
  (reduce (fn [acc [id obligation]]
            (when (contains? acc id)
              (throw (ex-info (str "Two proof obligations have the id " id)
                              {:error ::duplicate :id id
                               :owners (mapv #(select-keys % [:law :machine :invariant :liveness
                                                              :kind :transition :input :conjunct])
                                             [(get acc id) obligation])})))
            (assoc acc id obligation))
          index entries))
