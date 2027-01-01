(ns hive-domain.refine.shape
  "What the value of an expression can be, read off the declared types of its
   variables: `{:kind :int :min m :max n}` (a side that is open is absent),
   `{:kind :members :members [...]}`, or nil when the types do not say."
  (:require [hive-domain.check-machine :as check-machine]
            [hive-domain.expr :as expr]
            [hive-domain.expr.collection :as collection]
            [hive-domain.lower.bounds :as bounds]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(declare shape)

(def ^:private flag {:kind :members :members [false true]})
(def ^:private plus #?(:clj +' :cljs +))
(def ^:private minus #?(:clj -' :cljs -))
(def ^:private times #?(:clj *' :cljs *))

(defn- interval [lo hi]
  (cond-> {:kind :int} (some? lo) (assoc :min lo) (some? hi) (assoc :max hi)))

(defn- numeric
  "`found` as an interval, nil when it can be anything but an integer."
  [{:keys [kind members] :as found}]
  (cond (= :int kind) found
        (and (seq members) (every? integer? members))
        (interval (apply min members) (apply max members))))

(defn- both
  "`f` of `a` and `b`, nil when one of them is open."
  [f a b]
  (when (and (some? a) (some? b)) (f a b)))

(defn- either
  "`f` of `a` and `b`, or the one that is not open."
  [f a b]
  (if (and (some? a) (some? b)) (f a b) (if (some? a) a b)))

(defn- summed [a b]
  (interval (both plus (:min a) (:min b)) (both plus (:max a) (:max b))))

(defn- subtracted [a b]
  (interval (both minus (:min a) (:max b)) (both minus (:max a) (:min b))))

(defn- multiplied [a b]
  (let [corners (for [x [:min :max] y [:min :max]] (both times (x a) (y b)))]
    (if (every? some? corners)
      (interval (apply min corners) (apply max corners))
      (interval nil nil))))

(defn- least [a b]
  (interval (both min (:min a) (:min b)) (either min (:max a) (:max b))))

(defn- greatest [a b]
  (interval (either max (:min a) (:min b)) (both max (:max a) (:max b))))

(def ^:private folds {:+ summed :- subtracted :* multiplied :min least :max greatest})

(defn- arithmetic [ctx op args]
  (let [found (map #(numeric (shape ctx %)) args)]
    (when (and (seq found) (every? some? found))
      (reduce (folds op) (if (and (= :- op) (not (next found)))
                           (cons (interval 0 0) found)
                           found)))))

(defn- joined
  "What a value is that has the shape `a` or the shape `b`."
  [a b]
  (cond
    (and (= :members (:kind a)) (= :members (:kind b)))
    {:kind :members :members (vec (distinct (concat (:members a) (:members b))))}
    (and (numeric a) (numeric b))
    (let [[a b] [(numeric a) (numeric b)]]
      (interval (both min (:min a) (:min b)) (both max (:max a) (:max b))))))

(defn- at-path
  "What is at `path`, nil when a value of the type can have nothing there or the
   names of the type are not the domain's."
  [{:keys [types vars]} path]
  (let [typed (select-keys vars [(first path)])
        encodings (bounds/encodings types typed [path])]
    (when-not (bounds/type-refusal types typed encodings [path])
      (if-let [members (get encodings path)]
        {:kind :members :members members}
        (merge {:kind :int} (get (bounds/of-paths types typed [path]) path))))))

(defn- without-path?
  "True when `expression` reads a field of something that is no variable and no
   field of one, as of an element."
  [expression]
  (if (vector? expression)
    (case (first expression)
      :literal false
      :get (nil? (expr/read-path expression))
      (boolean (some without-path? (collection/children expression))))
    false))

(defn- inferred [{:keys [types vars]} expression]
  (first (check-machine/infer (check-machine/environment types vars) expression)))

(defn- never-nil-elements?
  "True when no `:nth` in `expression` reads a vector that can hold nil."
  [{:keys [types vars] :as ctx} expression]
  (every? (fn [[op source :as part]]
            (or (not= :nth op)
                (if-let [path (expr/read-path source)]
                  (when-let [type (bounds/element types vars path)]
                    (bounds/never-nil? types {:element type} [:element]))
                  (contains? #{:int :enum :boolean} (:kind (inferred ctx part))))))
          (filter vector? (tree-seq #(and (vector? %) (not= :literal (first %)))
                                    collection/children
                                    expression))))

(defn- never-nil?
  "True when the types say that nothing `expression` reads can be nil."
  [{:keys [types vars] :as ctx} expression]
  (and (not (without-path? expression))
       (every? #(bounds/never-nil? types vars %) (expr/read-paths expression))
       (never-nil-elements? ctx expression)))

(defn- element [ctx expression]
  (let [{:keys [kind members]} (inferred ctx expression)]
    (case kind
      :int (interval nil nil)
      :enum {:kind :members :members (vec members)}
      :boolean flag
      nil)))

(defn- flags
  "True or false when every one of `args` is; else one of them can be nil."
  [ctx args]
  (when (every? (fn [arg] (let [{:keys [kind members]} (shape ctx arg)]
                            (and (= :members kind) (every? boolean? members))))
                args)
    flag))

(defn- local-type
  "The type of the local that the `binder` of a quantifier binds, or nil."
  [{:keys [types vars]} binder]
  (let [{:keys [kind collection]} (collection/binder binder)
        [op members] (when (vector? collection) collection)
        path (expr/read-path collection)]
    (cond
      (= :range kind) :int
      path (bounds/element types vars path)
      (and (= :literal op) (sequential? members) (seq members) (not-any? coll? members))
      ;; With its properties: Malli takes a nil in their place for them.
      (into [:enum {}] (distinct) members))))

(defn- in-body
  "`ctx` as the body of the quantifier `expression` sees it."
  [ctx [_ binder :as expression]]
  (let [local (collection/bound-name expression)
        type (local-type ctx binder)]
    (update ctx :vars #(if type (assoc % local type) (dissoc % local)))))

(defn- quantified [ctx [_ _ body :as expression]]
  (flags (in-body ctx expression) [body]))

(defn- literal-shape [value]
  (cond (integer? value) (interval value value)
        (or (boolean? value) (keyword? value)) {:kind :members :members [value]}))

(def ^:private readers
  "Operator -> the function of `ctx` and the expression that gives its shape. An
   operator without one can be anything."
  (merge
   {:literal (fn [_ [_ value]] (literal-shape value))
    :if (fn [ctx [_ _ then else]] (joined (shape ctx then) (shape ctx else)))
    :count (constantly (interval 0 nil))
    :nth element}
   (zipmap [:var :get] (repeat (fn [ctx expression]
                                 (when-let [path (expr/read-path expression)]
                                   (at-path ctx path)))))
   (zipmap [:+ :- :* :min :max] (repeat (fn [ctx [op & args]] (arithmetic ctx op args))))
   (zipmap [:= :not= :< :<= :> :>= :in :not] (repeat (constantly flag)))
   (zipmap [:and :or :implies] (repeat (fn [ctx [_ & args]] (flags ctx args))))
   (zipmap [:every :some] (repeat quantified))))

(defn computable?
  "True when the types say that no part of `expression` computes with a value
   that can be nil. To compare one with `:=`, `:not=` or `:in`, or to test it, is
   no computation. `ctx` is read as by `shape`."
  [ctx [op :as expression]]
  (let [every-part? (fn [ctx parts] (every? #(or (not (vector? %)) (computable? ctx %)) parts))]
    (case op
      (:literal :var) true
      :get (every-part? ctx [(second expression)])
      (:= :not= :in :not :and :or :implies :if) (every-part? ctx (rest expression))
      (:every :some) (and (every? #(never-nil? ctx %) (butlast (collection/children expression)))
                          (every-part? (in-body ctx expression) [(last expression)]))
      (never-nil? ctx expression))))

(defn shape
  "What the value of `expression` can be under `ctx`, `{:types :vars}`. Holds for
   an expression that is `computable?`."
  [ctx expression]
  (if (vector? expression)
    ((get readers (first expression) (constantly nil)) ctx expression)
    (literal-shape expression)))

(defn valued?
  "True when the types say that `expression` has a value other than nil. `ctx`
   is read as by `shape`."
  [ctx expression]
  (if-not (vector? expression)
    (some? expression)
    (let [[op a b c] expression]
      (and (computable? ctx expression)
           (case op
             :literal (some? a)
             (:var :get :nth) (never-nil? ctx expression)
             :if (and (valued? ctx b) (valued? ctx c))
             (:and :or :implies :every :some) (some? (shape ctx expression))
             true)))))

(m/=> shape [:=> [:cat :map :any] [:maybe [:map [:kind [:enum :int :members]]]]])
