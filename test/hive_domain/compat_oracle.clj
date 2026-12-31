(ns hive-domain.compat-oracle
  "What a contract pair means, said a second time and by search.

   `hit` looks through a small set of values for a call the caller may make and
   the provider refuses, or an end the provider allows and the caller forbids.
   It shares no code with `hive-domain.compat`: it evaluates assertions itself
   and asks Malli which values a type has.

   The provider's names are the cells of the world. A caller's name reads the
   cell it is mapped onto, `:old/n` the cell of `n` before the call. A state
   variable holds an integer, as does a parameter or a result neither side
   types (`hive-domain.compat/Contract` says so); a parameter only the caller
   leaves untyped may be any value.

   `accepted?` is the other half of the comparison: the answer of
   `check-compatibility` with every step but the kernel, which `holds?` replaces
   by enumerating the integers the obligation is stated for."
  (:require [clojure.set :as set]
            [hive-domain.compat :as compat]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; ----------------------------------------------------------------- values

(def types
  "The type table of both sides of every generated pair."
  {:t/int {:schema :int}
   :t/low {:schema [:int {:min 0 :max 1}]}
   :t/mid {:schema [:int {:min 0 :max 3}]}
   :t/real {:schema :double}
   :t/any {:schema :any}
   :t/maybe-any {:schema [:maybe :any]}
   :t/maybe-low {:schema [:maybe [:int {:min 0 :max 1}]]}
   :t/a {:schema [:enum :a]}
   :t/ab {:schema [:enum :a :b]}
   :t/abc {:schema [:enum :a :b :c]}
   :t/maybe-a {:schema [:maybe [:enum :a]]}
   :t/nil-first {:schema [:enum nil :a]}
   :t/nil-last {:schema [:enum :a nil]}
   :t/default {:schema [:map {:closed true} [:n :int]
                        [:malli.core/default [:map-of :keyword :string]]]}
   :t/optional {:schema [:map [:m {:optional true} :int]]}})

(def untyped :hive-domain/untyped)

(def universe
  "The values the search tries. Every constant of a generated assertion lies
   strictly inside its integers."
  [0 1 2 3 4 -1 0.5 nil :a :b :c "z" {:n 1} {:n 1 :m "z"}])

(def integers (filterv int? universe))

(def ^:private values-of
  "The values of `universe` a type of `types` has."
  (memoize (fn [type-id]
             (filterv (m/validator (get-in types [type-id :schema])) universe))))

;; -------------------------------------------------------------- assertions

(declare value)

(defn- first-other
  "The first of `args` that is not `unit`, evaluated in order, else `unit`."
  [unit args env]
  (reduce (fn [_ arg] (let [found (value arg env)]
                        (if (= unit found) unit (reduced found))))
          unit args))

(def ^:private comparisons {:< < :<= <= :> > :>= >= :+ + :- -})

(defn value
  "The value of `expression` in `env`; `::fault` where it has none, as for a
   name `env` leaves out or a keyword compared by size."
  [expression env]
  (if-not (vector? expression)
    expression
    (let [[op & args] expression]
      (case op
        :var (get env (first args) ::fault)
        :and (first-other true args env)
        :or (first-other false args env)
        :implies (let [premise (value (first args) env)]
                   (case premise true (value (second args) env) false true ::fault))
        (let [[a b :as found] (mapv #(value % env) args)]
          (cond
            (some #{::fault} found) ::fault
            (= := op) (= a b)
            (= :not= op) (not= a b)
            (= :in op) (contains? b a)
            (every? number? found) ((comparisons op) a b)
            :else ::fault))))))

(defn- holds-in? [expression env] (true? (value expression env)))

(defn reads
  "The names `expression` reads."
  [expression]
  (into #{} (comp (filter #(and (vector? %) (= :var (first %)))) (map second))
        (tree-seq vector? seq expression)))

;; ------------------------------------------------------------------ search

(defn- assignments
  "Maps from each key of `axes` to one of its values, in a mixed but fixed
   order: all of them when there are at most `limit`, else `limit` drawn at
   random."
  [axes limit]
  (let [axes (mapv (fn [[k vs]] [k (vec vs)]) axes)
        size (reduce *' 1 (map (comp count second) axes))
        random (java.util.Random. 7)]
    (if (<= size limit)
      (let [found (java.util.ArrayList.
                   ^java.util.Collection
                   (reduce (fn [found [k vs]] (for [env found v vs] (assoc env k v))) [{}] axes))]
        (java.util.Collections/shuffle found random)
        (vec found))
      (repeatedly limit
                  (fn [] (into {} (map (fn [[k vs]] [k (nth vs (.nextInt random (count vs)))]))
                               axes))))))

;; ------------------------------------------------------------------- names

(defn- old? [x] (= "old" (namespace x)))
(defn- before-call [x] (keyword (name x)))

(defn state-of
  "The names `contract` treats as state: those of its frame, those its effect
   assigns and those whose old value it reads."
  [{:keys [frame effect pre post]}]
  (into (into (set frame) (keys effect)) (comp (filter old?) (map before-call))
        (into (reads pre) (reads post))))

(defn- names-of [{:keys [params pre post] :as contract}]
  (-> (state-of contract) (into (keys params))
      (into (remove old?) (into (reads pre) (reads post)))))

(defn own-result
  "The name `contract` by itself seems to call its result by: a reserved name
   its post reads, else the one name nothing else in it places."
  [{:keys [params pre post] :as contract}]
  (let [taken (into (state-of contract) (keys params))
        free (remove taken (remove old? (reads post)))
        guessed (remove (reads pre) free)]
    (or (some (set free) [:result :output])
        (when (= 1 (count guessed)) (first guessed)))))

(defn- image-of [param-map] #(get param-map % %))

(defn results
  "`[caller's provider's]` name of the result. A name that seems one, but that
   the other side places elsewhere or the map sends elsewhere, is not. The
   provider's result is also `:result`, whatever name its own assertions use,
   unless `:result` is something else there."
  [{:keys [required provided param-map]}]
  (let [image (image-of param-map)
        r (own-result required)
        p (own-result provided)]
    [(when (and r (not (contains? (disj (names-of provided) p) (image r)))
                (or (not (contains? param-map r)) (= p (image r)) (= :result (image r))))
       r)
     (when (and p (not (contains? (into #{} (map image) (disj (names-of required) r)) p)))
       p)]))

;; ------------------------------------------------------------------- calls

(defn- ill-matched
  "A parameter only one side has, or nil."
  [{:keys [required provided param-map]}]
  (let [given (into #{} (map (image-of param-map)) (keys (:params required)))
        taken (set (keys (:params provided)))]
    (seq (into (set/difference given taken) (set/difference taken given)))))

(defn- given-values
  "The values the caller's name `x` may have at a call: those of its type, any
   when only the caller leaves the parameter untyped, else integers."
  [{:keys [required provided param-map]} x]
  (let [given (get-in required [:params x])
        taken (get-in provided [:params ((image-of param-map) x)])]
    (cond (nil? given) integers
          (not= untyped given) (values-of given)
          (contains? #{nil untyped} taken) integers
          :else universe)))

(defn- view
  "The names of `contract` read off the cells `before` and `now` a call, each
   name `x` in the cell `(image x)`."
  [contract image result before now answer]
  (into (if result {result answer} {})
        (mapcat (fn [x] [[(keyword "old" (name x)) (get before (image x))]
                         [x (get now (image x))]]))
        (disj (names-of contract) result)))

(defn- cells
  "The cells of the pair that hold state."
  [{:keys [required provided param-map]} [r p]]
  (reduce disj (into (disj (names-of provided) p)
                     (map (image-of param-map)) (disj (names-of required) r))
          (keys (:params provided))))

(defn- calls
  "The calls the caller may make: a value for each of its own names under
   `:args`, state included, and the cells `:before`."
  [{:keys [required param-map] :as pair} [r _ :as names] limit]
  (let [image (image-of param-map)
        own (disj (names-of required) r)
        axes (concat (map (fn [x] [[:own x] (given-values pair x)]) own)
                     (map (fn [cell] [[:cell cell] integers])
                          (reduce disj (cells pair names) (map image own))))
        drawn-as (fn [kind drawn]
                   (into {} (keep (fn [[[k x] v]] (when (= kind k) [x v]))) drawn))]
    (for [drawn (assignments axes limit)
          :let [args (drawn-as :own drawn)
                before (into (drawn-as :cell drawn) (map (fn [[x v]] [(image x) v])) args)]
          :when (holds-in? (:pre required true)
                           (merge (view required image r before before nil) args))]
      {:args args :before before})))

(defn- taken?
  "True when the provider takes `call`."
  [{:keys [provided param-map]} [_ p] {:keys [args before]}]
  (and (every? (fn [[x v]] (= v (get before ((image-of param-map) x)))) args)
       (every? (fn [[q type-id]]
                 (or (= untyped type-id) (some #(= (get before q) %) (values-of type-id))))
               (:params provided))
       (holds-in? (:pre provided true) (view provided identity p before before nil))))

;; -------------------------------------------------------------------- ends

(defn- changeable
  "The cells the provider may leave with another value: those of its frame, and
   without one all state, a parameter some side treats as state included."
  [{:keys [required provided param-map] :as pair} names]
  (or (:frame provided)
      (into (cells pair names)
            (filter (set (keys (:params provided))))
            (into (state-of provided) (map (image-of param-map)) (state-of required)))))

(defn- typed-values [type-id]
  (if (contains? #{nil untyped} type-id) integers (values-of type-id)))

(defn- ends
  "What the provider may leave behind after `before`: the cells `:after` and its
   `:answer`."
  [{:keys [provided] :as pair} [_ p :as names] before limit]
  (let [axes (cons [[:answer] (typed-values (:output provided))]
                   (map (fn [cell] [[:cell cell] (typed-values (get-in provided [:params cell]))])
                        (changeable pair names)))]
    (for [drawn (assignments axes limit)
          :let [after (into before (keep (fn [[[kind cell] v]] (when (= :cell kind) [cell v])))
                            drawn)
                answer (get drawn [:answer])]
          :when (holds-in? (:post provided true) (view provided identity p before after answer))]
      {:after after :answer answer})))

(defn- touched
  "A cell the caller holds unchanged and the provider changed, or nil."
  [{:keys [required param-map]} [r _] before after]
  (when-let [frame (:frame required)]
    (let [image (image-of param-map)
          held (into #{} (map image) (disj (set/difference (names-of required) frame) r))
          open (into #{} (map image) frame)]
      (some (fn [[cell v]] (when (and (not= v (get before cell))
                                      (or (held cell) (not (open cell))))
                             cell))
            after))))

(defn- forbidden
  "Why the caller did not ask for this end, or nil."
  [{:keys [required param-map] :as pair} [r _ :as names] before {:keys [after answer]}]
  (cond
    (touched pair names before after) :frame
    (and (:output required) (not-any? #(= answer %) (values-of (:output required)))) :output
    (not (holds-in? (:post required true)
                    (view required (image-of param-map) r before after answer))) :post))

(defn hit
  "A call or an end that shows `pair` does not fit, or nil when the search finds
   none: `{:why ... :call ... :end ...}`."
  [pair]
  (let [names (results pair)]
    (if-let [found (ill-matched pair)]
      {:why :parameters :parameters (vec found)}
      (let [possible (calls pair names 400)]
        (or (when-let [call (first (remove #(taken? pair names %) possible))]
              {:why :call :call call})
            (first (for [call (take 12 possible)
                         end (ends pair names (:before call) 150)
                         :let [why (forbidden pair names (:before call) end)]
                         :when why]
                     {:why why :call call :end end})))))))

;; ------------------------------------------------------------- the reading

(def ^:private trusting
  "A backend that believes whatever the lowering can state."
  {:prove (fn [lowered] (assoc (select-keys lowered [:theorem :params :prop :tactics])
                               :status :proven))
   :verify (constantly true)})

(defn- statement-axis [{:keys [bounds encodings]} x]
  (let [{:keys [min max]} (get bounds [x])]
    [x (or (get encodings [x])
           (filterv #(and (or (nil? min) (<= min %)) (or (nil? max) (<= % max)))
                    (range -3 7)))]))

(defn holds?
  "True when `obligation` holds for all the integers near its constants and all
   the members it codes: what the kernel would be asked, by enumeration."
  [{:keys [expression] :as obligation}]
  (every? #(holds-in? expression %)
          (assignments (map #(statement-axis obligation %) (reads expression)) 200000)))

(defn accepted?
  "True when `hive-domain.compat` answers `:compatible? true` for `pair`, the
   kernel replaced by `holds?`."
  [{:keys [required provided param-map]}]
  (let [report (compat/check-compatibility trusting required provided param-map)]
    (and (:compatible? report)
         (every? holds? (vals (:obligations report))))))
