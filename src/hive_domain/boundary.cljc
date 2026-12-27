(ns hive-domain.boundary
  "Boundary-value cases derived from a guard or contract expression.

   Plan D4 and Praxis 3.5: a test set is DERIVED from the specification, and
   its most interesting values sit on the boundary of every comparison.
   Boundary value analysis (Myers, The Art of Software Testing, 1979; ISTQB
   foundation level) is the classical statement: for `x < k` the values are
   `k - 1`, `k` and `k + 1`; for an inclusive comparison `x <= k` the
   boundary `k` itself is the one to place; `x = k` and `x in #{...}` are
   exercised at the member and one step either side.

   The cases are drawn from the declared finite state domain, so every one is
   executable: the boundary of a cell is the boundary INSIDE the cell (a guard
   over `0 <= n <= 4` is probed at `0`, `1`, `3`, `4`, never at `-1` or `5`),
   and a literal outside the cell is clamped onto its nearest value.

   An `:and` or `:or` flips ONE atom at a time. The other atoms are held at
   their own boundary: among the declared states with the flipped atom on its
   boundary, the ones kept are those satisfying the most other atoms, so the
   conjunction (or disjunction) is probed where only one truth value can
   change. `:not` is an atom of its inner comparison and `:implies` a
   conjunction. An atom over `[:var :input]` holds the state still and is left
   to the caller's input domain (`transition-boundary-cases` crosses the cases
   with the declared inputs).

   Every returned state lies in `state-domain`. The order is deterministic:
   atom by atom in expression order, then boundary value, then the domain's
   own order. Nothing here depends on hive-test: `boundary-machine` answers
   the plain command algebra `hive-test.stateful` consumes, as data."
  (:require [hive-domain.expr :as expr]
            [hive-domain.transition :as transition]
            [malli.core :as m]
            [hive-domain.declared :as declared]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def comparison-atoms
  "The operators an atom of the expression language is made of: each one
   partitions its cell at every literal it names."
  #{:= :not= :< :<= :> :>= :in})

(def domain-var
  "The environment name of the state. An atom reading it is flipped by
   moving the state; an atom reading `:input` holds the state still."
  :state)

(def ^:private none ::none)

(defn- literal-value
  "The value of `x` when it is one: a bare literal, or `[:literal x]`."
  [x]
  (cond
    (not (vector? x)) x
    (= :literal (first x)) (second x)
    :else none))

(defn- atom? [x] (and (vector? x) (contains? comparison-atoms (first x))))

(defn atoms-in
  "Every comparison atom of `expression`, left to right. An expression that
   is not a comparison is descended into; a bare literal yields none."
  [expression]
  (cond
    (not (vector? expression)) []
    (atom? expression) [expression]
    :else (into [] (mapcat atoms-in) (rest expression))))

(defn- atom-terms
  "The operands of `atom` a value is compared against or drawn from: its
   literals, and for `:in` the members of its literal set."
  [[op & args]]
  (if (= :in op)
    (let [members (literal-value (second args))]
      (if (set? members) (sort-by pr-str members) []))
    (into [] (comp (map literal-value) (remove #(= none %))) args)))

(defn- step-targets
  "`[k (dec k) (inc k)]` for a numeric literal, `[k]` otherwise: the boundary
   and one step either side."
  [k]
  (if (number? k) [k (dec k) (inc k)] [k]))

(def ^:private equality-atoms
  "The operators whose atom is true for exactly one value of its cell, so
   the value a case must reach is also the one just past its boundary."
  #{:= :not=})

(defn- atom-targets
  "The values the atom is probed at, before clamping. A comparison is probed
   at its literal and one step either side; an `:in` at its members alone,
   which is where its truth changes."
  [atom]
  (let [terms (atom-terms atom)]
    (if (= :in (first atom))
      (vec (distinct terms))
      (into [] (comp (mapcat step-targets) (distinct)) terms))))

(defn- primary
  "The read path of `atom` that a state value flips, or nil when the atom
   does not read the state. The first state read, since every comparison
   operator of the language compares positionally."
  [atom]
  (->> (if (= :in (first atom)) [(second atom)] (rest atom))
       (mapcat expr/read-paths)
       (filter #(= domain-var (first %)))
       first))

(defn- get-in-path [state path] (reduce get state path))

(defn- cell-values
  "The distinct in-domain values of `path`'s cell, in the order the domain
   holds them, or nil when the path has no cell (it is then held statically)."
  [state-domain path]
  (let [k (rest path)
        values (into [] (comp (map #(get-in-path % k)) (distinct)) state-domain)]
    (when (seq values) values)))

(defn- numeric-cell
  [state-domain path]
  (let [values (filter number? (cell-values state-domain path))]
    (when (seq values) [(reduce min values) (reduce max values)])))

(defn- clamp
  "`value` moved onto the numeric cell `[low high]`, when there is one."
  [bounds value]
  (if-let [[low high] bounds]
    (cond
      (not (number? value)) value
      (< value low) low
      (< high value) high
      :else value)
    value))

(defn- boundary-values
  "The in-domain values of `path`'s cell on the boundary of `targets`, in the
   order the targets are. A target outside the cell is clamped onto it only for
   a comparison, whose literal is an ordinal; a member of an `:in` set is
   matched exactly, so a member the cell does not hold contributes nothing."
  [state-domain path targets ordinal?]
  (let [allowed (set (cell-values state-domain path))
        bounds (when ordinal? (numeric-cell state-domain path))]
    (into [] (comp (map #(clamp bounds %)) (distinct) (filter #(contains? allowed %))) targets)))

(defn- holds?
  "True when the atom's own comparison holds in `state`. A truth table on the
   atom's values, so `:not`, `:and` and `:or` around the atom stay meaningful."
  [atom state]
  (let [[op left right] atom
        l (if (vector? left)
            (cond
              (= :get (first left)) (get-in-path state (rest (expr/read-path left)))
              (= :var (first left)) (get-in-path state [(second left)])
              :else none)
            left)
        r (if (vector? right) none right)]
    (case op
      := (= l r)
      :not= (not= l r)
      :< (and (number? l) (number? r) (< l r))
      :<= (and (number? l) (number? r) (<= l r))
      :> (and (number? l) (number? r) (> l r))
      :>= (and (number? l) (number? r) (>= l r))
      :in (and (set? r) (contains? r l))
      false)))

(defn- others-satisfied
  "How many of `atoms` hold in `state`, for ranking the candidates of a flip."
  [atoms state]
  (count (filter #(holds? % state) atoms)))

(defn- cell-edges
  "The first value of `path`'s cell outside `terms`, and the first inside
   them: the state just past the atom's boundary on its failing side, and on
   its holding side. An absent side has no key; nil can be an edge value."
  [state-domain path terms]
  (let [values (cell-values state-domain path)
        members (set terms)
        inside? #(contains? members %)
        outside (seq (remove inside? values))
        inside (seq (filter inside? values))]
    (cond-> {}
      outside (assoc :outside (first outside))
      inside (assoc :inside (first inside)))))

(defn- flip
  "The cases of `atom`: the declared states carrying its boundary values (see
   `boundary-values` and `atom-targets`), plus, for an equality, one state just
   past the edge on each side, so the equality is seen holding and seen
   failing. Each value's carriers come best-ranked first (where the most of
   `others` hold); every carrier is emitted, so a later carrier can move more
   than this atom. Two atoms over the SAME path also cost the equality's
   failing side: flipping the outer atom can falsify the inner one.

   A comparison of two reads (`adapter-calls` against `non-acceptances`) names
   no literal to be the boundary, so its cell is walked whole: the boundary of
   such an atom is where the two cells cross."
  [state-domain atom others]
  (let [op (first atom)
        path (primary atom)
        terms (atom-terms atom)
        values (if (seq terms)
                 (boundary-values state-domain path (atom-targets atom)
                                  (not= :in op))
                 (cell-values state-domain path))
        sides (when (and (seq terms) (equality-atoms op))
                (let [edges (cell-edges state-domain path terms)
                      order (if (= := op) [:outside :inside] [:inside :outside])]
                  (into [] (comp (keep #(find edges %)) (map val)) order)))
        ranked (fn [value]
                 (sort-by (fn [state] (- (others-satisfied others state)))
                          (filter #(= value (get-in-path % (rest path))) state-domain)))]
    (into [] (mapcat ranked) (distinct (concat values sides)))))

(defn boundary-cases
  "States from `state-domain` on the boundary of every comparison atom of
   `expression`, one atom flipped at a time, deduplicated and in
   deterministic order.

   `input-domain` is optional and only widens the clue set: an atom whose
   right side is an `[:var :input]` read contributes the state values of its
   cell, the values the declaration's own inputs are about to be matched
   against."
  ([expression state-domain]
   (boundary-cases expression state-domain nil))
  ([expression state-domain _input-domain]
   (if (empty? state-domain)
     []
     (let [atoms (atoms-in expression)]
       (vec
        (distinct
         (into []
               (mapcat (fn [atom]
                         (if (primary atom)
                           (flip state-domain atom (remove #{atom} atoms))
                           [])))
               atoms)))))))

(m/=> boundary-cases
      [:function
       [:=> [:cat :any [:sequential :map]] [:vector :map]]
       [:=> [:cat :any [:sequential :map] [:maybe [:sequential :map]]] [:vector :map]]])

(defn- cross
  "One case per `[state input]` pair the transition declares."
  [transition-id declaration cases]
  (let [declared (vec (:input-domain declaration))]
    (if (empty? declared)
      (mapv (fn [state] {:transition transition-id :input nil :state state}) cases)
      (mapv (fn [[state input]] {:transition transition-id :input input :state state})
            (for [state cases input declared] [state input])))))

(defn transition-boundary-cases
  "`{:transition id :input i :state s}` for every boundary case of the
   transition's guard, crossed with its declared input domain."
  [transition-id declaration]
  (cross transition-id declaration
         (boundary-cases (declared/guard declaration false) (:state-domain declaration)
                         (:input-domain declaration))))

(defn machine-boundary-cases
  "Every boundary case of every transition of `compiled-machine`, in
   transition-id order."
  [compiled-machine]
  (into [] (mapcat (fn [[id declaration]] (transition-boundary-cases id declaration)))
        (sort-by key (:transitions compiled-machine))))

(defn seed-order
  "The cases of `machine-boundary-cases` a check should replay, in order.

   A case is KEPT when the transition moves it (`:next`, the successor) and
   when it does not (`:next` nil), so a dropped conjunct that wrongly ENABLES
   the pair is seen as a state that now has a successor as well as one that
   wrongly disables it and loses one. A case whose declaration as written
   cannot even read the pair is dropped, but nothing else is: the replay is
   the pair, not the original verdict."
  [compiled-machine]
  (into []
        (mapcat (fn [seed]
                  (let [declaration (get-in compiled-machine [:transitions (:transition seed)])
                        next-state (and declaration (transition/step declaration (:state seed) (:input seed)))]
                    (when (and declaration (not= (:state seed) next-state))
                      [(assoc seed :next next-state)]))))
        (machine-boundary-cases compiled-machine)))

(defn boundary-seeds
  "`seed-order`'s `[state input]` pairs grouped by transition, which is the
   shape `hive-domain.stateful/machine` takes. Every seeded step is then
   replayed from the state it was derived on."
  [compiled-machine]
  (update-vals (group-by :transition (seed-order compiled-machine))
               #(mapv (juxt :state :input) %)))

(defn boundary-machine
  "Seed `machine` (a `hive-domain.stateful/machine` value) with the boundary
   cases of `compiled-machine`.

   The model stays the plain state; a seeded command yields `[state input]`
   pairs and its `:pre` and `:next` take *`[model pair]`*, so every seeded
   step is replayed from the state it was derived on. A guard that wrongly
   enables the pair, wrongly disables it, or steps differently therefore
   differs here before any random walk. `:boundary-seeds` lists every pair
   walked and `:state-domain` the declared domain, so a step that leaves it is
   visible. Invariants and goals are the machine's own, unchanged."
  [compiled-machine machine]
  (let [seeds (boundary-seeds compiled-machine)
        initial (or (:initial compiled-machine)
                    (get-in compiled-machine [:hive-test.stateful :initial])
                    (get-in compiled-machine [:recife :model-spec-draft :init-state]))]
    {:init (constantly initial)
     :ident identity
     :state-domain (vec (:state-domain compiled-machine))
     :boundary-seeds (vec (distinct (mapcat val seeds)))
     :commands (into (sorted-map)
                     (map (fn [[id pairs]]
                            (let [member (set pairs)]
                              [id {:args (fn [_] pairs)
                                   :pre (fn [_model pair]
                                          (and (contains? member pair)
                                               ((get-in machine [:commands id :pre])
                                                (nth pair 0) (nth pair 1))))
                                   :next (fn [_model pair]
                                           (when (contains? member pair)
                                             ((get-in machine [:commands id :next])
                                              (nth pair 0) (nth pair 1))))}])))
                     seeds)
     :invariants (:invariants machine)
     :goals (:goals machine)}))

(m/=> machine-boundary-cases [:=> [:cat :map] [:vector [:map]]])
(m/=> seed-order [:=> [:cat :map] [:vector [:map]]])
(m/=> boundary-seeds [:=> [:cat :map] :map])
(m/=> boundary-machine [:=> [:cat :map :map] :map])
