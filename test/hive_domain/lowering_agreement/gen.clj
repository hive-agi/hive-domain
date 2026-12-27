(ns hive-domain.lowering-agreement.gen
  "Generators of closed and open `hive-domain.expr` expressions for the
   agreement tests. Three fragments, widest last:

   - `closed-bool`: literal-integer arithmetic under comparisons and
     connectives. Every backend (evaluator, TLA+, Ansatz) supports it.
   - `wide-bool` / `wide-int`: adds `:min` `:max` `:if`, boolean literals,
     `:=` and `:not=` over booleans and `:in` over a literal set. The
     evaluator and TLA+ support it; the Ansatz lowering refuses it.
   - `open-bool` / `open-int`: the wide fragment reading `:state` and `:input`
     fields, which TLA+ can state and Ansatz leaves to binders.

   Samples are drawn from fixed seeds, so a failure names a case that can be
   replayed."
  (:require [clojure.test.check.generators :as gen]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def small-int (gen/choose -6 6))

(def positive-int
  "A non-zero divisor: `:quot` and `:mod` are undefined at zero."
  (gen/choose 1 6))

(def non-negative-int
  "A dividend `:quot` may take on every backend (see `division`)."
  (gen/choose 0 6))

(def literal-int
  "An integer, bare or wrapped in `[:literal n]`."
  (gen/one-of [small-int (gen/fmap (fn [n] [:literal n]) small-int)]))

(def comparison-operators [:= :not= :< :<= :> :>=])

(defn- applied
  [operator args]
  (into [operator] args))

(defn- arithmetic
  [leaf operators depth]
  (let [sub (gen/vector (leaf (dec depth)) 2 3)]
    (gen/fmap (fn [[op args]] (applied op args))
              (gen/tuple (gen/elements operators) sub))))

(defn- negation
  "`[:- t]`, the unary minus."
  [sub]
  (gen/fmap (fn [t] [:- t]) sub))

(defn- division
  "`[:mod t n]` by a literal divisor, and `[:quot t n]` over a NON-NEGATIVE
   dividend: TLA+'s `\\div` is Euclidean and Clojure's `quot` truncates toward
   zero, so the two disagree on a negative dividend (-7 / 2 is -4 there, -3
   here) and `%` agrees on both signs. `hive-domain.expr-test` pins that
   difference; the TLC agreement runs the fragment the two share."
  [sub]
  (gen/one-of
   [(gen/fmap (fn [[t n]] [:quot t n]) (gen/tuple non-negative-int positive-int))
    (gen/fmap (fn [[t n]] [:mod t n]) (gen/tuple sub positive-int))]))

(defn closed-int
  "An integer expression over literals: `:+` `:-` `:*` of two or three terms,
   and the unary minus. All three backends support it, so `:quot` and `:mod`
   stay out (the Ansatz lowering refuses them)."
  [depth]
  (if (zero? depth)
    literal-int
    (gen/one-of [literal-int
                 (arithmetic closed-int [:+ :- :*] depth)
                 (gen/fmap (fn [t] [:- t]) (closed-int (dec depth)))])))

(defn- connectives
  "The connectives over `leaf`. `:and` and `:or` take none to four
   arguments; the empty forms are the closed identities, the one-argument
   form its argument."
  [leaf depth]
  (let [sub (leaf (dec depth))]
    [(gen/fmap (fn [args] (applied :and args)) (gen/vector sub 0 4))
     (gen/fmap (fn [args] (applied :or args)) (gen/vector sub 0 4))
     (gen/fmap (fn [b] [:not b]) sub)
     (gen/fmap (fn [[a b]] [:implies a b]) (gen/tuple sub sub))]))

(defn closed-bool
  "A proposition over closed integer terms: the fragment all three backends
   support."
  [depth]
  (let [comparison (gen/fmap (fn [[op a b]] [op a b])
                             (gen/tuple (gen/elements comparison-operators)
                                        (closed-int 1) (closed-int 1)))]
    (if (zero? depth)
      comparison
      (gen/one-of (into [comparison] (connectives closed-bool depth))))))

(def literal-set
  (gen/fmap set (gen/vector small-int 1 4)))

(defn wide-int
  "Closed integers, plus `:min` and `:max` of two terms, `:if`, the unary
   minus and `:mod` (TLA+ and the evaluator agree on it at both signs;
   `:quot` is left to `case-int` for the reason `division` gives)."
  [depth]
  (if (zero? depth)
    literal-int
    (gen/one-of
     [literal-int
      (arithmetic wide-int [:+ :- :*] depth)
      (negation (wide-int (dec depth)))
      (gen/fmap (fn [[t n]] [:mod t n]) (gen/tuple (wide-int (dec depth)) positive-int))
      (gen/fmap (fn [[op a b]] [op a b])
                (gen/tuple (gen/elements [:min :max])
                           (wide-int (dec depth)) (wide-int (dec depth))))
      (gen/fmap (fn [[c a b]] [:if c a b])
                (gen/tuple (gen/one-of [(gen/return true) (gen/return false)
                                        (gen/fmap (fn [[op a b]] [op a b])
                                                  (gen/tuple (gen/elements comparison-operators)
                                                             (wide-int 0) (wide-int 0)))])
                           (wide-int (dec depth)) (wide-int (dec depth))))])))

(defn wide-bool
  "Closed propositions over the wide fragment."
  [depth]
  (let [comparison (gen/fmap (fn [[op a b]] [op a b])
                             (gen/tuple (gen/elements comparison-operators)
                                        (wide-int 1) (wide-int 1)))
        membership (gen/fmap (fn [[v s]] [:in v [:literal s]])
                             (gen/tuple (wide-int 1) literal-set))
        flags (gen/elements [true false])
        boolean-equality (gen/fmap (fn [[op a b]] [op a b])
                                   (gen/tuple (gen/elements [:= :not=])
                                              (gen/one-of [flags membership comparison])
                                              (gen/one-of [flags membership comparison])))
        leaves [comparison membership flags boolean-equality]]
    (if (zero? depth)
      (gen/one-of leaves)
      (gen/one-of (into leaves (connectives wide-bool depth))))))

(defn- chained
  "A comparison of two to four `term`s: three or more is a chain."
  [term]
  (gen/fmap (fn [[op args]] (into [op] args))
            (gen/tuple (gen/elements comparison-operators) (gen/vector term 2 4))))

(defn- conditional
  "`:min` / `:max` of two or three `term`s, or `[:if c a b]` with `c` from
   `condition`."
  [term condition]
  (gen/one-of
   [(gen/fmap (fn [[op args]] (into [op] args))
              (gen/tuple (gen/elements [:min :max]) (gen/vector term 2 3)))
    (gen/fmap (fn [[c a b]] [:if c a b]) (gen/tuple condition term term))]))

(defn case-int
  "Integers over `leaf` with `:+` `:-`, a product by a literal, `:min`
   `:max` and `:if`: the term fragment the Ansatz lowering splits into cases.
   `:quot` and `:mod` are here because a law that states them is refused by
   the lowering and the generators must keep meeting the refusal."
  [leaf depth]
  (if (zero? depth)
    leaf
    (let [sub (case-int leaf (dec depth))
          condition (gen/fmap (fn [[op a b]] [op a b])
                              (gen/tuple (gen/elements comparison-operators) leaf leaf))]
      (gen/one-of [leaf
                   (negation sub)
                   (gen/fmap (fn [[op a b]] [op a b])
                             (gen/tuple (gen/elements [:+ :-]) sub sub))
                   (gen/fmap (fn [[n t]] [:* n t]) (gen/tuple small-int sub))
                   (division sub)
                   (conditional sub condition)]))))

(defn case-bool
  "Propositions over `case-int` terms of `leaf`: chained comparisons, `:in`
   against a literal set of integers, `:if` as a proposition, and the
   connectives. Every operator the widened Ansatz lowering accepts."
  [leaf depth]
  (let [term (case-int leaf 1)
        atoms [(chained term)
               (gen/fmap (fn [[t s]] [:in t [:literal s]]) (gen/tuple term literal-set))]]
    (if (zero? depth)
      (gen/one-of atoms)
      (let [sub (case-bool leaf (dec depth))]
        (gen/one-of (into atoms
                          (conj (connectives (fn [_] sub) 1)
                                (gen/fmap (fn [[c a b]] [:if c a b])
                                          (gen/tuple sub sub sub)))))))))

(def state-fields [:x :y])

(def input-fields [:k])

(def open-int-leaf
  (gen/one-of [literal-int
               (gen/fmap (fn [f] [:get [:var :state] f]) (gen/elements state-fields))
               (gen/fmap (fn [f] [:get [:var :input] f]) (gen/elements input-fields))]))

(defn open-int
  "Integers reading `:state` fields `:x` `:y` and the `:input` field `:k`."
  [depth]
  (if (zero? depth)
    open-int-leaf
    (gen/one-of
     [open-int-leaf
      (arithmetic open-int [:+ :- :*] depth)
      (negation (open-int (dec depth)))
      (gen/fmap (fn [[t n]] [:mod t n]) (gen/tuple (open-int (dec depth)) positive-int))
      (gen/fmap (fn [[op a b]] [op a b])
                (gen/tuple (gen/elements [:min :max])
                           (open-int (dec depth)) (open-int (dec depth))))])))

(defn open-bool
  "Propositions over `open-int` terms and the boolean state field `:ok`."
  [depth]
  (let [comparison (gen/fmap (fn [[op a b]] [op a b])
                             (gen/tuple (gen/elements comparison-operators)
                                        (open-int 1) (open-int 1)))
        membership (gen/fmap (fn [[v s]] [:in v [:literal s]])
                             (gen/tuple (open-int 1) literal-set))
        flag (gen/return [:get [:var :state] :ok])
        leaves [comparison membership flag]]
    (if (zero? depth)
      (gen/one-of leaves)
      (gen/one-of (into leaves (connectives open-bool depth))))))

(defn linear-int
  "Integers over `:state` fields `:x` `:y`, the `:input` field `:k` and
   literals, using `:+` `:-` and a product with a literal factor: the open
   fragment the Ansatz lowering states over binders. `:quot` and `:mod` are
   in it too, so the kernel agreement sees the refusal."
  [depth]
  (if (zero? depth)
    open-int-leaf
    (gen/one-of
     [open-int-leaf
      (negation (linear-int (dec depth)))
      (arithmetic linear-int [:+ :-] depth)
      (gen/fmap (fn [[n t]] [:* n t])
                (gen/tuple small-int (linear-int (dec depth))))
      (division (linear-int (dec depth)))])))

(defn linear-bool
  "Propositions over `linear-int` terms and connectives."
  [depth]
  (let [comparison (gen/fmap (fn [[op a b]] [op a b])
                             (gen/tuple (gen/elements comparison-operators)
                                        (linear-int 1) (linear-int 1)))]
    (if (zero? depth)
      comparison
      (gen/one-of (into [comparison] (connectives linear-bool depth))))))

(def open-state
  (gen/hash-map :x small-int :y small-int :ok gen/boolean))

(def open-input
  (gen/hash-map :k small-int))

;; ---------------------------------------------------------------------------
;; The enum fragment: closed `:enum` and `:boolean` paths

(def enum-members
  "Path field -> members (in encoding order) of the enum and boolean state
   fields: `:p` and `:q` share members, `:r` has others, `:ok` is boolean."
  {:p [:idle :running :done]
   :q [:idle :running :done]
   :r [:red :green]
   :ok [false true]})

(def enum-encodings
  "`enum-members` as the lowering's `:encodings`: path -> members."
  (into {} (map (fn [[field members]] [[:state field] members])) enum-members))

(def enum-int-field
  "An integer state field the enum expressions compare with literals."
  :n)

(defn- enum-read [field] [:get [:var :state] field])

(def enum-state
  "One value of every enum and boolean field and of `:n`."
  (gen/fmap (fn [[p q r ok n]] {:p p :q q :r r :ok ok :n n})
            (gen/tuple (gen/elements (:p enum-members)) (gen/elements (:q enum-members))
                       (gen/elements (:r enum-members)) gen/boolean (gen/choose 0 3))))

(defn enum-bool
  "Propositions over the enum and boolean paths, using only what the Ansatz
   lowering accepts of them: `:=` `:not=` against a member (either side) or a
   path of the same members, `:in` over a literal set of members (possibly
   empty), a boolean path as a proposition, boolean equality, integer
   comparison, and the connectives."
  [depth]
  (let [read (fn [field] (gen/return (enum-read field)))
        member-of (fn [field] (gen/elements (get enum-members field)))
        compared (fn [field]
                   (gen/one-of
                    [(gen/fmap (fn [[op m]] [op (enum-read field) m])
                               (gen/tuple (gen/elements [:= :not=]) (member-of field)))
                     (gen/fmap (fn [[op m]] [op m (enum-read field)])
                               (gen/tuple (gen/elements [:= :not=]) (member-of field)))
                     (gen/fmap (fn [[op m]] [op (enum-read field) [:literal m]])
                               (gen/tuple (gen/elements [:= :not=]) (member-of field)))
                     (gen/fmap (fn [ms] [:in (enum-read field) [:literal (set ms)]])
                               (gen/vector (member-of field) 0 3))]))
        same-members (gen/fmap (fn [op] [op (enum-read :p) (enum-read :q)])
                               (gen/elements [:= :not=]))
        boolean-path (gen/one-of [(read :ok)
                                  (gen/fmap (fn [[op b]] [op (enum-read :ok) b])
                                            (gen/tuple (gen/elements [:= :not=])
                                                       gen/boolean))
                                  (gen/fmap (fn [bs] [:in (enum-read :ok) [:literal (set bs)]])
                                            (gen/vector gen/boolean 0 2))
                                  (gen/return [:= (enum-read :ok) (enum-read :ok)])])
        integer (gen/fmap (fn [[op k]] [op (enum-read enum-int-field) k])
                          (gen/tuple (gen/elements comparison-operators) (gen/choose -1 4)))
        leaves [(compared :p) (compared :q) (compared :r) same-members boolean-path integer]]
    (if (zero? depth)
      (gen/one-of leaves)
      (gen/one-of (into leaves (connectives enum-bool depth))))))

;; ---------------------------------------------------------------------------
;; The nil fragment: one declared field whose binding may be nil

(def nullable-flag
  "`true`, `false`, or nil: nil is a VALUE a declared path may hold, distinct
   from the fault of a path that is not declared at all."
  (gen/elements [true false nil]))

(def nil-state
  "A state binding the nullable field `:b`."
  (gen/hash-map :b nullable-flag))

(def ^:private nullable-field
  (gen/return [:get [:var :state] :b]))

(defn nil-bool
  "Propositions over one nullable state field and the literals: comparisons
   drop out because `(< nil 3)` throws, so only the connectives that take a
   nil are drawn, `:implies` and `:not` first among them. What `evaluate` and
   the Recife lowering must agree on is the answer under boolean coercion."
  [depth]
  (if (zero? depth)
    (gen/one-of [nullable-field (gen/return true) (gen/return false)])
    (let [sub (nil-bool (dec depth))]
      (gen/one-of [nullable-field
                   (gen/return true)
                   (gen/return false)
                   (gen/fmap (fn [b] [:not b]) sub)
                   (gen/fmap (fn [a] [:and a]) sub)
                   (gen/fmap (fn [a] [:or a]) sub)
                   (gen/fmap (fn [args] (into [:and] args)) (gen/vector sub 0 3))
                   (gen/fmap (fn [args] (into [:or] args)) (gen/vector sub 0 3))
                   (gen/fmap (fn [[a b]] [:implies a b]) (gen/tuple sub sub))]))))

(defn sample
  "`n` values of `generator`, drawn deterministically from `seed`."
  [generator n seed]
  (mapv (fn [s size] (gen/generate generator size s))
        (range seed (+ seed n))
        (cycle [4 8 12 16 20 24 28 30])))
