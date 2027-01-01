(ns hive-domain.lower.boolterm
  "Lower a Boolean operator application used as a VALUE (an operand of `:=` or
   `:not=`, or the element of `:in`) into an Ansatz proposition over the
   existing `:boolean` encoding (`[false true]` coded `0..1`).

   The portable expression language lets a proposition-sorted application
   stand where a value is compared: `[:= [:not x] true]`, `[:= [:or a b] c]`,
   `[:in [:and a b] #{true false}]`. The lowering states such an equality as
   the proposition it means (`p` iff `q`), a disequality as `p` xor `q`, and a
   membership as `p`, `Not p`, truth or falsity according to which boolean
   members the set holds. The proposition lowering is passed in so every
   Boolean decision (literal, encoded path, application) stays in one place.")

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def truth
  "A closed proposition that holds, in the surface form Ansatz reads."
  (list '= 'Int 0 0))

(def falsity
  "A closed proposition that does not hold."
  (list '= 'Int 0 1))

(def proposition-operators
  "Operators whose application denotes a proposition (a Boolean value): these
   may stand in an operand position of `:=`/`:not=` or as the `:in` element."
  #{:= :not= :< :<= :> :>= :and :or :not :implies :in})

(defn proposition-application?
  "True for an application of a proposition-sorted operator."
  [expression]
  (and (vector? expression)
       (contains? proposition-operators (first expression))))

(defn negate
  "The surface negation of the proposition `p`, simplifying the closed
   literals and a double negation."
  [p]
  (cond
    (= p truth) falsity
    (= p falsity) truth
    (and (seq? p) (= 'Not (first p))) (second p)
    :else (list 'Not p)))

(defn- as-proposition
  "`expression` lowered as a proposition by `proposition`."
  [expression proposition]
  (proposition expression))

(defn- lowered-pair
  "The lowered propositions of `args`, or the first refusal."
  [args proposition]
  (let [lowered (mapv #(as-proposition % proposition) args)]
    (if-let [failure (first (filter map? lowered))]
      failure
      lowered)))

(defn equality
  "`=` of two Boolean-valued expressions as the proposition they are equal
   (iff), or the first refusal. A closed `true`/`false` is absorbed; a
   proposition equal to another is a tautology."
  [args proposition]
  (let [lowered (lowered-pair args proposition)]
    (if (map? lowered)
      lowered
      (let [[a b] lowered]
        (cond
          (= a b) truth
          (= a truth) b
          (= a falsity) (negate b)
          (= b truth) a
          (= b falsity) (negate a)
          (= a (negate b)) falsity
          (= b (negate a)) falsity
          :else (list 'And (list '=> a b) (list '=> b a)))))))

(defn inequality
  "`not=` of two Boolean-valued expressions as the proposition they differ
   (xor: one holds exactly when the other does not), or the first refusal. A
   closed `true`/`false` is absorbed; a proposition compared with itself is
   falsity, one compared with its negation truth."
  [args proposition]
  (let [lowered (lowered-pair args proposition)]
    (if (map? lowered)
      lowered
      (let [[a b] lowered]
        (cond
          (= a b) falsity
          (= a truth) (negate b)
          (= a falsity) b
          (= b truth) (negate a)
          (= b falsity) a
          (= a (negate b)) truth
          (= b (negate a)) truth
          :else (list 'And (list '=> a (negate b)) (list '=> (negate b) a)))))))

(defn membership
  "`[:in value members]` for a Boolean-valued `value` and a literal set
   `members`: `value` (true is a member), `(Not value)` (false is), `truth`
   (both are) or `falsity` (neither is). A non-set is refused
   `:membership-outside-a-literal-set`."
  [value members-literal proposition]
  (cond
    (not (set? members-literal))
    {:status :unsupported :reason :membership-outside-a-literal-set}

    :else
    (let [p (as-proposition value proposition)]
      (if (map? p)
        p
        (let [has-true (contains? members-literal true)
              has-false (contains? members-literal false)]
          (cond
            (and has-true has-false) truth
            has-true p
            has-false (negate p)
            :else falsity))))))
