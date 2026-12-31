(ns hive-domain.checker
  "One port over the ways a machine is checked, each with a DECLARED strength.

   A checker is a keyword plus two multimethod methods: `check-machine-with`
   runs it, `strength` says what its `:holds` means. Both live in the checker's
   own namespace. A checker that declares no strength cannot answer: every
   verdict is built by `answer`, which takes `(strength <its keyword>)`, so the
   registration is only complete when the strength is there too — a keyword
   with a method and no strength throws rather than answering under an assumed
   meaning.

   These checkers are NOT equal in strength, and that is the point of the
   port: a kernel proof holds for every integer while a model check holds for
   the states it enumerated, only TLC answers liveness, only the kernel leaves
   a certificate. The strength record states which, as data, beside every
   verdict, so no caller has to guess it from the checker's name.

   REQUEST (a map):

     :checker     the checker keyword
     :machine     the compiled artifact `hive-domain.core/compile-domain`
                  answers — the form today's provers take
     :machine-id  one machine of that artifact (:ansatz defaults to every
                  obligation, :tlc requires it)
     :properties  the ids to check: obligation ids for :ansatz, law ids for
                  :tlc; absent, every id the checker has is checked, and an
                  id it does not have is `:not-proven`
     plus the checker's own options (`:ports`, `:store`, `:class-dir`)

   VERDICT (one shape for every checker):

     {:checker kw :ok? bool
      :verdict :holds | :violated | :not-proven | :unavailable | :error
      :strength <map> :results [{:id kw :verdict .. :detail str}] :detail str}

   `:ok?` is true only when every requested property is `:holds`, so an
   unavailable tool and an unknown checker are never a pass. `:not-proven` is
   the honest answer of a checker that ran and did not close the property; only
   a checker that could not run at all answers `:unavailable`.

   A property may hold only under assumptions the answer does not discharge.
   Then the answer names them under `:assumes-unproven`, is `:not-proven` and
   not `:ok?`, although the rows it has are `:holds`."
  (:require [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def verdicts
  "The closed set of verdicts a result may carry."
  #{:holds :violated :not-proven :unavailable :error})

(def Strength
  "What a checker's `:holds` means. `:fragment` is the one-line statement of
   the fragment it does and does not reach."
  [:map {:closed true}
   [:bounded? :boolean]
   [:liveness? :boolean]
   [:trace? :boolean]
   [:certificate? :boolean]
   [:fragment :string]])

(def Result
  "One requested property and what the checker answered for it."
  [:map {:closed true}
   [:id :keyword]
   [:verdict (into [:enum] (sort verdicts))]
   [:detail {:optional true} :string]])

(def Verdict
  "What `check-machine-with` answers."
  [:map {:closed true}
   [:checker {:optional true} :keyword]
   [:ok? :boolean]
   [:verdict (into [:enum] (sort verdicts))]
   [:strength :map]
   [:results [:vector Result]]
   [:assumes-unproven {:optional true} [:vector :keyword]]
   [:detail {:optional true} :string]])

(defmulti check-machine-with
  "Check `request`'s machine with `(:checker request)`.

   Dispatching on a keyword with no method is `:error` with `:ok? false`: an
   unknown checker is never a pass."
  (fn [request] (:checker request)))

(defmulti strength
  "The declared meaning of checker `checker`'s `:holds`, as data.

   `:default` throws: a checker without a declared strength must not answer."
  identity)

(defmethod strength :default
  [checker]
  (throw (ex-info (str "checker " (pr-str checker) " declares no strength;"
                       " a checker is a method AND a strength")
                  {:error ::undeclared-strength :checker checker})))

(defmethod check-machine-with :default
  [{:keys [checker]}]
  {:checker checker
   :ok? false
   :verdict :error
   :strength {}
   :results []
   :detail (str "unknown checker " (pr-str checker))})

(defn result
  "One result row of property `id`."
  ([id verdict] (result id verdict nil))
  ([id verdict detail]
   (cond-> {:id id :verdict verdict} detail (assoc :detail detail))))

(defn- verdict-of
  "The verdict of a whole answer: a violation outranks a request error, which
   outranks a gap, which outranks holding."
  [results]
  (let [found (into #{} (map :verdict) results)]
    (cond
      (contains? found :violated) :violated
      (contains? found :error) :error
      (contains? found :not-proven) :not-proven
      (contains? found :holds) :holds
      :else :error)))

(defn answer
  "The verdict of `checker` (running under its `strength`) over `results`, with
   the `detail` of the run as a whole. `:ok?` is true only when there is a
   result and every one of them is `:holds`."
  [checker strength results detail]
  (let [results (vec results)]
    {:checker checker
     :ok? (boolean (and (seq results) (every? (comp #{:holds} :verdict) results)))
     :verdict (verdict-of results)
     :strength strength
     :results results
     :detail detail}))

(defn resting-on
  "`verdict`, when its rows hold only under the properties `ids` that it does
   not establish: they are named under `:assumes-unproven`, `:ok?` is false and
   `:holds` becomes `:not-proven`. `verdict` itself when `ids` is empty."
  [verdict ids]
  (if (empty? ids)
    verdict
    (cond-> (assoc verdict :ok? false :assumes-unproven (vec ids))
      (= :holds (:verdict verdict)) (assoc :verdict :not-proven))))

(defn unavailable
  "The verdict of a checker that could not run at all, and why."
  [checker strength reason]
  {:checker checker
   :ok? false
   :verdict :unavailable
   :strength strength
   :results []
   :detail reason})

(defn failure
  "The verdict of a run that gave no per-property answer at all."
  [checker strength verdict detail]
  {:checker checker
   :ok? false
   :verdict verdict
   :strength strength
   :results []
   :detail detail})

(m/=> result [:function [:=> [:cat :keyword [:enum :holds :violated :not-proven]]
                         Result]
              [:=> [:cat :keyword [:enum :holds :violated :not-proven] :string]
                   Result]])
(m/=> answer [:=> [:cat :keyword Strength [:sequential Result] :string] Verdict])
(m/=> resting-on [:=> [:cat Verdict [:sequential :keyword]] Verdict])
(m/=> unavailable [:=> [:cat :keyword Strength :string] Verdict])
(m/=> failure [:=> [:cat :keyword Strength [:enum :unavailable :error] :string]
                   Verdict])
