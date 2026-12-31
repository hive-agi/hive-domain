(ns hive-domain.compat.signature
  "What a caller and a provider must agree on before their assertions can be
   compared: which name stands for which, which values pass between them, and
   which state may change.

   An assertion pair says nothing about any of it. `x <= 1` holds of every x the
   provider's type admits and of few the caller gives; `a = b` holds of any two
   names mapped onto one. So `agreement` reads both signatures and answers what
   the two obligations of `hive-domain.compat` must also state, over which
   types, and why one cannot be stated at all.

   Both contracts come canonical: `:params` a map, the result called `:result`."
  (:require [hive-domain.compat.containment :as containment]
            [hive-domain.compat.names :as names]
            [hive-domain.lower.bounds :as bounds]
            [hive-domain.expr :as expr]
            [hive-domain.old-name :as old-name]
            [hive-domain.compat.call :as call]
            [hive-domain.compat.type-ids :as type-ids]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def untyped
  "The binder type of a parameter a side declares by name alone. It names no
   schema, so it bounds nothing: a provider that says it takes any value, a
   caller that it does not say which it gives."
  :hive-domain/untyped)

;; ------------------------------------------------------------------ names

(defn- result-name-refusal
  "A parameter or a state variable named like the result, or a result left under
   a second name."
  [{:keys [params] :as contract}]
  (let [state (names/state-of contract)
        others (remove state (rest names/result-names))]
    (or (when-let [found (some #(when (contains? params %) %) names/result-names)]
          {:reason :parameter-named-like-the-result :variable found})
        (when (contains? state :result)
          {:reason :state-named-like-the-result :variable :result})
        (when-let [found (some (set (expr/variables-in (:post contract))) others)]
          {:reason :two-names-for-the-result :variable found}))))

(defn- collapsed
  "Two names of `names` that `image` sends onto one: what is said of either
   would then be said of both."
  [names image]
  (when-let [[onto found] (first (sort-by (comp str key)
                                          (filter #(next (val %)) (group-by image names))))]
    {:reason :names-mapped-together :names (vec (sort found)) :onto onto}))

(defn- like?
  "True when the ambient `x` of the caller and what `image` sends it to stand for
   one value: the old name of `n` for that of whatever `n` is mapped onto, in
   either spelling (`names/owners`), and any other for itself."
  [x required provided image]
  (let [target (image x)]
    (if (old-name/old? x)
      (and (old-name/old? target)
           (= (set (map image (names/owners required x)))
              (set (names/owners provided target))))
      (= x target))))

(defn- other-kind?
  "True when `x`, no parameter of the caller, is mapped onto a name of another
   kind: the result, an old value and a variable of the state each stand only
   for their like."
  [x required provided image]
  (let [target (image x)]
    (cond
      (= :result x) (not= :result target)
      (names/ambient? x) (not (like? x required provided image))
      :else (or (= :result target) (names/ambient? target)
                (contains? (:params provided) target)))))

(defn- mapping-refusal
  "Two names mapped onto one, or a name mapped onto one of another kind."
  [required provided image]
  (let [known (sort (names/names-of required))]
    (or (collapsed known image)
        (when-let [x (some #(when (other-kind? % required provided image) %)
                           (remove (set (keys (:params required))) known))]
          {:reason :mapped-onto-another-kind :variable x :onto (image x)}))))

;; ----------------------------------------------------------------- values

(defn- state-parameter-refusal
  "A parameter either side treats as state: its value after the call need not be
   one the caller gave, and nothing in a contract types it. The name is the
   provider's; `:old-value` is the name read as its value before the call where
   the parameter has a namespace. A parameter that itself has the name of such a
   value is refused by its own name."
  [required provided image]
  (let [given (keys (:params required))
        taken (keys (:params provided))
        state (into (names/state-of provided) (map image) (names/state-of required))
        old-values (merge (update-keys (names/old-values required) image)
                          (names/old-values provided))]
    (if-let [reserved (first (sort (filter names/reserved? (concat given taken))))]
      {:reason :parameter-in-a-reserved-namespace :parameter reserved}
      (when-let [found (first (sort (filter state (into (set taken) (map image) given))))]
        (cond-> {:reason :parameter-is-state :parameter found}
          (get old-values found) (assoc :old-value (get old-values found)))))))

(defn- given-gap
  "What is left to show for the values of one parameter to be taken: see
   `containment/gap`. A provider that declares no type takes every value. A
   caller that declares none meets only such a provider: its values are read as
   integers, and a type that takes more would be shown for integers alone."
  [tables given taken at]
  (cond
    (= untyped taken) []
    (= untyped given) nil
    :else (containment/gap [(:required tables) given] [(:provided tables) taken] at)))

(defn- parameter
  "One caller's parameter against the provider's of the name it is mapped to."
  [tables provided image [x given]]
  (let [target (image x)
        taken (get-in provided [:params target])]
    {:name x :target target :given given :taken taken
     :gap (when taken (given-gap tables given taken [:var target]))}))

(defn- containment-refusal
  "The refusal of the values of `parameter`, `given` in one type and `taken` in
   another. `:detail :recursive-type` says that one of the two names itself, so
   that only the same form on both sides would have been accepted."
  [tables parameter required provided]
  (cond-> {:reason :type-not-contained :parameter parameter
           :required required :provided provided}
    (or (containment/recursive? (:required tables) required)
        (containment/recursive? (:provided tables) provided))
    (assoc :detail :recursive-type)))

(defn- call-refusal
  "Why the provider cannot be shown to take the caller's call, or nil."
  [tables parameters provided]
  (let [reached (set (map :target parameters))]
    (or (some (fn [{:keys [name taken]}]
                (when-not taken {:reason :parameter-not-taken :parameter name}))
              parameters)
        (when-let [x (first (sort (remove reached (keys (:params provided)))))]
          {:reason :parameter-not-given :parameter x})
        (some (fn [{:keys [name given taken gap]}]
                (when-not gap (containment-refusal tables name given taken)))
              parameters))))

(defn- answer-gap
  "What is left to show for the provider's answers to be ones the caller
   asked for; nil when it cannot be shown."
  [tables required provided]
  (let [wanted (:output required)
        answered (:output provided)]
    (cond
      (nil? wanted) []
      (nil? answered) nil
      :else (containment/gap [(:provided tables) answered] [(:required tables) wanted]
                             [:var :result]))))

(defn- changed-by
  "What a call may change by the `:frame` of a contract or by its `:effect`,
   which may assign a name the frame leaves out."
  [{:keys [frame effect]}]
  (into (set frame) (when (map? effect) (keys effect))))

(defn- frame-refusal
  "Why the provider may change state the caller holds unchanged, or nil. A
   caller without a `:frame` holds nothing."
  [required provided image]
  (when-let [frame (:frame required)]
    (if (:frame provided)
      (when-let [outside (seq (remove (set (map image frame)) (changed-by provided)))]
        {:reason :frame-not-contained :variables (vec (sort-by str outside))})
      {:reason :frame-not-declared})))

(defn- answer-refusal [tables [required provided] image gap]
  (or (when-not gap
        (containment-refusal tables :result (:output required) (:output provided)))
      (frame-refusal required provided image)))

;; -------------------------------------------------------------- agreement

(defn- typed
  "The provided name -> the type id under `side` for each of `parameters`."
  [side parameters]
  (into {} (comp (filter side) (map (juxt :target side))) parameters))

(defn- answer-types
  "The types the answer is read under, and those it is held against. The
   precondition's half shows that every value given is one the provider takes,
   so a parameter has both types, and the caller's is the narrower when it lies
   within the other as it stands."
  [tables parameters required provided]
  (let [{within true beyond false} (group-by #(= [] (:gap %)) parameters)
        result (fn [params side] (cond-> params (:output side) (assoc :result (:output side))))]
    {:reads [{:types (:required tables) :params (typed :given within)}
             {:types (:provided tables) :params (result (typed :taken beyond) provided)}]
     :against [{:types (:provided tables) :params (typed :taken within)}
               {:types (:required tables) :params (result (typed :given beyond) required)}]}))

(defn- members-of
  "Path -> members of every closed finite type `tables` give a name."
  [tables]
  (into {} (mapcat (fn [{:keys [types params]}]
                     (bounds/encodings types params (mapv vector (sort (keys params))))))
        tables))

(defn- with-coding
  "`half` with the `:encodings` its names are lowered under and, by name, what
   is `:assumed` of them. Both sides may name a member the other's type does
   not have, so the members of both are coded, and the assumption says which of
   them the value can be."
  [{:keys [reads against] :as half}]
  (let [other (members-of against)]
    (reduce-kv (fn [half [x :as path] own]
                 (let [all (vec (distinct (concat (get other path) own)))]
                   (cond-> (assoc-in half [:encodings path] all)
                     (< (count own) (count all))
                     (assoc-in [:assumed x] [:in [:var x] (set own)]))))
               (assoc half :encodings {} :assumed {})
               (members-of reads))))

(defn- tables-of
  "The type table each side is read in: its own, over the other side's."
  [required provided]
  {:required (merge (:types provided) (:types required))
   :provided (merge (:types required) (:types provided))})

(defn undefined-types
  "The type ids the parameters and the result of the two contracts are made of
   and neither side defines, sorted."
  [required provided]
  (let [tables (tables-of required provided)
        undefined (fn [side {:keys [params output]}]
                    (->> (cons output (vals params))
                         (remove #{nil untyped})
                         (mapcat #(type-ids/undefined (get tables side) %))))]
    (vec (sort (set (concat (undefined :required required)
                            (undefined :provided provided)))))))

(defn unframed
  "The state names, in the provider's vocabulary, that the caller's postcondition
   reads and the provider's `:frame` and `:effect` leave out, sorted. The provider
   does not change them; the post half does not assume it."
  [required provided image]
  (when (:frame provided)
    (let [changed (changed-by provided)
          outside? #(not (or (= :result %) (names/ambient? %) (contains? changed %)
                             (contains? (:params provided) %)))]
      (into [] (comp (map image) (filter outside?) (distinct))
            (sort (expr/variables-in (:post required)))))))

(defn paths-stated
  "The paths `expression` reads with its quantifiers expanded, as the lowering
   reads it: `[:get x k]` under a quantifier that binds k is a path of x for every
   value of k. None for an expression that cannot be expanded, which
   `expr/ansatz-refusal` refuses."
  [expression]
  (expr/read-paths (expr/unrolled expression)))

(defn field-refusal
  "The refusal of the fields among `paths` of a name that none of the tables
   `reads` gives a type, or nil. Such a name stands for an integer, which has no
   fields, and nothing says what the field of another value holds."
  [paths reads]
  (let [typed? (fn [[x]] (some (fn [{:keys [types params]}] (contains? types (get params x))) reads))]
    (when-let [fields (seq (filter #(and (next %) (not (typed? %))) paths))]
      {:reason :path-not-an-integer :paths (vec fields)})))

(defn- unclear-refusal
  "A name of one `:side` whose role that side does not make clear
   (`names/canonical-pair`), in the names of that side."
  [required provided]
  (some (fn [[side contract]]
          (when-let [found (names/unclear contract)] (assoc found :side side)))
        [[:required required] [:provided provided]]))

(defn- reserved-type-refusal
  "The refusal of a side whose `:types` define the id `untyped`, or nil: what it
   is bound to would be taken for a name without a type."
  [required provided]
  (when (some #(contains? (:types %) untyped) [required provided])
    {:reason :reserved-type-id :type untyped}))

(defn- effect-refusal
  "The refusal of a side whose `:effect` is not a map from name to value, or nil:
   it does not say what the call assigns."
  [required provided]
  (some (fn [[side {:keys [effect]}]]
          (when-not (or (nil? effect) (map? effect))
            {:reason :effect-not-a-map :side side}))
        [[:required required] [:provided provided]]))

(defn- shared-refusal
  "Why neither half can be stated, or nil. A side that is wrong in itself is told
   first. A parameter that is state comes before a name whose role is not clear:
   what the map between the names does can be judged only when the roles are
   known."
  [required provided image]
  (or (reserved-type-refusal required provided)
      (effect-refusal required provided)
      (result-name-refusal required)
      (result-name-refusal provided)
      (state-parameter-refusal required provided image)
      (unclear-refusal required provided)
      (mapping-refusal required provided image)
      (when-let [id (first (undefined-types required provided))]
        {:reason :undefined-type :type id})))

(defn agreement
  "What the `:pre` and the `:post` half between `required` and `provided` must
   state beside their assertions: what is `:owed` with the conclusion, what is
   `:assumed` with the premise (by name), the tables its names are read under
   (`:reads`), their `:encodings`, and the `:refusal` of a half that cannot be
   stated. `image` is a required name -> the provided name it stands for. A
   type id one side does not define is read in the other's `:types`; one that
   neither defines is refused, and so is a caller known to make no call."
  [required provided image]
  (let [tables (tables-of required provided)
        parameters (mapv #(parameter tables provided image %)
                         (sort-by key (:params required)))
        answered (answer-gap tables required provided)
        shared (shared-refusal required provided image)]
    {:pre (with-coding
           {:owed (into [] (mapcat :gap) parameters)
            :reads [{:types (:required tables) :params (typed :given parameters)}]
            :against [{:types (:provided tables) :params (typed :taken parameters)}]
            :refusal (or shared
                         (when (call/impossible? (assoc required :types (:required tables)))
                           {:reason :no-possible-call})
                         (call-refusal tables parameters provided))})
     :post (with-coding
            (merge (answer-types tables parameters required provided)
                   {:owed (vec answered)
                    :refusal (or shared
                                 (answer-refusal tables [required provided] image
                                                 answered))}))}))
