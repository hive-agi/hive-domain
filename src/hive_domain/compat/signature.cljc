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
            [hive-domain.expr :as expr]))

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

(defn- own-image
  "The only name the ambient `x` can stand for: `:old/n` is the old value of
   whatever `:n` is mapped onto."
  [x image]
  (if (= "old" (namespace x))
    (keyword "old" (name (image (keyword (name x)))))
    x))

(defn- other-kind?
  "True when `x`, no parameter of the caller, is mapped onto a name of another
   kind: the result, an old value and a variable of the state each stand only
   for their like."
  [x image provided]
  (let [target (image x)]
    (cond
      (= :result x) (not= :result target)
      (names/ambient? x) (not= target (own-image x image))
      :else (or (= :result target) (names/ambient? target)
                (contains? (:params provided) target)))))

(defn- naming-refusal [required provided image]
  (let [known (sort (names/names-of required))]
    (or (result-name-refusal required)
        (result-name-refusal provided)
        (collapsed known image)
        (when-let [x (some #(when (other-kind? % image provided) %)
                           (remove (set (keys (:params required))) known))]
          {:reason :mapped-onto-another-kind :variable x :onto (image x)}))))

;; ----------------------------------------------------------------- values

(defn- state-parameter-refusal
  "A parameter either side treats as state: its value after the call need not be
   one the caller gave, and nothing in a contract types it. The name is the
   provider's."
  [required provided image]
  (let [params (into (set (keys (:params provided))) (map image) (keys (:params required)))
        state (into (names/state-of provided) (map image) (names/state-of required))]
    (when-let [found (first (sort (filter state params)))]
      {:reason :parameter-is-state :parameter found})))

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

(defn- call-refusal
  "Why the provider cannot be shown to take the caller's call, or nil."
  [parameters provided]
  (let [reached (set (map :target parameters))]
    (or (some (fn [{:keys [name taken]}]
                (when-not taken {:reason :parameter-not-taken :parameter name}))
              parameters)
        (when-let [x (first (sort (remove reached (keys (:params provided)))))]
          {:reason :parameter-not-given :parameter x})
        (some (fn [{:keys [name given taken gap]}]
                (when-not gap
                  {:reason :type-not-contained :parameter name
                   :required given :provided taken}))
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

(defn- frame-refusal
  "Why the provider may change state the caller holds unchanged, or nil. A
   caller without a `:frame` holds nothing."
  [required provided image]
  (when-let [frame (:frame required)]
    (if-let [changed (:frame provided)]
      (when-let [outside (seq (remove (set (map image frame)) changed))]
        {:reason :frame-not-contained :variables (vec (sort outside))})
      {:reason :frame-not-declared})))

(defn- answer-refusal [required provided image gap]
  (or (when-not gap
        {:reason :type-not-contained :parameter :result
         :required (:output required) :provided (:output provided)})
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

(defn agreement
  "What the `:pre` and the `:post` half between `required` and `provided` must
   state beside their assertions: what is `:owed` with the conclusion, what is
   `:assumed` with the premise (by name), the tables its names are read under
   (`:reads`), their `:encodings`, and the `:refusal` of a half that cannot be
   stated. `image` is a required name -> the provided name it stands for. A
   type id one side does not define is read in the other's `:types`."
  [required provided image]
  (let [tables {:required (merge (:types provided) (:types required))
                :provided (merge (:types required) (:types provided))}
        parameters (mapv #(parameter tables provided image %)
                         (sort-by key (:params required)))
        answered (answer-gap tables required provided)
        naming (or (naming-refusal required provided image)
                   (state-parameter-refusal required provided image))]
    {:pre (with-coding
           {:owed (into [] (mapcat :gap) parameters)
            :reads [{:types (:required tables) :params (typed :given parameters)}]
            :against [{:types (:provided tables) :params (typed :taken parameters)}]
            :refusal (or naming (call-refusal parameters provided))})
     :post (with-coding
            (merge (answer-types tables parameters required provided)
                   {:owed (vec answered)
                    :refusal (or naming (answer-refusal required provided image answered))}))}))
