(ns hive-domain.law-role-property-test
  "Over generated laws: the names of the parameters never change a verdict, and
   no false law is kept.

   A law is generated over ROLES (`[:read :state 0]`), and written down under
   generated names. `meant` evaluates the roles directly and shares no code
   with the library, so it says what the author meant whatever the names are."
  (:require [clojure.test :refer [is]]
            [clojure.test.check.clojure-test :refer [defspec]]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]
            [hive-domain.certificate :as certificate]
            [hive-domain.core :as domain]
            [hive-domain.expr :as expr]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; --- laws over roles ---------------------------------------------------------------

(defn- meant
  "Whether `form` holds where each role has the flag `flags` gives it."
  [flags form]
  (if (boolean? form)
    form
    (let [[op a b] form
          value #(meant flags %)]
      (case op
        :read (get flags a)
        := (= (value a) (value b))
        :not (not (value a))
        :and (and (value a) (value b))
        :or (or (value a) (value b))
        :implies (or (not (value a)) (value b))))))

(defn- reads
  "The roles the `forms` read."
  [& forms]
  (into #{} (keep #(when (and (vector? %) (= :read (first %))) (second %)))
        (tree-seq vector? seq (vec forms))))

(defn- written
  "`form` as an expression, the reads of a role spread over its `names`."
  [names form]
  (cond
    (boolean? form) form
    (= :read (first form)) (let [[_ role position] form
                                 standing (get names role)]
                             [:get [:var (nth standing (mod position (count standing)))] :flag])
    :else (into [(first form)] (map #(written names %)) (rest form))))

(defn- gen-form [roles]
  (let [read-role (gen/fmap (fn [[role position]] [:read role position])
                            (gen/tuple (gen/elements roles) (gen/choose 0 1)))
        term (gen/one-of [read-role gen/boolean])]
    (gen/recursive-gen
     (fn [inner]
       (gen/one-of [(gen/fmap #(vector :not %) inner)
                    (gen/fmap (fn [[op a b]] [op a b])
                              (gen/tuple (gen/elements [:and :or :implies]) inner inner))]))
     (gen/fmap (fn [[a b]] [:= a b]) (gen/tuple read-role term)))))

(defn- gen-names
  "One name for a role, or now and then two, of `pool`."
  [pool]
  (gen/frequency [[4 (gen/fmap vector (gen/elements pool))]
                  [1 (gen/vector-distinct (gen/elements pool) {:num-elements 2})]]))

;; --- specs ---------------------------------------------------------------------------

(def ^:private flag [:get [:var :state] :flag])
(def ^:private flag-type [:map {:closed true} [:flag :boolean]])

(defn- spec
  "A machine that sets a flag, under either input, with the law `:f/law`."
  [input-type law]
  {:domain/id :f/v1
   :types {:f/state flag-type :f/in flag-type}
   :laws {:f/law law}
   :machines {:f/m {:state :f/state :initial {:flag false} :invariants [] :liveness []
                    :terminal [:= flag true]
                    :transitions {:f/set {:id :f/set :state :f/state :input input-type
                                          :input-domain [{:flag false} {:flag true}]
                                          :guard [:= flag false]
                                          :updates {:flag true}}}}}})

(defn- law
  "The law of `kind` claiming `form` under `premise` (nil for none), each role
   under its `names` and declared with its type in `types`."
  [kind types names premise form]
  (cond-> {:kind kind
           :params (into {} (for [[role standing] names, parameter standing]
                              [parameter (types role)]))
           :assert (written names form)}
    premise (assoc :when (written names premise))))

(defn- holds? [premise form flags]
  (or (and (some? premise) (not (meant flags premise))) (meant flags form)))

(defn- outcome
  "The set of reasons `check` refuses the spec for, or whether the certificate
   of the machine keeps the law: `:kept` or `:broken`."
  [spec]
  (let [{:keys [errors]} (domain/check spec)]
    (if (seq errors)
      (into #{} (map :reason) errors)
      (try (certificate/generate (certificate/machine-view spec :f/m) {:mutants? false})
           :kept
           (catch clojure.lang.ExceptionInfo e
             (if (:witness (ex-data e)) :broken (throw e)))))))

(def ^:private parameter-reasons
  #{:law-parameter-ambiguous :law-param-type-differs :law-parameter-shared
    :unknown-variable})

(defn- refused-names? [found]
  (and (set? found) (boolean (some parameter-reasons found))))

(defn- sound?
  "Whether `found` agrees with `kept?`, the oracle: a refusal claims nothing."
  [found kept?]
  (or (set? found) (= found (if kept? :kept :broken))))

;; --- the properties ------------------------------------------------------------------

(def ^:private gen-machine-law
  (gen/let [kind (gen/elements [:invariant :liveness :leads-to :always-eventually])
            names (gen-names [:state :s :input :output :arg0 :s/x])
            premise (if (= :leads-to kind)
                      (gen-form [:state])
                      (gen/one-of [(gen/return nil) (gen-form [:state])]))
            form (gen-form [:state])]
    {:kind kind :names {:state names} :premise premise :form form}))

(defspec the-name-of-the-state-never-changes-a-machine-law 300
  (prop/for-all [{:keys [kind names premise form]} gen-machine-law]
    (let [listed (fn [names]
                   (assoc-in (spec :f/in (law kind {:state :f/state} names premise form))
                             [:machines :f/m (if (= :invariant kind) :invariants :liveness)]
                             [:f/law]))
          named (listed names)
          plain (listed {:state [:state]})]
      (if (= 1 (count (:state names)))
        (and (= (domain/normalize plain) (domain/normalize named))
             (= (outcome plain) (outcome named))
             (or (not= :invariant kind)
                 (sound? (outcome named)
                         (every? #(holds? premise form {:state %}) [false true]))))
        (= #{:law-parameter-ambiguous} (outcome named))))))

(def ^:private gen-step-law
  (gen/let [one-type? gen/boolean
            ;; with one type the names :state and :input ARE the roles, so
            ;; neither is offered to the other role
            state (gen-names (cond-> [:state :s :a :arg0] (not one-type?) (conj :input)))
            input (gen-names (cond-> [:input :i :b :output] (not one-type?) (conj :state)))
            premise (gen/one-of [(gen/return nil) (gen-form [:state :input])])
            form (gen-form [:state :input])]
    {:one-type? one-type? :names {:state state :input input} :premise premise :form form}))

(defn- plain-names?
  "Whether each role has the one name every reader accepts: its own or, with
   two types, any name that is no role of a step or a method."
  [one-type? names]
  (every? (fn [[role [parameter & more]]]
            (and (nil? more)
                 (or (= role parameter)
                     (and (not one-type?) (contains? #{:s :a :i :b} parameter)))))
          names))

(defspec a-step-law-is-refused-or-means-what-its-author-meant 500
  (prop/for-all [{:keys [one-type? names premise form]}
                 ;; one name for both roles is one parameter, not two
                 (gen/such-that #(apply distinct? (apply concat (vals (:names %))))
                                gen-step-law 100)]
    (let [types {:state :f/state :input (if one-type? :f/state :f/in)}
          step-law (law :relation types names premise form)
          found (outcome (spec (:input types)
                               (assoc step-law :checked-on {:transition :f/set})))
          read-variables (into #{} (mapcat expr/variables-in) [(:when step-law) (:assert step-law)])
          ;; a name only a method binds stands for nothing here until it is read
          idle? #(and (#{:arg0 :output} %) (not (read-variables %)))
          standing (into {} (for [role (reads premise form)]
                              [role (vec (remove idle? (get names role)))]))]
      (and (sound? found (every? #(holds? premise form {:state false :input %}) [false true]))
           ;; every name plain: accepted; a role read under one that is not: refused
           (or (not (plain-names? one-type? names)) (not (refused-names? found)))
           (or (plain-names? one-type? standing) (refused-names? found))))))

(def ^:private gen-method-law
  (gen/let [roles (gen/elements [[:input :output] [:arg0 :arg1] [:input]])
            checked? gen/boolean
            premise (gen/one-of [(gen/return nil) (gen-form roles)])
            form (gen-form roles)]
    {:roles roles :checked? checked? :premise premise :form form}))

(defspec the-law-of-a-method-is-read-as-written-whoever-else-checks-it 300
  (prop/for-all [{:keys [roles checked? premise form]} gen-method-law]
    (let [own (into {} (map (juxt identity vector)) roles)
          two? (= [:arg0 :arg1] roles)
          written-law (cond-> (law :relation (constantly :f/in) own premise form)
                        checked? (assoc :checked-on {:transition :f/set}))
          named (assoc (spec :f/in written-law)
                       :operations {:f/op {:input (if two? [:f/in :f/in] :f/in)
                                           :output :f/in :law :f/law}})
          artifact (domain/compile-unchecked (domain/normalize named))
          relation (get-in artifact [:operations :f/op :methods 0 :runtime :relation])
          obligation (get-in artifact [:laws :f/law :ansatz :obligation])
          found (outcome named)]
      (and (every? (fn [[a b]]
                     (let [flags (zipmap roles [a b])
                           kept? (holds? premise form flags)
                           [x y] [{:flag a} {:flag b}]]
                       (and (= kept? (if two? (relation [x y] x) (relation x y)))
                            ;; what the kernel is asked to prove
                            (= kept? (expr/holds? obligation
                                                  (zipmap roles [x y]))))))
                   (for [a [false true] b [false true]] [a b]))
           ;; a law the transition checks too is refused when it reads what a
           ;; step has not
           (or (not checked?) (empty? (disj (reads premise form) :input))
               (refused-names? found))
           (or (not checked?) (not= [:input] roles)
               (sound? found (every? #(holds? premise form {:input %}) [false true])))))))
