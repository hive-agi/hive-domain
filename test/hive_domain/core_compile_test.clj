(ns hive-domain.core-compile-test
  "Properties of the compile pipeline's pure stages: the CompileContext they
   thread, the per-kind law fields, the flat single-method view and the report
   selectors."
  (:require [clojure.test :refer [deftest is]]
            [clojure.walk :as walk]
            [clojure.test.check.generators :as gen]
            [hive-domain.core :as domain]
            [hive-domain.examples.bazaar :as bazaar]
            [hive-domain.facet :as facet]
            [hive-test.trifecta :refer [deftrifecta]]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; The stages are private to hive-domain.core; bind them here as values so the
;; trifecta facets can name them.
(def ^:private law-runtime @#'domain/law-runtime)
(def ^:private flat-projection @#'domain/flat-projection)
(def ^:private ids-where @#'domain/ids-where)

(def ^:private gen-law
  (gen/let [kind (gen/elements [:relation :invariant :liveness :leads-to
                                :always-eventually])
            antecedent (gen/elements [nil [:= 1 1]])]
    (cond-> {:kind kind :assert [:= 1 1]}
      antecedent (assoc :when antecedent))))

(deftrifecta a-leads-to-keeps-its-antecedent-every-other-law-a-predicate
  hive-domain.core-compile-test/law-runtime
  {:apply? true
   :gen (gen/fmap (fn [law] [law (:assert law)]) gen-law)
   :pred (fn [fields]
           (or (= #{:antecedent} (set (keys fields)))
               (fn? (get-in fields [:runtime :predicate]))))
   :num-tests 100})

(def ^:private gen-signature
  (gen/vector (gen/elements [:t/a :t/b :t/c]) 1 3))

(deftrifecta a-single-method-keeps-its-flat-shape
  hive-domain.core-compile-test/flat-projection
  {:gen (gen/fmap (fn [signature] {:signature signature :output :t/a :doc "x"})
                  gen-signature)
   :pred (fn [flat]
           (and (= :t/a (:output flat))
                (not (contains? flat :doc))
                (not= (contains? flat :input) (contains? flat :signature))))
   :num-tests 100})

(deftrifecta ids-where-keeps-the-ids-of-matching-entries
  hive-domain.core-compile-test/ids-where
  {:apply? true
   :gen (gen/fmap (fn [flags]
                    [:sample (into (sorted-map)
                                   (map-indexed
                                    (fn [i flag]
                                      [i (cond-> {:id i} flag (assoc :sample true))]))
                                   flags)])
                  (gen/vector gen/boolean 0 6))
   :pred vector?
   :num-tests 100})

(defn- erase-fns
  "`value` with every function replaced by `:fn` and every Malli schema by its
   form, so freshly built closures and schemas compare equal."
  [value]
  (walk/postwalk #(cond (m/schema? %) (m/form %)
                        (fn? %) :fn
                        :else %)
                 value))

(deftest compile-context-is-a-valid-compile-context
  (let [ctx (#'domain/compile-context (domain/validate! bazaar/spec)
                                      (facet/select nil))]
    (is (m/validate domain/CompileContext ctx))
    (is (= {} (:compiled ctx)))))

(deftest compiling-sections-fills-every-section-in-order
  (let [ctx (#'domain/compile-sections
             (#'domain/compile-context (domain/install! bazaar/spec)
                                       (facet/select nil)))]
    (is (m/validate domain/CompileContext ctx))
    (is (= #{:types :laws :operations :machines} (set (keys (:compiled ctx)))))
    (is (= (erase-fns (domain/compile-domain bazaar/spec))
           (erase-fns (#'domain/compiled-artifact ctx))))))

(deftest a-section-compiled-before-what-it-reads-is-refused
  ;; Operations read the compiled laws and machines read laws and operations.
  ;; A context missing them must not compile a silently smaller section (nil
  ;; relations, dropped facets); compiling out of order is refused.
  (let [fresh (#'domain/compile-context (domain/install! bazaar/spec)
                                        (facet/select nil))
        stage (fn [section] (some #(when (= section (first %)) %)
                                  @#'domain/section-compilers))]
    (doseq [section [:operations :machines]]
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"before the sections it reads"
                            (#'domain/compile-section fresh (stage section)))
          (str section " compiled on an empty context")))
    (is (map? (#'domain/compile-section fresh (stage :types))))
    (is (map? (#'domain/compile-section fresh (stage :laws))))))
