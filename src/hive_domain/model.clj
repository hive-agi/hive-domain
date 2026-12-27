(ns hive-domain.model
  "Lower a compiled machine into a hive-recife ModelSpec and check it.

   A machine's TRANSITIONS are the consumer's: `:handler` is a symbol this
   library never resolves. So the recife components are produced by an injected
   `:components` function, and a spec with none is reported `:skip` — an unrun
   check is never returned as a pass.

   hive-recife is resolved lazily, so this namespace loads on any classpath.")

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private recife-check
  (delay (try (requiring-resolve 'hive-recife.core/check!)
              (catch Throwable _ nil))))

(defn plan
  "The component-builder plan a compiled machine carries: its state type, its
   commands resolved to operation methods, and its invariant/liveness
   predicates."
  [compiled-machine]
  (get-in compiled-machine [:recife :plan]))

(defn model-spec
  "A hive-recife ModelSpec for `compiled-machine`.

   `:components` is a function from the machine's `plan` to a sequence of recife
   components; without it the spec keeps the empty component vector."
  ([compiled-machine] (model-spec compiled-machine nil))
  ([compiled-machine {:keys [components]}]
   (let [draft (get-in compiled-machine [:recife :model-spec-draft])]
     (cond-> draft
       components (assoc :components (vec (components (plan compiled-machine))))))))

(defn checkable?
  "True when a spec carries components to check."
  [spec]
  (boolean (seq (:components spec))))

(defn check!
  "Model-check one compiled machine. Returns a hive-recife ModelCheckResult.

   `:components` builds the recife components, `:check-fn` overrides
   hive-recife's `check!`, and `:run-fn` is passed through to it. Returns
   `:skip` with a reason when no components were built or no checker resolved."
  ([compiled-machine] (check! compiled-machine nil))
  ([compiled-machine {:keys [components check-fn run-fn]}]
   (let [spec (model-spec compiled-machine {:components components})
         machine (:name spec)]
     (if-not (checkable? spec)
       {:status :skip :details {:reason :no-components :machine machine}}
       (if-let [check (or check-fn @recife-check)]
         (if run-fn (check spec run-fn) (check spec))
         {:status :skip
          :details {:reason :hive-recife-absent :machine machine}})))))

(defn check-all!
  "Check every machine in a compiled artifact. Returns machine id to result."
  ([artifact] (check-all! artifact nil))
  ([artifact options]
   (into {}
         (map (fn [[id machine]] [id (check! machine options)]))
         (:machines artifact))))
