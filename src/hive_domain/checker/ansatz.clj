(ns hive-domain.checker.ansatz
  "The `:ansatz` checker: today's kernel proving path behind the port.

   `proof/discharge` is called unchanged, over the artifact the request
   carries, and its per-obligation status is translated into a verdict. Nothing
   about the path moves: the same lowering (`hive-domain.lower.inductive` ->
   `hive-domain.lower.ansatz`), the same kernel (`hive-ansatz.ports/prove!`),
   the same re-verification of the stored artifact before anything counts as
   `:proven`.

   What the strength record says, and why: a relation law quantifies over every integer, but an
   INDUCTIVE STEP obligation is raised once per enumerated input of
   `:input-domain`, so the invariant is proven for those inputs only, and the
   general fact for every input is the step law. Every step obligation also
   carries the premise that the next state stays inside the state type
   (`hive-domain.lower.inductive`), so a step that leaves the domain is
   assumed away. Both limits are stated in `:fragment`, and both mean the
   answer is never `:holds` for something the kernel did not close."
  (:require [hive-domain.checker :as checker]
            [hive-domain.proof :as proof]
            [hive-domain.tools :as tools]
            [malli.core :as m]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def strength
  "What a `:holds` from this checker means. `:bounded?` is false for the
   relation laws it is aimed at; `:fragment` names where the bound bites."
  {:bounded? false
   :liveness? false
   :trace? false
   :certificate? true
   :fragment (str "linear integer fragment, kernel-checked with a stored certificate;"
                  " inductive steps quantify only over the enumerated input domain,"
                  " every step assumes the next state stays inside the state type,"
                  " and every step assumes the machine's other invariants, so a step"
                  " says nothing while one of them is under :assumes-unproven")})

(defmethod checker/strength :ansatz
  [_checker]
  strength)

(def ^:private absent
  "Why the checker could not run: no hive-ansatz and no kernel on the classpath."
  "hive-ansatz and the Ansatz kernel are not on the classpath (alias :test-kernel)")

;; Where a `proof/attempt` status lands. A rejection the kernel did not stand
;; behind and an obligation outside the fragment are both gaps, never holds.
(def ^:private verdict-of-status
  {:proven :holds
   :refuted :violated
   :error :not-proven
   :rejected :not-proven
   :unsupported :not-proven})

(defn- row
  [{:keys [law status reason error]}]
  (checker/result law
                  (get verdict-of-status status :not-proven)
                  (str (name status)
                       (when reason (str ": " (name reason)))
                       (when error (str ": " error)))))

(defn- requested
  "The results `request` asks for, in the order the properties were asked.
   Absent `:properties`, every obligation the artifact has."
  [request results]
  (if-let [properties (seq (:properties request))]
    (mapv (fn [id]
            (if-let [found (get results id)]
              (row found)
              (checker/result id :not-proven "no such obligation")))
          properties)
    (mapv row (vals results))))

(defn- wanted?
  "The predicate over `[id obligation]` that keeps what `request` asks for:
   only obligations of `:machine-id` when it names one, and only the ids in
   `:properties` when it lists them."
  [{:keys [machine-id properties]}]
  (let [ids (some-> (seq properties) set)]
    (fn [id {:keys [machine]}]
      (and (or (nil? machine-id) (= machine-id machine))
           (or (nil? ids) (contains? ids id))))))

(defn ports
  "The kernel ports `proof/ansatz-backend` takes: `:ports` when the request
   carries them, else resolved against `:store` or a temporary directory."
  [{:keys [ports store]}]
  (or ports
      (tools/ansatz-ports (or store (doto (java.io.File/createTempFile "hive-domain-checker" "")
                                     (.delete))))))

(defn- unproven-assumptions
  "The invariants the proven rows of `results` assume and `results` do not
   prove whole, sorted. `declared` holds every machine obligation of the
   artifact: an assumed invariant counts as proven only when each of its
   obligations is among `results` and proven, so a request for a part names
   what it leaves open."
  [declared results]
  (let [proven? #(= :proven (:status (get results %)))
        obligations-of (update-vals (group-by (comp (juxt :machine :invariant) val) declared)
                                    keys)
        open? (fn [subject]
                (let [ids (get obligations-of subject)]
                  (or (empty? ids) (not-every? proven? ids))))]
    (->> (vals results)
         (filter #(= :proven (:status %)))
         (mapcat (fn [{:keys [machine assumes]}] (map #(vector machine %) assumes)))
         distinct
         (filter open?)
         (map second)
         distinct
         sort
         vec)))

(defmethod checker/check-machine-with :ansatz
  [request]
  (let [{:keys [machine]} request]
    (if-let [kernel-ports (ports request)]
      (let [backend (proof/ansatz-backend kernel-ports)
            selected (into (sorted-map)
                           (proof/discharge machine backend (wanted? request)))]
        (checker/resting-on
         (checker/answer :ansatz strength (requested request selected)
                         (str (count selected) " obligation(s) discharged through the kernel"))
         (unproven-assumptions (proof/machine-obligations machine) selected)))
      (checker/unavailable :ansatz strength absent))))

(m/=> ports [:=> [:cat :map] [:maybe :map]])
