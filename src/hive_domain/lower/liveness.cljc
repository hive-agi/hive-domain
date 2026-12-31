(ns hive-domain.lower.liveness
  "Ranking obligations for finite machines. No temporal formula is passed to
   the kernel: each obligation is a closed predicate over the typed state."
  (:require [hive-domain.declared :as declared]
            [hive-domain.deadlock :as deadlock]
            [hive-domain.expr :as expr]
            [hive-domain.lower.ansatz :as ansatz]
            [hive-domain.lower.bounds :as bounds]
            [hive-domain.lower.inductive :as inductive]
            [hive-domain.state-domain :as state-domain]
            [hive-domain.transition :as transition]
            [malli.core :as m]
            [hive-domain.lower.obligation-id :as oid]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def Fairness
  "What a ranking proof assumes of the runs of one machine: weak fairness `:of`
   `:next`, all its moves together, or the declared fairness `:of` one
   transition."
  [:map {:closed true}
   [:strength [:enum :weak :strong]]
   [:of [:or [:= :next] :qualified-keyword]]])

(defn- fair-set
  "Exactly the fairness emitted by Recife and TLA. Explicit fairness is per
   concrete move, NOT per disjunction of guards, even for two inputs of one
   transition. In that case require one stable fair witness."
  [transitions requested]
  (let [fair (set (keep (fn [[id t]] (when (:fairness t) id)) transitions))
        all (set (keys transitions))
        helpful (or requested (not-empty fair) all)
        id (first helpful)]
    (when (if (seq fair)
            (and (= 1 (count helpful)) (fair id)
                 (= 1 (count (:input-domain (get transitions id)))))
            (and (seq all) (= helpful all)))
      helpful)))

(defn fairness
  "The `Fairness` a ranking proof over `transitions` assumes when its law asks
   for the `:helpful` set `requested`, nil when no fairness carries it."
  [transitions requested]
  (when-let [[id] (seq (fair-set transitions requested))]
    (if-let [strength (:fairness (get transitions id))]
      {:strength strength :of id}
      {:strength :weak :of :next})))

(m/=> fairness [:=> [:cat [:maybe :map] [:maybe [:set :keyword]]] [:maybe Fairness]])

(defn- concrete-moves
  "Every move with its guard and updates at its input. A transition that
   declares no guard is never enabled."
  [{:keys [transitions] :as machine}]
  (for [{:keys [transition input] :as move} (transition/moves machine)
        :let [declaration (get transitions transition)
              enable (declared/guard declaration false)
              updates (:updates declaration)]]
    (assoc move :enable (inductive/rewrite enable {} input)
           :updates (update-vals updates #(inductive/rewrite % {} input)))))

(defn- implies [conditions conclusion]
  (reduce (fn [goal condition] [:implies condition goal]) conclusion (reverse conditions)))

(defn- conjunction [xs]
  (case (count xs) 0 true 1 (first xs) (into [:and] xs)))

(defn- integer-box? [members paths limits]
  (and (every? (fn [path] (let [{:keys [min max]} (limits path)]
                            (and (integer? min) (integer? max)))) paths)
       (every? (fn [state]
                 (and (= (count state) (count paths))
                      (every? (fn [[_ field :as path]]
                                (let [{:keys [min max]} (limits path)
                                      v (get state field)]
                                  (and (integer? v) (<= min v max)))) paths))) members)
       (= (count members) (reduce * 1 (map (fn [[_ {:keys [min max]}]]
                                             (inc (- max min))) limits)))))

(defn- state-box
  "The successor bounds below mean domain membership only for a complete
   product of integer intervals. In particular, refuse smaller explicit
   slices rather than proving a move that might be disabled there."
  [domain {:keys [state initial transitions]}]
  (when (map? initial)
    (let [states (:values (state-domain/finite-domain domain state))
          members (set states)
          paths (mapv #(vector :state %) (keys initial))
          limits (bounds/of-paths (:types domain) {:state state} paths)]
      (when (and (members initial)
                 (every? #(= members (set (:state-domain %))) (vals transitions))
                 (integer-box? members paths limits))
        {:states states :bounds limits :binders {:state state}}))))

(defn- in-box [limits updates]
  (for [[k value] (sort-by key updates)
        [side op] [[:min :>=] [:max :<=]]]
    [op value (get-in limits [[:state k] side])]))

(defn- counterexample [states expression]
  (some (fn [state]
          (when-not (true? (expr/evaluate expression {:state state}))
            {:state state})) states))

(defn- invariant
  "Discard false candidate invariants (a machine may declare an expected
   violation). This is only hint selection. Init and every preservation
   step of the selected conjunction must still be certified independently."
  [{:keys [initial invariants] :as machine} laws]
  (let [candidates (for [id invariants :let [law (get laws id)]
                         :when (= :invariant (:kind law))] (:expression law))
        states (delay (:states (deadlock/reachable machine)))]
    (conjunction (filter #(and (expr/holds? % {:state initial})
                               (not (counterexample @states %))) candidates))))

(defn- base-claims [{:keys [initial inv pending v helpful moves]}]
  (let [guards (map :enable (filter #(helpful (:transition %)) moves))]
    [{:kind :ranking-init :expression [:implies true (inductive/rewrite inv initial ::inductive/none)]}
     {:kind :ranking-bounded :expression (implies pending [:>= v 0])}
     {:kind :ranking-enabled
      :expression (implies pending (if (next guards) (into [:or] guards) (first guards)))}]))

(defn- move-claims [{:keys [inv pending p q v helpful bounds]}
                    {:keys [transition enable updates] :as move}]
  (let [prime #(inductive/successor % updates ::inductive/none)
        strict? (helpful transition)
        decrease [(if strict? :< :<=) (prime v) v]
        result [:or (prime q) (if (true? p) decrease [:and (prime p) decrease])]
        step (select-keys move [:transition :input])]
    [(assoc step :kind :ranking-closure
            :expression (implies [inv enable]
                                 (conjunction (cons (prime inv) (in-box bounds updates)))))
     (assoc step :kind (if strict? :ranking-progress :ranking-preserve)
            :expression (implies (conj pending enable) result))]))

(defn- claims [ctx machine laws law-id]
  (let [{q :expression :keys [kind antecedent]} (get laws law-id)
        p (if (= kind :leads-to) antecedent true)
        inv (invariant machine laws)
        pending (if (true? p) [inv [:not q]] [inv p [:not q]])
        ctx (assoc ctx :initial (:initial machine) :inv inv :pending pending :p p :q q)]
    (concat (base-claims ctx) (mapcat #(move-claims ctx %) (:moves ctx)))))

(defn obligation-id
  "Position in a fixed manifest: init, bounded, enabled, then closure and
   progress/preservation for each concrete move in transition/moves order."
  [machine law index]
  (oid/machine-id :ranking machine law [index]))

(defn- stated [{:keys [states bounds binders]} {:keys [expression] :as claim}]
  (let [paths (expr/read-paths expression)
        refusal (expr/ansatz-refusal expression)]
    (if (or refusal (not-every? #(contains? bounds %) paths))
      (assoc claim :status :unsupported :reason :unsupported-ranking-expression)
      (let [bad (counterexample states expression)]
        (cond-> (assoc claim :status :ready-to-lower :operators (expr/operators-in expression)
                       :binders binders :bounds (select-keys bounds paths))
          bad (assoc :status :refuted :counterexample bad))))))

(defn- law-obligations [domain machine laws law-id]
  (let [{:keys [variant helpful]} (get-in domain [:laws law-id])
        fair (fair-set (:transitions machine) helpful)
        box (state-box domain machine)
        moves (concrete-moves machine)]
    (cond
      (not fair) [{:status :unsupported :reason :no-fair-witness}]
      (not box) [{:status :unsupported :reason :not-an-integer-box}]
      (not-every? #(contains? (:initial machine) %) (mapcat (comp keys :updates) moves))
      [{:status :unsupported :reason :unknown-update-field}]
      :else (map #(stated box %)
                 (claims (assoc box :v variant :helpful fair :moves moves) machine laws law-id)))))

(defn- named [machine-id id [index claim]]
  ;; A live kernel retains named declarations. Distinguish changed statements
  ;; in that cache; acceptance still compares the complete params and prop.
  (let [key (obligation-id machine-id id index)
        suffix (hash [(:expression claim) (:bounds claim)])]
    [key (assoc claim :law key :machine machine-id :liveness id
                :theorem-name (symbol (str (ansatz/theorem-symbol key) "_" (abs (long suffix)))))]))

(defn obligations
  "Manna–Pnueli response / TLA+ WF1 with descent on a natural variant.
   Establish Inv initially and prove preservation AND domain closure on
   every guarded move. While Inv and P and not Q, V >= 0 and a helpful guard
   holds. Each move reaches Q or preserves P without increasing V; helpful
   moves strictly decrease V in the latter case. Thus a guarded helpful
   move really is enabled and nonstuttering (Q changes or V changes).
   If Q never occurs, WF(Next) when ALL moves are helpful, or WF of ONE
   continuously enabled concrete witness under explicit fairness, forces
   infinitely many strict decreases, impossible. Per-action WF alone does
   not force an alternating disjunction. P=true gives recurrence on every
   suffix, hence also eventuality. Enumeration can refute, never certify."
  [domain machine-id machine laws]
  (oid/distinct-index (sorted-map)
        (for [id (distinct (:liveness machine))
              :when (contains? (get-in domain [:laws id]) :variant)
              row (map-indexed vector (law-obligations domain machine laws id))]
          (named machine-id id row))))

(m/=> obligation-id [:=> [:cat :keyword :keyword nat-int?] :keyword])
(m/=> obligations [:=> [:cat :map :keyword :map :map] [:map-of :keyword :map]])
