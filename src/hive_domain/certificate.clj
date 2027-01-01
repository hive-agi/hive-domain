(ns hive-domain.certificate
  "A checkable certificate for the finite model check of one machine.

   `generate` explores the machine once and writes down what it found: the
   reachable set S (index 0 is the initial state), a parent move for every
   other state, a rank per state for every reachability goal, and a witness
   for every killed guard mutant. `check` re-establishes each property from
   that data in one linear pass, without searching:

     :membership              the initial state is S[0]
     :exact-reachability      S[i] is the step of its parent move from S[p], p < i
     :closure                 every enabled step from S lands in S, none leaves
                              the finite state domain
     :invariants              every invariant holds on every state of S
     :relations               every step law (a `:relation` law `:checked-on`
                              a transition) holds at every enabled step of
                              its transition from S; reported only when the
                              machine declares one
     :no-undeclared-dead-end  every state of S has an enabled move to another
                              state, or the machine's :terminal holds there
     :goals                   rank 0 where the goal holds; every other state has
                              an enabled successor of strictly lower rank
     :killed-mutants          each witness trace replays on its mutant and ends
                              in the violation it names

   A surviving mutant has no short witness. `check` reports it under
   `:attested` with the content hash of the mutant machine: that verdict is
   ATTESTED, not re-derived. The hash is compared, the survival is believed,
   and only regenerating the certificate (`compare!`) re-derives it.

   Only plain reachability goals are certified. A `:leads-to` or
   `:always-eventually` law is left out of the machine view: it is neither
   checked nor part of the machine hash, so a certificate says nothing about
   it and does not go stale when it changes.

   The certificate is bound to the content hash of the machine view, to the
   machine id and to the hive-domain version. A mismatch answers `:stale`
   with the command that regenerates the certificate. Under a `:local/root`
   dependency the version reads \"RELEASE\" on both sides, so the version
   binding is vacuous there and `check!` prints a warning."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [hive-domain.core :as domain]
            [hive-domain.deadlock :as deadlock]
            [hive-domain.evidence :as evidence]
            [hive-domain.expr :as expr]
            [hive-domain.mutate :as mutate]
            [hive-domain.state-domain :as state-domain]
            [hive-domain.tools :as tools]
            [hive-domain.transition :as transition]
            [hive-domain.declared :as declared]
            [hive-domain.law-parameter :as law-parameter]
            [hive-domain.step-law :as step-law]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def format-version
  "Version of the certificate format; a certificate of another version is
   refused as `:unknown-format`."
  1)

(def property-kinds
  "Per property, whether `check` proves it from the certificate's data
   (`:checkable`) or believes the publisher (`:attestation`). `:relations` is
   reported only for a view that declares step laws."
  {:membership :checkable
   :exact-reachability :checkable
   :closure :checkable
   :invariants :checkable
   :relations :checkable
   :no-undeclared-dead-end :checkable
   :goals :checkable
   :killed-mutants :checkable
   :survived-mutants :attestation})

;; -----------------------------------------------------------------------------
;; The machine view: the plain data a certificate is about
;; -----------------------------------------------------------------------------

(def ^:private temporal-kinds #{:leads-to :always-eventually})

(defn- law-expression
  [law]
  (:expression (declared/claim law)))

(defn- view-state-domain
  [spec machine-id {:keys [state transitions] :as machine}]
  (if (contains? machine :state-domain)
    (vec (:state-domain machine))
    (let [{:keys [status values] :as derived} (state-domain/finite-domain spec state)]
      (cond
        (= :derived status) (vec values)
        (every? #(contains? % :state-domain) (vals transitions))
        (into [] (comp (mapcat (comp :state-domain val)) (distinct)) (sort-by key transitions))
        :else (throw (ex-info (str "No finite state domain for machine " machine-id)
                              {:error ::no-state-domain :machine machine-id
                               :detail (dissoc derived :schema :status)}))))))

(defn- transition-view
  [t]
  (let [guard (declared/guard t)]
    (cond-> {:updates (into (sorted-map) (:updates t))
             :input-domain (vec (:input-domain t))}
      guard (conj guard)
      (contains? t :state-domain) (assoc :state-domain (vec (:state-domain t))))))

(defn- view-relations
  "Law id -> `{:transition :expression :state-params}` (plus `:input` when the
   law names one) of every law `:checked-on` a transition of `machine`, bound
   at that transition (`hive-domain.law-parameter/relations`)."
  [laws machine]
  (law-parameter/relations laws machine))

(defn machine-view
  "The certificate's subject: machine `machine-id` of DomainSpec `spec` as
   plain data, read from the normalized spec (nothing is compiled).
   `:invariants` maps each invariant law to its expression; `:goals` maps each
   liveness law that is not `:leads-to` or `:always-eventually` to its
   expression, read as a reachability goal. Those two kinds are dropped: they
   are neither certified nor hashed. `:relations`, present only when the spec
   declares one, maps each `:relation` law `:checked-on` a transition of the
   machine to `{:transition :expression :state-params}` (and `:input` when
   the law names one): a step law that must hold at the state and input of
   every enabled step of that transition."
  [spec machine-id]
  (let [spec (domain/normalize spec)
        machine (get-in spec [:machines machine-id])
        laws (:laws spec)
        relations (view-relations laws machine)]
    (when-not (seq (:transitions machine))
      (throw (ex-info (str "Machine " machine-id " has no transitions")
                      {:error ::no-transitions :machine machine-id})))
    (cond-> {:machine machine-id
             :initial (:initial machine)
             :state-domain (view-state-domain spec machine-id machine)
             :transitions (into (sorted-map)
                                (map (fn [[id t]] [id (transition-view t)]))
                                (:transitions machine))
             :invariants (into (sorted-map)
                               (map (fn [id] [id (law-expression (get laws id))]))
                               (:invariants machine))
             :goals (into (sorted-map)
                          (keep (fn [id]
                                  (let [law (get laws id)]
                                    (when-not (temporal-kinds (:kind law))
                                      [id (law-expression law)]))))
                          (:liveness machine))}
      (contains? machine :terminal) (assoc :terminal (:terminal machine))
      (seq relations) (assoc :relations relations))))

(defn machine-hash
  "`sha256:<hex>` of the canonical printed form of `view`."
  [view]
  (evidence/sha256 (evidence/canonical-form view)))

;; -----------------------------------------------------------------------------
;; Executing a view
;; -----------------------------------------------------------------------------

(defn- runtime
  "The view's transitions with their domain indexes, built once."
  [view]
  (let [domain-set (set (:state-domain view))
        moves (mapv (fn [[id t]]
                      (let [own? (contains? t :state-domain)
                            t (cond-> t (not own?) (assoc :state-domain (:state-domain view)))]
                        {:id id
                         :transition t
                         :inputs (:input-domain t)
                         :index {:state-domain (if own? (set (:state-domain t)) domain-set)
                                 :input-domain (set (:input-domain t))}}))
                    (:transitions view))]
    {:view view
     :domain-set domain-set
     :moves moves
     :by-id (into {} (map (juxt :id identity)) moves)}))

(defn- exit?
  "True when `next-state`, what an enabled step answered, is not a state of
   the finite domain: the nil of a step that leaves it, or a state carrying a
   fault."
  [{:keys [domain-set]} next-state]
  (not (contains? domain-set next-state)))

(defn- moves
  "`[transition-id input next]` of every enabled move from `state`, in
   transition and input-domain order."
  [{:keys [moves]} state]
  (into []
        (for [{:keys [id transition index inputs]} moves
              input inputs
              :when (transition/enabled? transition index state input)]
          [id input (transition/step transition index state input)])))

(defn- moves-of
  "`moves` of every state of `states`, in order, computed in parallel chunks:
   each state's moves depend on that state alone."
  [rt states]
  (sequence cat (pmap (fn [chunk] (mapv #(moves rt %) chunk))
                      (partition-all 256 states))))

(defn- move
  "The next state of the one move `[transition-id input]` from `state`:
   `{:next n}` when it is enabled, nil when it is not or is not declared."
  [{:keys [by-id]} state [transition-id input]]
  (when-let [{:keys [transition index]} (get by-id transition-id)]
    (when (and (contains? (:input-domain index) input)
               (transition/enabled? transition index state input))
      {:next (transition/step transition index state input)})))

(defn- stuck?
  [state found]
  (not-any? #(not= state (peek %)) found))

(defn- dead-end?
  [rt state found]
  (and (stuck? state found) (not (deadlock/terminal? (:view rt) state))))

(defn- broken-invariant
  [rt state]
  (some (fn [[id expression]]
          (when-not (expr/holds? expression {:state state}) id))
        (get-in rt [:view :invariants])))

(defn- broken-relations
  "The ids of the step laws of the view the move `[transition-id input]` from
   `state` breaks, in id order. A law applies to the moves of the transition
   it is checked on, and to its `:input` alone when it names one; its
   state-typed parameters are bound to `state`. A law without a value at the
   move throws, naming itself (`hive-domain.step-law/holds?`)."
  [rt state [transition-id input]]
  (keep (fn [[id {:keys [transition] :as relation}]]
          (when (and (= transition-id transition)
                     (or (not (contains? relation :input)) (= input (:input relation)))
                     (not (step-law/holds? id relation state input)))
            id))
        (get-in rt [:view :relations])))

(defn- broken-relation-move
  "`[law-id [transition-id input]]` of the first of the enabled moves `found`
   from `state` that breaks a step law, or nil."
  [rt state found]
  (some (fn [[t input]]
          (when-let [id (first (broken-relations rt state [t input]))] [id [t input]]))
        found))

(defn- goal-holds?
  [rt goal state]
  (expr/holds? (get-in rt [:view :goals goal]) {:state state}))

;; -----------------------------------------------------------------------------
;; Generating
;; -----------------------------------------------------------------------------

(defn- explore
  "Breadth-first exploration from the view's initial state: `:states`,
   `:ids` (state -> index), `:parents` and `:moves` per index."
  [rt]
  (let [initial (get-in rt [:view :initial])]
    (loop [i 0 states [initial] ids {initial 0} parents [nil] found []]
      (if (< i (count states))
        (let [state (nth states i)
              ms (moves rt state)
              [states ids parents]
              (reduce (fn [[st ix pa :as acc] [t input n]]
                        (if (or (exit? rt n) (contains? ix n))
                          acc
                          [(conj st n) (assoc ix n (count st)) (conj pa [i t input])]))
                      [states ids parents]
                      ms)]
          (recur (inc i) states ids parents (conj found ms)))
        {:states states :ids ids :parents parents :moves found}))))

(defn- trace
  "The moves from the initial state to index `i`, read off `parents`."
  [parents i]
  (loop [i i acc ()]
    (if-let [[p t input] (nth parents i)]
      (recur p (conj acc [t input]))
      (vec acc))))

(defn- ranks
  "Goal -> rank per index: 0 where the goal holds, else one more than the
   least rank of a successor; nil where the goal is unreachable."
  [rt {:keys [states ids moves]}]
  (let [n (count states)
        predecessors (reduce (fn [acc i]
                               (reduce (fn [acc [_ _ nxt]]
                                         (let [j (get ids nxt)]
                                           (if (and j (not= i j)) (update acc j conj i) acc)))
                                       acc (nth moves i)))
                             (vec (repeat n ())) (range n))]
    (into (sorted-map)
          (map (fn [goal]
                 (let [zero (filterv #(goal-holds? rt goal (nth states %)) (range n))]
                   [goal
                    (loop [rank (reduce #(assoc %1 %2 0) (vec (repeat n nil)) zero)
                           frontier zero
                           r 0]
                      (if (empty? frontier)
                        rank
                        (let [[rank fresh] (reduce (fn [[rank fresh] j]
                                                     (reduce (fn [[rank fresh] p]
                                                               (if (nil? (nth rank p))
                                                                 [(assoc rank p (inc r)) (conj fresh p)]
                                                                 [rank fresh]))
                                                             [rank fresh] (nth predecessors j)))
                                                   [rank []] frontier)]
                          (recur rank fresh (inc r)))))])))
          (keys (get-in rt [:view :goals])))))

(defn- closure-from
  "Every explored index reachable from index `i`, `i` included."
  [{:keys [ids moves]} i]
  (loop [seen #{i} frontier [i]]
    (if (empty? frontier)
      seen
      (let [fresh (into [] (comp (mapcat #(nth moves %))
                                 (keep #(get ids (peek %)))
                                 (remove seen) (distinct))
                        frontier)]
        (recur (into seen fresh) fresh)))))

(defn- refutation
  "The first finding of an explored view, as a witness map, or nil: an
   invariant broken, a move leaving the domain, an undeclared dead end, an
   enabled move breaking a step law (each in breadth-first order, the first
   kind first at one state), else a goal unreachable from a state together
   with the closed set of states that state can reach (its trap). A
   `:relation` witness names the law, the `:state` the trace reaches and the
   `:step` `[transition-id input]` taken from it."
  [rt {:keys [states parents moves] :as explored} rank-of]
  (or (some (fn [i]
              (let [state (nth states i)
                    found (nth moves i)]
                (if-let [id (broken-invariant rt state)]
                  {:kind :invariant :invariant id :trace (trace parents i)}
                  (if-let [[t input] (first (filter #(exit? rt (peek %)) found))]
                    {:kind :domain-exit :trace (trace parents i) :exit [t input]}
                    (if (dead-end? rt state found)
                      {:kind :dead-end :trace (trace parents i)}
                      (when-let [[law step] (broken-relation-move rt state found)]
                        {:kind :relation :law law :state state :step step
                         :trace (trace parents i)}))))))
            (range (count states)))
      (some (fn [[goal rank]]
              (when-let [i (first (filter #(nil? (nth rank %)) (range (count states))))]
                {:kind :goal-unreachable :goal goal :trace (trace parents i)
                 :trap (mapv #(nth states %) (sort (closure-from explored i)))}))
            (rank-of))))

(defn- mutant-entry
  [{:keys [transition dropped machine]}]
  (let [rt (runtime machine)
        explored (explore rt)
        witness (refutation rt explored #(ranks rt explored))]
    (if witness
      {:transition transition :dropped dropped :verdict :killed :witness witness}
      {:transition transition :dropped dropped :verdict :survived
       :mutant-hash (machine-hash machine)})))

(defn- mutant-entries
  "`mutant-entry` of every guard mutant of `view`, computed in parallel. What
   one of them throws is thrown as it is, not inside the future's
   ExecutionException, so a refusal keeps its data."
  [view]
  (try (vec (pmap mutant-entry (mutate/guard-mutants view)))
       (catch java.util.concurrent.ExecutionException e
         (throw (or (ex-cause e) e)))))

(defn generate
  "The certificate of `view` (see `machine-view`). Throws `::refuted`, with
   the witness, when the machine itself breaks a property. `options`:
   `:mutants?` (default true) records a verdict per guard mutant;
   `:version` the hive-domain version to bind (default the one on the
   classpath); `:source` free data naming how to regenerate it, kept as
   given."
  ([view] (generate view nil))
  ([view {:keys [mutants? version source] :or {mutants? true}}]
   (let [rt (runtime view)
         _ (when-not (contains? (:domain-set rt) (:initial view))
             (throw (ex-info "The initial state is not in the finite state domain"
                             {:error ::refuted :machine (:machine view)
                              :witness {:kind :initial-not-in-domain}})))
         explored (explore rt)
         rank (delay (ranks rt explored))]
     (when-let [witness (refutation rt explored (fn [] @rank))]
       (throw (ex-info (str "Machine " (:machine view) " is refuted: " (name (:kind witness)))
                       {:error ::refuted :machine (:machine view) :witness witness})))
     (cond-> {:certificate/format format-version
              :hive-domain/version (or version (tools/hive-domain-version))
              :machine (:machine view)
              :machine-hash (machine-hash view)
              :states (:states explored)
              :parents (:parents explored)
              :ranks @rank}
       mutants? (assoc :mutants (mutant-entries view))
       source (assoc :source source)))))

;; -----------------------------------------------------------------------------
;; Checking
;; -----------------------------------------------------------------------------

(defn- fail [property reason data] (merge {:property property :reason reason} data))

(defn- step-failure
  "The first failure of the step from `state` at index `i` whose enabled moves
   are `found`: an invariant broken, an undeclared dead end, or a step law
   broken, in that order; nil when the step is sound."
  [rt state found i]
  (if-let [invariant (broken-invariant rt state)]
    (fail :invariants :violated {:index i :invariant invariant})
    (if (dead-end? rt state found)
      (fail :no-undeclared-dead-end :dead-end {:index i})
      (when-let [[law step] (broken-relation-move rt state found)]
        (fail :relations :violated {:index i :law law :move step})))))

(defn- set-failure
  "The first failure of the reachable-set part, or `{:ids :successors}`."
  [rt {:keys [states parents]}]
  (let [view (:view rt)
        n (count states)
        ids (when (vector? states) (into {} (map-indexed (fn [i s] [s i])) states))]
    (cond
      (or (not (vector? states)) (zero? n))
      {:failure (fail :membership :no-states {})}

      (not= n (count ids))
      {:failure (fail :exact-reachability :duplicate-state {})}

      (not= (:initial view) (first states))
      {:failure (fail :membership :initial-not-first {})}

      (not-every? (:domain-set rt) states)
      {:failure (fail :closure :outside-state-domain
                      {:index (first (remove #(contains? (:domain-set rt) (nth states %))
                                             (range n)))})}

      (or (not (vector? parents)) (not= n (count parents)) (some? (first parents)))
      {:failure (fail :exact-reachability :parents-shape {})}

      :else
      (or (some (fn [i]
                  (let [parent (nth parents i)
                        [p t input] (when (vector? parent) parent)]
                    (when-not (and (vector? parent) (= 3 (count parent))
                                   (nat-int? p) (< p i)
                                   (= (nth states i)
                                      (:next (move rt (nth states p) [t input]))))
                      {:failure (fail :exact-reachability :bad-parent
                                      {:index i :parent parent})})))
                (range 1 n))
          (loop [i 0 successors (transient []) all-moves (moves-of rt states)]
            (if (= i n)
              {:ids ids :successors (persistent! successors)}
              (let [state (nth states i)
                    found (first all-moves)
                    outside (first (remove #(contains? ids (peek %)) found))
                    failure (or (when outside
                                  (fail :closure
                                        (if (exit? rt (peek outside)) :leaves-state-domain :not-closed)
                                        {:index i :move (pop outside)}))
                                (step-failure rt state found i))]
                (if failure
                  {:failure failure}
                  (recur (inc i)
                         (conj! successors
                                (into [] (comp (map #(get ids (peek %))) (remove #{i}) (distinct))
                                      found))
                         (rest all-moves))))))))))

(defn- rank-failure
  [rt {:keys [states ranks]} successors]
  (let [n (count states)
        goals (set (keys (get-in rt [:view :goals])))]
    (if (or (not (map? ranks)) (not= goals (set (keys ranks))))
      (fail :goals :goal-set-mismatch {:expected (sort goals)
                                       :found (when (map? ranks) (sort (keys ranks)))})
      (some (fn [[goal rank]]
              (if (or (not (vector? rank)) (not= n (count rank)) (not-every? nat-int? rank))
                (fail :goals :rank-shape {:goal goal})
                (some (fn [i]
                        (let [r (nth rank i)]
                          (if (zero? r)
                            (when-not (goal-holds? rt goal (nth states i))
                              (fail :goals :rank-zero-off-goal {:goal goal :index i}))
                            (when-not (some #(< (nth rank %) r) (nth successors i))
                              (fail :goals :no-lower-successor {:goal goal :index i :rank r})))))
                      (range n))))
            ranks))))

(defn- replay
  "The state the moves of `trace` reach from the initial state of `rt`'s
   view, every move enabled and staying in the domain; nil when one is not."
  [rt trace]
  (when (vector? trace)
    (reduce (fn [state step]
              (let [{:keys [next] :as found} (and (vector? step) (= 2 (count step))
                                                  (move rt state step))]
                (if (and found (not (exit? rt next))) next (reduced nil))))
            (get-in rt [:view :initial])
            trace)))

(defn- trap-holds?
  "True when `trap` holds `state`, the goal holds nowhere in it, and every
   enabled move from it stays in it."
  [rt goal state trap]
  (let [members (when (vector? trap) (set trap))]
    (boolean
     (and members (contains? members state)
          (every? (fn [s]
                    (and (not (goal-holds? rt goal s))
                         (every? #(contains? members (peek %)) (moves rt s))))
                  members)))))

(defn- invariant-witness-holds?
  [rt {:keys [invariant]} state]
  (let [view (:view rt)]
    (and (contains? (:invariants view) invariant)
         (not (expr/holds? (get-in view [:invariants invariant]) {:state state})))))

(defn- domain-exit-witness-holds?
  [rt {:keys [exit]} state]
  (when-let [{:keys [next]} (and (vector? exit) (move rt state exit))]
    (exit? rt next)))

(defn- dead-end-witness-holds?
  [rt _ state]
  (dead-end? rt state (moves rt state)))

(defn- goal-unreachable-witness-holds?
  [rt {:keys [goal trap]} state]
  (and (contains? (:goals (:view rt)) goal)
       (trap-holds? rt goal state trap)))

(defn- relation-witness-holds?
  [rt {:keys [law step] :as witness} state]
  (and (contains? (:relations (:view rt)) law)
       (= state (:state witness))
       (vector? step) (= 2 (count step))
       (some? (move rt state step))
       (boolean (some #{law} (broken-relations rt state step)))))

(def ^:private witness-holds-by-kind
  "Witness `:kind` -> the test that replays it against the view."
  {:invariant invariant-witness-holds?
   :domain-exit domain-exit-witness-holds?
   :dead-end dead-end-witness-holds?
   :goal-unreachable goal-unreachable-witness-holds?
   :relation relation-witness-holds?})

(defn- witness-holds?
  [rt {:keys [kind trace] :as witness}]
  (let [state (replay rt trace)]
    (boolean
     (and (some? state)
          (when-let [holds? (get witness-holds-by-kind kind)]
            (holds? rt witness state))))))

(defn- mutant-results
  "`{:failure f}` for the first mutant entry that does not check, else
   `{:attested [...] :killed n}`."
  [view entries]
  (let [mutants (mutate/guard-mutants view)
        expected (mapv (juxt :transition :dropped) mutants)
        found (when (sequential? entries) (mapv (juxt :transition :dropped) entries))]
    (if (not= expected found)
      {:failure (fail :killed-mutants :mutant-set-mismatch
                      {:expected (count expected) :found (count found)})}
      (or (some (fn [[{:keys [machine transition dropped]} {:keys [verdict witness mutant-hash]}]]
                  (case verdict
                    :killed (when-not (witness-holds? (runtime machine) witness)
                              {:failure (fail :killed-mutants :witness-does-not-replay
                                              {:transition transition :dropped dropped})})
                    :survived (when-not (= mutant-hash (machine-hash machine))
                                {:failure (fail :survived-mutants :mutant-hash-mismatch
                                                {:transition transition :dropped dropped})})
                    {:failure (fail :killed-mutants :unknown-verdict
                                    {:transition transition :verdict verdict})}))
                (map vector mutants entries))
          {:killed (count (filter #(= :killed (:verdict %)) entries))
           :attested (into [] (comp (filter #(= :survived (:verdict %)))
                                    (map #(select-keys % [:transition :dropped :mutant-hash])))
                           entries)}))))

(defn regenerate-command
  "The command that regenerates `certificate`, from its `:source`
   (`{:spec <qualified var symbol> :machine <id> :out <path>}`), or a
   pointer to `generate` when it names none."
  [certificate]
  (let [{:keys [spec machine out alias]} (:source certificate)]
    (if (and spec machine out)
      (str "clojure -X" (when alias (str ":" (name alias)))
           " hive-domain.certificate/regenerate! :spec " spec
           " :machine " machine " :out '\"" out "\"'")
      "hive-domain.certificate/generate, then write!, for this machine")))

(defn- expect-shape?
  "True for a non-empty map of `:killed` and `:survived` to natural integers."
  [expect]
  (and (map? expect) (seq expect)
       (every? #{:killed :survived} (keys expect))
       (every? nat-int? (vals expect))))

(defn- checked-properties
  "The property kinds a passing `check` reports for `view`: `:relations` only
   when the view declares step laws, the two mutant properties only when the
   certificate carries `:mutants`."
  [view present?]
  (cond-> property-kinds
    (not (contains? view :relations)) (dissoc :relations)
    (not present?) (dissoc :killed-mutants :survived-mutants)))

(defn check
  "Check `certificate` against `view`. Searches nothing: one pass over the
   states and their moves, one pass over the ranks, one replay per killed
   mutant. Answers `{:ok? true :properties property-kinds :states n :killed k
   :attested [...]}`, or `{:ok? false :reason r ...}` where `r` is
   `:missing`, `:unknown-format`, `:stale` (with `:expected`, `:found` and
   `:regenerate`, the command that rebuilds it) or `:invalid` (with
   `:failure`, naming the property and why).

   `:attested` lists the surviving mutants. They are ATTESTED, not
   re-derived: each one's mutant hash is compared, its survival is believed;
   `compare!` re-derives it. `:killed` counts witnesses that were replayed.

   A certificate is stale when the view's hash, its `:machine` id or the
   hive-domain version differ from the ones it is bound to. Under a
   `:local/root` dependency the version reads \"RELEASE\" on both sides, and
   that part of the binding is vacuous.

   `options`:
   `:version`, the hive-domain version the certificate must be bound to
   (default the one on the classpath); `:regenerate`, the command printed for
   a stale one; `:require-mutants?` (default false), refuse a certificate
   without `:mutants` as `:mutants-absent` instead of checking the rest and
   leaving the two mutant properties out of `:properties`; `:expect`,
   `{:killed n :survived m}` (either key alone is allowed), the mutant counts
   the certificate must carry, `:unexpected-mutant-count` otherwise. `:expect`
   implies `:require-mutants?`. An `:expect` that is not a non-empty map of
   `:killed` and `:survived` to natural integers answers `{:ok? false :reason
   :bad-expect :expect expect}` before the certificate is read."
  ([view certificate] (check view certificate nil))
  ([view certificate {:keys [version regenerate require-mutants? expect]}]
   (let [version (or version (tools/hive-domain-version))
         hash (machine-hash view)
         command (or regenerate (when (map? certificate) (regenerate-command certificate)))
         require-mutants? (or require-mutants? (some? expect))]
     (cond
       (and (some? expect) (not (expect-shape? expect)))
       {:ok? false :reason :bad-expect :expect expect}

       (nil? certificate) {:ok? false :reason :missing :regenerate command}

       (not= format-version (:certificate/format certificate))
       {:ok? false :reason :unknown-format :regenerate command}

       (or (not= hash (:machine-hash certificate))
           (not= (:machine view) (:machine certificate))
           (not= version (:hive-domain/version certificate)))
       {:ok? false :reason :stale
        :expected {:machine (:machine view) :machine-hash hash :hive-domain/version version}
        :found (select-keys certificate [:machine :machine-hash :hive-domain/version])
        :regenerate command}

       :else
       (let [rt (runtime view)
             {:keys [failure successors]} (set-failure rt certificate)
             failure (or failure (rank-failure rt certificate successors))
             present? (contains? certificate :mutants)
             failure (or failure
                         (when (and require-mutants? (not present?))
                           (fail :killed-mutants :mutants-absent {})))
             mutants (when (and (not failure) present?)
                       (mutant-results view (:mutants certificate)))
             failure (or failure (:failure mutants))
             counts (when mutants
                      {:killed (:killed mutants) :survived (count (:attested mutants))})
             failure (or failure
                         (when (and expect (not= expect (select-keys counts (keys expect))))
                           (fail :killed-mutants :unexpected-mutant-count
                                 {:expected expect :found counts})))]
         (if failure
           {:ok? false :reason :invalid :failure failure}
           {:ok? true
            :properties (checked-properties view present?)
            :states (count (:states certificate))
            :killed (:killed mutants 0)
            :attested (:attested mutants [])}))))))

;; -----------------------------------------------------------------------------
;; File
;; -----------------------------------------------------------------------------

(defn- edn-str
  [value]
  (binding [*print-namespace-maps* false *print-length* nil *print-level* nil
            *print-meta* false]
    (pr-str value)))

(defn write!
  "Write `certificate` to `file` as EDN, one state, parent and mutant per
   line. Returns the path."
  [file certificate]
  (let [lines (fn [k xs] (str " " (edn-str k) "\n [" (str/join "\n  " (map edn-str xs)) "]"))
        head (dissoc certificate :states :parents :ranks :mutants)
        body (concat
              (map (fn [[k v]] (str " " (edn-str k) " " (edn-str v))) (sort-by (comp str key) head))
              [(lines :states (:states certificate))
               (lines :parents (:parents certificate))
               (str " :ranks " (edn-str (:ranks certificate)))]
              (when (contains? certificate :mutants)
                [(lines :mutants (:mutants certificate))]))
        file (io/file file)]
    (some-> (.getParentFile file) .mkdirs)
    (spit file (str "{" (subs (str/join "\n" body) 1) "}\n"))
    (str file)))

(defn read-certificate
  "The certificate stored in `file`, or nil when there is none."
  [file]
  (let [file (io/file file)]
    (when (.isFile file)
      (edn/read-string (slurp file)))))

(defn- spec-of
  [spec]
  (let [value (if (var? spec) @spec spec)
        value (if (delay? value) @value value)]
    (if (fn? value) (value) value)))

(defn- checked-view
  "The machine view of machine `machine` of the spec held by the var named
   `spec`, once `hive-domain.core/check` accepts that spec. A refused spec
   throws `:hive-domain/invalid` with check's `:errors`: a certificate says
   nothing about the declaration (a law under a premise that never holds is
   kept by every step), so a gate over an unchecked spec would pass it. The
   laws check accepts but names under `:vacuous-premises` or
   `:unknown-premises` are printed."
  [spec machine]
  (let [spec (spec-of (requiring-resolve spec))
        {:keys [valid? errors machines vacuous-premises unknown-premises]} (domain/check spec)
        vacuous (into (sorted-set) (concat vacuous-premises
                                           (get-in machines [machine :vacuous-premises])))]
    (when-not valid? (domain/refuse! errors))
    (when (seq vacuous)
      (println "warning: premises that never hold:" (pr-str (vec vacuous))))
    (when (seq unknown-premises)
      (println "warning: premises that could not be evaluated:" (pr-str unknown-premises)))
    (machine-view spec machine)))

(defn regenerate!
  "Exec function: generate the certificate of machine `:machine` of the spec
   held by var `:spec` (a map, a delay of one or a no-argument fn) and write it
   to `:out`. `:mutants?` as in `generate`. A spec `hive-domain.core/check`
   refuses throws with its errors and nothing is written."
  [{:keys [spec machine out mutants? alias] :or {mutants? true}}]
  (let [view (checked-view spec machine)
        certificate (generate view {:mutants? mutants?
                                    :source (cond-> {:spec spec :machine machine :out (str out)}
                                              alias (assoc :alias alias))})]
    (println (write! out certificate))
    certificate))

(defn check-file
  "`check` of the certificate stored in `file` against `view`; a missing
   file answers `:missing`, never a pass."
  ([view file] (check-file view file nil))
  ([view file options]
   (check view (read-certificate file) options)))

(defn differences
  "The top-level keys on which certificates `a` and `b` differ; empty when
   they are equal. The nightly comparison of a regenerated certificate with
   the committed one reads this."
  [a b]
  (vec (sort-by str (filter #(not= (get a %) (get b %))
                            (distinct (concat (keys a) (keys b)))))))

(defn- exit!
  [ok? message]
  (println message)
  (when-not ok? (throw (ex-info message {:error ::gate-failed}))))

(defn check!
  "Exec function for the gate: check the certificate at `:file` against
   machine `:machine` of the spec held by var `:spec`. Prints the verdict
   and, when it is stale or missing, the command that regenerates it.
   Throws (a non-zero exit under `clojure -X`) on anything but a pass;
   never skips. A spec `core/check` refuses throws with check's errors.

   The gate requires mutant evidence: a certificate without `:mutants` fails
   it unless the caller passes `:require-mutants? false`; only that explicit
   false waives it (nil or any other value requires). The gate also requires
   `:expect` `{:killed n :survived m}` (either key alone is allowed) and
   compares the mutant counts with it. A certificate that otherwise checks
   but has no `:expect` fails the gate as `expect-absent`, printing the
   counts it found so they can be pinned: without them a killed mutant
   relabelled as a survivor under its own hash would pass. ONE waiver, TWO
   checks: `:require-mutants? false` waives `mutants-absent` AND `expect-absent`
   (a pass under it says the counts are not pinned); an `:expect` beside it is
   still compared and still needs `:mutants`. A bad `:expect`: `bad-expect`.
   Surviving mutants are attested, not re-derived (their hash is compared,
   their survival believed); `compare!` re-derives them. When the bound
   hive-domain version is \"RELEASE\" (a `:local/root` dependency) the gate
   prints a warning: the version binding then compares nothing."
  [{:keys [spec machine file require-mutants? expect]}]
  (let [view (checked-view spec machine)
        waived? (false? require-mutants?)
        checked (check-file view file {:require-mutants? (not waived?) :expect expect})
        result (if (and (:ok? checked) (nil? expect) (not waived?))
                 {:ok? false :reason :expect-absent
                  :found {:killed (:killed checked) :survived (count (:attested checked))}}
                 checked)
        mutants? (contains? (:properties result) :killed-mutants)
        release? (= "RELEASE" (tools/hive-domain-version))]
    (exit! (:ok? result)
           (str (if (:ok? result)
                  (str "certificate " file ": ok, " (:states result) " states, "
                       (if mutants?
                         (str (:killed result) " killed mutants, "
                              (count (:attested result)) " attested survivors"
                              " (attested, not re-derived; compare! re-derives)"
                              (when (nil? expect) ", counts not pinned (no :expect, waived)"))
                         "no mutant evidence (waived)"))
                  (str "certificate " file ": " (name (:reason result))
                       (when-let [f (:failure result)] (str " " (pr-str f)))
                       (when-let [{:keys [killed survived]} (:found result)]
                         (when (= :expect-absent (:reason result))
                           (str "\npin the mutant counts with :expect {:killed " killed
                                " :survived " survived "}")))
                       (when-let [c (:regenerate result)] (str "\nregenerate with: " c))))
                (when release?
                  (str "\nwarning: hive-domain version is RELEASE (a :local/root dependency):"
                       " the certificate's version binding compares nothing"))))
    result))

(defn compare!
  "Exec function for the nightly job: regenerate the certificate of
   `:machine` (mutants included) and compare it with the one committed at
   `:file`. Throws when they differ, naming the keys, so the attested
   survivors are derived again and never only believed, and when
   `hive-domain.core/check` refuses the spec."
  [{:keys [spec machine file]}]
  (let [view (checked-view spec machine)
        committed (read-certificate file)
        fresh (generate view {:source (:source committed)})
        diff (differences committed fresh)]
    (exit! (empty? diff)
           (if (empty? diff)
             (str "certificate " file ": regenerated and equal")
             (str "certificate " file ": regenerated and DIFFERENT on " (pr-str diff))))
    diff))
