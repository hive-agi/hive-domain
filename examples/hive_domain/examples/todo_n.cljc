(ns hive-domain.examples.todo-n
  "The todo machine for ANY number of entries, proven by induction.

   `hive-domain.examples.todo` models three todo ids, one field each, so its
   proofs and its model check are about three entries. Here the entries are a
   list, and one theorem covers every limit from 0 up, every number of entries
   and runs of every length.

   A state is `{:items [status ...] :next id :live n :done n}`. The entry with id
   r is at position r - 1. A removed entry stays in the list as `:gone`, so an
   id is never used twice.

   `moves` has the five moves once, as data. `step` runs them in Clojure, and
   `relation` states them for the Ansatz kernel. The theorem (`induction-theorem`),
   by induction on the runs of the machine:

     live = open + done entries   done = done entries
     live <= limit                next = number of entries + 1

   This is a proof written for this one machine. The DomainSpec has no field
   without a largest size, so `prove` and the evidence bundle say nothing of any
   number of entries. That these moves are the ones of the three-slot DomainSpec
   is tested at each of its reachable states, not proven; so is `step` against
   `relation`, on random runs (`examples-todo-n-test`).")

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def moves
  "Move -> the status it needs (`:from`, nil for a new entry), the status it
   writes (`:to`), what it adds to each counter, and for `:limit` how it compares
   `:live` with the limit before it runs."
  {:add         {:from nil   :to :open :next 1 :live 1  :done 0 :limit :<}
   :complete    {:from :open :to :done :next 0 :live 0  :done 1}
   :reopen      {:from :done :to :open :next 0 :live 0  :done -1}
   :remove-open {:from :open :to :gone :next 0 :live -1 :done 0}
   :remove-done {:from :done :to :gone :next 0 :live -1 :done -1}})

(def twins
  "Defective twins of `moves`, each with one changed value."
  {:over-limit  (update moves :add dissoc :limit)
   :off-by-one  (assoc-in moves [:add :limit] :<=)
   :wrong-count (assoc-in moves [:complete :done] 0)
   :id-reuse    (assoc-in moves [:add :next] 0)
   :resurrect   (assoc-in moves [:reopen :from] :gone)})

(def initial
  "No entry yet; the first id is 1."
  {:items [] :next 1 :live 0 :done 0})

;; -----------------------------------------------------------------------------
;; The machine in Clojure
;; -----------------------------------------------------------------------------

(defn step
  "The state after `move` on the entry at `position` (ignored by `:add`), or nil
   when the move is not allowed in `state`."
  [moves limit {:keys [items live] :as state} [move position]]
  (let [{:keys [from to] :as row} (get moves move)
        allowed? (and (case (:limit row) :< (< live limit) :<= (<= live limit) nil true)
                      (or (nil? from) (= from (get items position))))]
    (when allowed?
      (-> (merge-with + (dissoc state :items) (select-keys row [:next :live :done]))
          (assoc :items (if from (assoc items position to) (conj items to)))))))

(defn choices
  "Every `[move position]` allowed in `state`."
  [moves limit {:keys [items] :as state}]
  (for [[move {:keys [from]}] (sort-by key moves)
        position (if from (range (count items)) [nil])
        :when (step moves limit state [move position])]
    [move position]))

(defn claim-holds?
  "What the theorem says, asked of one `state`."
  [limit {:keys [items next live done]}]
  (let [n #(count (filter % items))]
    (and (= live (n #{:open :done})) (= done (n #{:done}))
         (<= live limit) (= next (inc (count items))))))

;; -----------------------------------------------------------------------------
;; The machine and its theorem for the kernel
;; -----------------------------------------------------------------------------
;; Forms for Ansatz, as data: nothing here needs the prover. `p` is a prefix that
;; keeps the names of one run apart from every other name the kernel holds.

(def ^:private statuses [:open :done :gone])

(def ^:private measures
  "Measure of a list -> what an entry of each status adds to it."
  {"opens" {:open 1 :done 0 :gone 0}
   "dones" {:open 0 :done 1 :gone 0}
   "size"  {:open 1 :done 1 :gone 1}})

(defn- named [p suffix] (symbol (str p "_" suffix)))
(defn- status-type [p] (named p "Status"))
(defn- entries [p] (list 'List (status-type p)))
(defn- status [p s] (symbol (str (status-type p) "." (name s))))
(defn- entry-at [p items position s]
  (let [option (list 'Option (status-type p))]
    (list '= option (list (named p "at") items position)
          (list 'Option.some (status-type p) (status p s)))))

(defn definitions
  "The status type, lists of entries, and the three measures by recursion."
  [p]
  (let [S (status-type p) L (entries p)
        snoc (named p "snoc") at (named p "at") put (named p "put")]
    (into
     [(list* 'ansatz.core/inductive S [] (map (comp list symbol name) statuses))
      (list 'ansatz.core/defn snoc ['l :- L 'v :- S] L
            (list 'match 'l 'nil '(cons v nil) '(cons x xs) (list 'cons 'x (list snoc 'xs 'v))))
      (list 'ansatz.core/defn at ['l :- L 'i :- 'Nat] (list 'Option S)
            (list 'match 'l 'nil (list 'Option.none S)
                  '(cons x xs) (list 'match 'i 'zero (list 'Option.some S 'x)
                                     '(succ k) (list at 'xs 'k))))
      (list 'ansatz.core/defn put ['l :- L 'i :- 'Nat 'v :- S] L
            (list 'match 'l 'nil 'nil
                  '(cons x xs) (list 'match 'i 'zero '(cons v xs)
                                     '(succ k) (list 'cons 'x (list put 'xs 'k 'v)))))]
     (mapcat (fn [[measure weights]]
               (let [f (named p measure) w (named p (str measure "_of"))]
                 [(list 'ansatz.core/defn w ['x :- S] 'Int
                        (list* 'match 'x (mapcat (fn [s] [(symbol (name s)) (weights s)]) statuses)))
                  (list 'ansatz.core/defn f ['l :- L] 'Int
                        (list 'match 'l 'nil 0 '(cons x xs) (list '+ (list w 'x) (list f 'xs))))])))
     (sort-by key measures))))

(defn lemmas
  "How each measure changes when an entry is added at the end and when the entry
   at a position is replaced, each by induction on the list."
  [p]
  (let [S (status-type p) L (entries p)
        snoc (named p "snoc") at (named p "at") put (named p "put")]
    (vec
     (for [measure (sort (keys measures))
           :let [f (named p measure) w (named p (str measure "_of"))]
           lemma [{:theorem (named p (str measure "_snoc"))
                   :params ['l :- L 'v :- S]
                   :prop (list '= 'Int (list f (list snoc 'l 'v)) (list '+ (list f 'l) (list w 'v)))
                   :tactics ['(induction l) (list 'all_goals (list 'grind (str f) (str snoc)))]}
                  {:theorem (named p (str measure "_put"))
                   :params ['l :- L 'i :- 'Nat 'v :- S 'o :- S
                            'h :- (list '= (list 'Option S) (list at 'l 'i) (list 'Option.some S 'o))]
                   :prop (list '= 'Int (list f (list put 'l 'i 'v))
                               (list '- (list '+ (list f 'l) (list w 'v)) (list w 'o)))
                   :tactics ['(induction l generalizing i) (list 'simp_all [at]) '(cases i)
                             (list 'all_goals (list 'simp_all [f put at]))
                             '(all_goals (omega))]}]]
       lemma))))

(defn- plus [term n]
  (cond (zero? n) term (neg? n) (list '- term (- n)) :else (list '+ term n)))

(defn- fields-of [{:keys [from]}]
  (cond-> '[items next live done] from (conj 'i)))

(defn- constructor-name [p machine move]
  (symbol (str (named p machine) "." (name move))))

(defn relation
  "The states `machine` can reach under `limit`, as an inductive relation: the
   initial state, and one constructor per move of `moves`."
  [p machine moves]
  (let [reach (named p machine) L (entries p)
        types {'items L 'next 'Int 'live 'Int 'done 'Int 'i 'Nat}]
    (concat
     (list 'ansatz.core/inductive reach '[limit Int] :in 'Prop
           :indices ['items L 'next 'Int 'live 'Int 'done 'Int]
           (list 'start :where [(list 'List.nil (status-type p)) 1 0 0]))
     (for [[move {:keys [from to limit] :as row}] (sort-by key moves)]
       (concat [(symbol (name move))]
               (map (fn [field] [field (types field)]) (fields-of row))
               [['p (list reach 'limit 'items 'next 'live 'done)]]
               (when limit [['b (list (symbol (name limit)) 'Int 'live 'limit)]])
               (when from [['g (entry-at p 'items 'i from)]])
               [:where [(if from
                          (list (named p "put") 'items 'i (status p to))
                          (list (named p "snoc") 'items (status p to)))
                        (plus 'next (:next row)) (plus 'live (:live row))
                        (plus 'done (:done row))]])))))

(defn- move-case
  "The case of one move: state what the move does to each measure and take the
   four parts of the induction hypothesis, then close each part of the claim on
   its own with `omega`, which is slow on a conjunction of equations."
  [p move {:keys [from to limit] :as row}]
  (concat
   (list 'case (concat [(symbol (name move))] (fields-of row) ['p] (when limit ['b])
                       (when from ['g]) ['ih]))
   (for [[measure weights] (sort-by key measures)
         :let [f (named p measure)
               lemma (named p (str measure (if from "_put" "_snoc")))
               added (list '+ (list f 'items) (weights to))
               after (if from
                       (list (named p "put") 'items 'i (status p to))
                       (list (named p "snoc") 'items (status p to)))]]
     (list 'have (symbol (str "k_" measure))
           (list '= 'Int (list f after) (if from (list '- added (weights from)) added))
           (if from
             (list lemma 'items 'i (status p to) (status p from) 'g)
             (list lemma 'items (status p to)))))
   '[(have ih1 := (And.left ih))
     (have ih2 := (And.left (And.right ih)))
     (have ih3 := (And.left (And.right (And.right ih))))
     (have ih4 := (And.right (And.right (And.right ih))))
     (clear ih)
     (constructor) (omega)
     (constructor) (omega)
     (constructor) (omega)
     (omega)]))

(defn induction-theorem
  "The theorem about every state `machine` reaches, for any limit from 0 up and
   any number of entries, by induction on the run that reaches it."
  [p machine moves]
  (let [f #(list (named p %) 'items)]
    {:theorem (named p (str machine "_claim"))
     :params ['limit :- 'Int 'nonneg :- '(<= Int 0 limit)
              'items :- (entries p) 'next :- 'Int 'live :- 'Int 'done :- 'Int
              'h :- (list (named p machine) 'limit 'items 'next 'live 'done)]
     :prop (list 'And (list '= 'Int 'live (list '+ (f "opens") (f "dones")))
                 (list 'And (list '= 'Int 'done (f "dones"))
                       (list 'And '(<= Int live limit)
                             (list '= 'Int 'next (list '+ (f "size") 1)))))
     :tactics (into ['(induction h)
                     (list 'case 'start (list 'simp (mapv #(named p %) (sort (keys measures))))
                           '(all_goals (omega)))]
                    (map (fn [[move row]] (move-case p move row)))
                    (sort-by key moves))}))

(defn run-theorem
  "The theorem `label` that `machine` reaches the state `step` computes for `run`,
   a sequence of `[move position]`, under the number `limit`. The kernel accepts
   it only when every step of `run` is a step of `relation`."
  [p machine moves limit run label]
  (let [S (status-type p)
        list-of (fn [items] (reduce (fn [tail s] (list 'List.cons (status p s) tail))
                                    (list 'List.nil S) (rseq items)))
        fields (fn [{:keys [items next live done]}] [(list-of items) next live done])
        reached (fn [state] (list* (named p machine) limit (fields state)))
        states (vec (reductions #(step moves limit %1 %2) initial run))
        nth-name (fn [prefix n] (symbol (str prefix n)))]
    {:theorem (named p label)
     :params []
     :prop (reached (peek states))
     :tactics
     (-> [(list 'have 's0 (reached initial) (list (constructor-name p machine :start) limit))]
         (into (mapcat
                (fn [n [move position]]
                  (let [{:keys [items live] :as state} (states n)
                        {:keys [from] bound :limit} (get moves move)]
                    (concat
                     (when bound
                       [(list 'have (nth-name "b" n) (list (symbol (name bound)) 'Int live limit))
                        '(omega)])
                     (when from
                       [(list 'have (nth-name "g" n)
                              (entry-at p (list-of items) position from) 'rfl)])
                     [(list 'have (nth-name "s" (inc n)) (reached (states (inc n)))
                            (concat [(constructor-name p machine move) limit] (fields state)
                                    (when from [position]) [(nth-name "s" n)]
                                    (when bound [(nth-name "b" n)])
                                    (when from [(nth-name "g" n)])))])))
                (range) run))
         (conj (list 'exact (nth-name "s" (count run)))))}))
