;; Explicit-state model of the todo x reminder product, for the counts in doc/composition.md
;; (section 9.3). Documentation, not source; independent of hive-domain.
;; Run from this directory: timeout 300 bb todo_reminder.bb
;; Field names here are short (k1/i1 for link.requests.kind-1/id-1, em/co for the ghost
;; emitted/consumed counters, :req/:cancel for the two message types).
(require '[clojure.set :as set])

(def ids [1 2 3])
(defn kw [& xs] (keyword (apply str xs)))

;; ---- moves: id, owner, guard fn, update fn, write set --------------------
(defn push [s kind r]
  (let [c (:len s)]
    (-> s (assoc (kw "k" (inc c)) kind (kw "i" (inc c)) r :len (inc c))
        (update (kw "em" r) inc))))
(defn pop* [s]
  (-> s (assoc :k1 (:k2 s) :i1 (:i2 s) :k2 :none :i2 0) (update :len dec)))

(def ch-fields #{:len :k1 :i1 :k2 :i2})

(defn todo-moves [{:keys [fifo? backpressure? emit?] :or {fifo? true backpressure? true emit? true}}]
  (concat
   (for [r ids, c [0 1 2] :when (or (not backpressure?) (< c 2))]
     {:id (kw "todo.add-" r "@" c) :owner :todo
      :writes (into #{(kw "slot-" r) :next :live (kw "em" r)} (if (< c 2) ch-fields #{}))
      :guard (fn [s] (and (= (:next s) r) (< (:live s) 2) (= (:len s) c)))
      :next (fn [s] (cond-> (assoc s (kw "slot-" r) :open :next (inc r) :live (inc (:live s)))
                      (< c 2) (push :req r)))})
   (for [r ids, [t from] [[:remove-open :open] [:remove-done :done]], c [0 1 2]
         :when (or (not backpressure?) (< c 2))]
     {:id (kw "todo." (name t) "-" r "@" c) :owner :todo
      :writes (into #{(kw "slot-" r) :live :done (kw "em" r)} (if (< c 2) ch-fields #{}))
      :guard (fn [s] (and (= (get s (kw "slot-" r)) from) (= (:len s) c)))
      :next (fn [s] (cond-> (-> s (assoc (kw "slot-" r) :gone) (update :live dec)
                                (cond-> (= from :done) (update :done dec)))
                      (< c 2) (push :cancel r)))})
   (for [r ids, [t from to] [[:complete :open :done] [:reopen :done :open]]]
     {:id (kw "todo." (name t) "-" r) :owner :todo
      :writes #{(kw "slot-" r) :done}
      :guard (fn [s] (= (get s (kw "slot-" r)) from))
      :next (fn [s] (-> s (assoc (kw "slot-" r) to)
                        (update :done (if (= to :done) inc dec))))})))

;; :resend-bound k (used only with :idempotent? false, the F2 twin): deliver is enabled while
;; sent-r <= k, so at most k resends; without it deliver/lose-ack repeats with no bound.
(defn reminder-moves [{:keys [idempotent? sf? resend-bound] :or {idempotent? true}}]
  (concat
   (for [r ids]
     {:id (kw "rem.deliver-" r) :owner :reminder :writes #{(kw "sent-" r) (kw "ack-" r)}
      :guard (fn [s] (and (= (get s (kw "req-" r)) :queued) (= (get s (kw "ack-" r)) :none)
                          (if idempotent?
                            (= 0 (get s (kw "sent-" r)))
                            (or (nil? resend-bound) (<= (get s (kw "sent-" r)) resend-bound)))))
      :next (fn [s] (-> s (update (kw "sent-" r) inc) (assoc (kw "ack-" r) :pending)))})
   (when idempotent?
     (for [r ids]
       {:id (kw "rem.confirm-" r) :owner :reminder :writes #{(kw "ack-" r)}
        :guard (fn [s] (and (= (get s (kw "req-" r)) :queued) (= 1 (get s (kw "sent-" r)))
                            (= (get s (kw "ack-" r)) :none)))
        :next (fn [s] (assoc s (kw "ack-" r) :pending))}))
   (for [r ids]
     {:id (kw "rem.ack-" r) :owner :reminder :writes #{(kw "ack-" r) (kw "req-" r)}
      :guard (fn [s] (= (get s (kw "ack-" r)) :pending))
      :next (fn [s] (assoc s (kw "ack-" r) :acked (kw "req-" r) :sent))})
   (for [r ids]
     {:id (kw "rem.lose-ack-" r) :owner :reminder :writes #{(kw "ack-" r)}
      :guard (fn [s] (= (get s (kw "ack-" r)) :pending))
      :next (fn [s] (assoc s (kw "ack-" r) :none))})))

(defn consume-moves [{:keys [check-slot?]}]
  (concat
   (for [r ids]
     {:id (kw "link.consume-req-" r) :owner :link
      :writes (into ch-fields #{(kw "co" r) (kw "req-" r)})
      :guard (fn [s] (and (> (:len s) 0) (= (:k1 s) :req) (= (:i1 s) r)
                          (= (get s (kw "req-" r)) :none)
                          (or (not check-slot?) (not= :gone (get s (kw "slot-" r))))))
      :next (fn [s] (-> s pop* (update (kw "co" r) inc) (assoc (kw "req-" r) :queued)))})
   (for [r ids]
     {:id (kw "link.consume-cancel-" r) :owner :link
      :writes (into ch-fields #{(kw "co" r) (kw "req-" r)})
      :guard (fn [s] (and (> (:len s) 0) (= (:k1 s) :cancel) (= (:i1 s) r)
                          (= (get s (kw "req-" r)) :queued) (= 0 (get s (kw "sent-" r)))))
      :next (fn [s] (-> s pop* (update (kw "co" r) inc) (assoc (kw "req-" r) :cancelled)))})
   (for [r ids]
     {:id (kw "link.consume-cancel-late-" r) :owner :link
      :writes (into ch-fields #{(kw "co" r)})
      :guard (fn [s] (and (> (:len s) 0) (= (:k1 s) :cancel) (= (:i1 s) r)
                          (not (and (= (get s (kw "req-" r)) :queued) (= 0 (get s (kw "sent-" r)))))))
      :next (fn [s] (-> s pop* (update (kw "co" r) inc)))})))

(def init
  (merge {:next 1 :live 0 :done 0 :len 0 :k1 :none :i1 0 :k2 :none :i2 0}
         (into {} (for [r ids] [(kw "slot-" r) :free]))
         (into {} (for [r ids, [f v] [["req-" :none] ["sent-" 0] ["ack-" :none] ["em" 0] ["co" 0]]]
                    [(kw f r) v]))))

(defn moves [opts] (vec (concat (todo-moves opts) (reminder-moves opts) (consume-moves opts))))

(defn explore [ms]
  (loop [frontier [init] seen #{init} edges 0 dead []]
    (if-let [s (first frontier)]
      (let [succ (for [m ms :when ((:guard m) s)] ((:next m) s))]
        (recur (into (vec (rest frontier)) (remove seen succ))
               (into seen succ) (+ edges (count succ))
               (if (empty? succ) (conj dead s) dead)))
      {:states (count seen) :edges edges :dead (count dead) :seen seen :dead-states dead})))

;; ---- invariants with read sets --------------------------------------------
(defn in-ch [s kind r]
  (+ (if (and (>= (:len s) 1) (= (:k1 s) kind) (= (:i1 s) r)) 1 0)
     (if (and (>= (:len s) 2) (= (:k2 s) kind) (= (:i2 s) r)) 1 0)))
(def cross
  (concat
   (for [r ids]
     {:id (kw "P1-" r) :reads (into ch-fields #{(kw "slot-" r) (kw "req-" r)})
      :pred (fn [s] (or (not (and (= :queued (get s (kw "req-" r))) (= :gone (get s (kw "slot-" r)))))
                        (pos? (in-ch s :cancel r))))})
   (for [r ids]
     {:id (kw "P3-" r) :reads (into ch-fields #{(kw "em" r) (kw "co" r)})
      :pred (fn [s] (= (get s (kw "em" r)) (+ (get s (kw "co" r)) (in-ch s :req r) (in-ch s :cancel r))))})
   (for [r ids]
     {:id (kw "port-" r) :reads #{:len :k1 :i1 (kw "req-" r)}
      :pred (fn [s] (or (not (and (pos? (:len s)) (= :req (:k1 s)) (= r (:i1 s))))
                        (= :none (get s (kw "req-" r)))))})
   (for [r ids]
     {:id (kw "allocated-" r) :reads #{(kw "req-" r) (kw "slot-" r)}
      :pred (fn [s] (or (= :none (get s (kw "req-" r))) (not= :free (get s (kw "slot-" r)))))})))
(def P2 (for [r ids] {:id (kw "P2-" r) :pred (fn [s] (<= (get s (kw "sent-" r)) 1))}))
(def P4 [{:id :P4 :pred (fn [s] (<= (:len s) 2))}])

(defn check [opts]
  (let [ms (moves opts) {:keys [seen] :as e} (explore ms)]
    (assoc (dissoc e :seen :dead-states)
           :moves (count ms)
           :violated (sort (distinct (for [s seen, inv (concat cross P2 P4) :when (not ((:pred inv) s))]
                                       (:id inv)))))))

(defn interfering [ms inv] (count (filter #(seq (set/intersection (:writes %) (:reads inv))) ms)))

(let [ms (moves {})
      n (count ms)
      cross-obl (reduce + (map #(inc (interfering ms %)) cross))]
  (println "composite moves" n)
  (println "cross laws" (count cross) "cross obligations (Owicki-Gries)" cross-obl
           "full product for the same laws" (* (count cross) (inc n)))
  (doseq [inv cross] (println " " (:id inv) "interfering moves" (interfering ms inv)))
  (println "independent move pairs"
           (count (for [a ms b ms :when (pos? (compare (str (:id a)) (str (:id b))))
                        :when (and (empty? (set/intersection (:writes a) (:writes b)))
                                   (not= (:owner a) (:owner b)))] 1))
           "of" (/ (* n (dec n)) 2))
  (println "fixed" (check {})))
(println "F1 cons checks slot (variant, no fix needed)" (check {:check-slot? true}))
;; The F2 and F3 variants are run one at a time by variants.bb (see its header): the unbounded
;; F2 twin (no :resend-bound) does not terminate.
