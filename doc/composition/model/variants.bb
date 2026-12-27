;; Driver for doc/composition.md section 9.3. Documentation, not source.
;; Loads the defs of todo_reminder.bb, restates P1, and runs ONE product per invocation:
;;   timeout 120 bb variants.bb                                   ; fixed product, ids 1..3
;;   timeout 120 bb variants.bb F2-k1 '{:idempotent? false :resend-bound 1}'
;;   timeout 120 bb variants.bb F3-ids2 '{:backpressure? false}' '[1 2]'
;; Arguments: label, move options (EDN map), optional id set (EDN vector, default [1 2 3]).
;; Never run the F2 twin without :resend-bound: its state space has no bound.
(require '[clojure.java.io :as io] '[clojure.edn :as edn])

(def args *command-line-args*)
(def label (or (first args) "fixed"))
(def opts (if (second args) (edn/read-string (second args)) {}))
(def ids-override (when (nth args 2 nil) (edn/read-string (nth args 2))))

(when ids-override (def ids ids-override))
(with-open [r (java.io.PushbackReader. (io/reader "todo_reminder.bb"))]
  (doseq [f (take-while some? (repeatedly #(read {:eof nil} r)))]
    (when (and (#{'def 'defn 'require} (first f))
               (not (and ids-override (= '(def ids) (take 2 f)))))
      (eval f))))

;; faster BFS
(defn explore [ms]
  (loop [frontier (conj clojure.lang.PersistentQueue/EMPTY init) seen #{init} edges 0 dead []]
    (if-let [s (peek frontier)]
      (let [succ (for [m ms :when ((:guard m) s)] ((:next m) s))
            fresh (remove seen (distinct succ))]
        (recur (into (pop frontier) fresh) (into seen fresh) (+ edges (count succ))
               (if (empty? succ) (conj dead s) dead)))
      {:states (count seen) :edges edges :dead (count dead) :seen seen :dead-states dead})))

;; P1 restated: a removed todo whose reminder is queued and not yet sent has its Cancel in flight.
(def P1b (for [r ids]
           {:id (kw "P1b-" r)
            :pred (fn [s] (or (not (and (= :queued (get s (kw "req-" r))) (= 0 (get s (kw "sent-" r)))
                                        (= :gone (get s (kw "slot-" r)))))
                              (pos? (in-ch s :cancel r))))}))
(def Pc (for [r ids] {:id (kw "cancelled-sent-nothing-" r)
                      :pred (fn [s] (or (not= :cancelled (get s (kw "req-" r))) (= 0 (get s (kw "sent-" r)))))}))
(def laws (concat P1b Pc (remove #(.startsWith (name (:id %)) "P1-") cross) P2 P4))

;; Type check of the reminder's sent-r field: [:int {:min 0 :max 2}].
(defn outside-type [s] (some #(> (get s (kw "sent-" %)) 2) ids))

(let [ms (moves opts) {:keys [seen dead-states] :as e} (explore ms)
      terminal-next (inc (count ids))]
  (println label {:ids ids :opts opts} (dissoc e :seen :dead-states) :moves (count ms)
           :over-limit (> (count seen) 10000)
           :outside-type (boolean (some outside-type seen))
           :violated (sort (distinct (for [s seen, inv laws :when (not ((:pred inv) s))] (:id inv))))
           :dead-sample (first (remove #(and (= terminal-next (:next %)) (= 0 (:len %))) dead-states))))
