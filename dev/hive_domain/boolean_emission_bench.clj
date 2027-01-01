(ns hive-domain.boolean-emission-bench
  "Nanoseconds per call of emitted `:and` and `:or`, and of the bootstrap
   decision that uses them, as the three-valued call and as plain Clojure:
     clojure -M:dev -m hive-domain.boolean-emission-bench"
  (:require [hive-domain.bootstrap :as boot]
            [hive-domain.emit.recife :as recife]
            [hive-domain.expr.collection :as collection]
            [hive-domain.refine.lower :as lower]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- sample
  "`[nanoseconds-per-call sum]` of `n` calls of `f` on 0, 1, 2 ..."
  [n f]
  (let [start (System/nanoTime)
        sum (loop [i (long 0) sum (long 0)]
              (if (= i n) sum (recur (inc i) (+ sum (long (f i))))))]
    [(/ (double (- (System/nanoTime) start)) n) sum]))

(defn- fold
  "Both emissions of `[op [:= x true] [:= y true]]`, called on two bits."
  [op]
  (let [expression [op [:= [:var :x] true] [:= [:var :y] true]]
        emit #(recife/expression-form % '{:x x :y y})
        call (fn [form]
               (let [f (eval (list 'fn '[x y] form))]
                 #(if (f (bit-test % 0) (bit-test % 1)) 1 0)))]
    {:three-valued (call (collection/operator-form expression (fn [_ e] (emit e))))
     :plain (call (emit expression))}))

(defn- currency
  "`bundle-currency` expanded without and with its declared variables."
  []
  (let [{:keys [triple domain vars]} (boot/decision :bundle-currency)
        call (fn [options]
               (let [form (:form (lower/expansion 'currency triple
                                                  (merge {:domain domain :require-stamp :unproven}
                                                         options)))
                     f (eval (list* 'fn (drop 2 (second form))))]
                 #(case (f (bit-test % 0) (bit-test % 1) (bit-test % 2))
                    :current 1 :missing 2 :stale 3)))]
    {:three-valued (call {}) :plain (call {:vars vars})}))

(defn -main
  "Print seven interleaved samples of each arm and their median."
  [& _]
  (doseq [[label arms] {:and (fold :and) :or (fold :or) :bundle-currency (currency)}]
    (dotimes [_ 3] (run! #(sample 300000 %) (vals arms)))
    (let [rounds (vec (repeatedly 7 #(update-vals arms (partial sample 1000000))))]
      (assert (apply = (map second (mapcat vals rounds))) "the arms disagree")
      (doseq [arm (keys arms)
              :let [times (sort (map (comp first arm) rounds))]]
        (println label arm "median" (format "%.1f" (nth times 3))
                 "samples" (mapv #(format "%.1f" %) times))))))
