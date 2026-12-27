(ns hive-domain.transition-process-test
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.test.check.generators :as gen]
            [hive-domain.emit.recife]
            [hive-test.trifecta :refer [deftrifecta]]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- expand [machine-id moves]
  (binding [*ns* (the-ns 'hive-domain.transition-process-test)]
    ;; The dispatcher expands to one layer macro; expand that layer too, so
    ;; this is the whole form the process contributes.
    (macroexpand-1
     (macroexpand-1
      (list 'hive-domain.emit.recife/deftransition-process
            (with-meta 'settlement (if (map? moves) {:fair+ true} {:fair true}))
            machine-id moves 'advance)))))

(deftrifecta transition-process hive-domain.transition-process-test/expand
  {:golden-path "test/golden/transition_process.edn"
   :apply? true
   :cases '{:independent [:business/board
                         {:transition :sales/retry
                          :input {:token unbound :payload (never execute)}}]
            :explorer [:business/board
                       [{:transition :sales/retry :input :one}
                        {:transition :support/retry :input :one}]]}
   :gen (gen/let [a gen/small-integer
                  b gen/small-integer]
          [:business/board [{:transition :sales/retry :input {:a a :b b}}
                            {:transition :sales/retry :input {:a a :b (inc b)}}
                            {:transition :support/retry :input {:a a :b b}}]])
   :property-type :oracle
   :oracle (fn [machine moves]
             (expand machine (mapv #(update % :input (fn [{:keys [a b]}] (array-map :b b :a a)))
                                   (reverse moves))))})

(deftest expansion-does-not-evaluate-or-validate-a-declaration
  (let [form (expand :business/board '{:transition :sales/retry :input (throw (unbound))})]
    (is (= 'recife.core/defproc (first form)))
    (is (= '(quote {:transition :sales/retry :input (throw (unbound))})
           (last (last (first (vals (nth form 3)))))))))

(deftest identity-includes-all-three-coordinates
  (let [move '{:transition :sales/retry :input {:token unbound}}
        id (fn [machine actions] (get-in (nth (expand machine actions) 2) [:local :pc]))]
    (is (= 4 (count (into #{} [(id :sales/board move)
                              (id :support/board move)
                              (id :sales/board (assoc move :transition :support/retry))
                              (id :sales/board (assoc move :input '(unbound)))]))))
    (is (not= (id :sales/board [move]) (id :support/board [move])))
    (is (= {:fair+ true} (meta (second (expand :sales/board move)))))
    (is (= {:fair true} (meta (second (expand :sales/board [move])))))))

(defn- expand-layer [process-macro machine-id moves]
  (binding [*ns* (the-ns 'hive-domain.transition-process-test)]
    (macroexpand-1 (list process-macro (with-meta 'settlement {:fair true}) machine-id moves 'advance))))

(deftest deftransition-process-dispatches-to-one-layer-per-move-shape
  (let [move '{:transition :sales/retry :input {:token unbound}}
        moves [move {:transition :support/retry :input :one}]
        outer (fn [moves]
                (binding [*ns* (the-ns 'hive-domain.transition-process-test)]
                  (macroexpand-1 (list 'hive-domain.emit.recife/deftransition-process
                                       (with-meta 'settlement {:fair true}) :business/board moves 'advance))))]
    (is (= (list 'hive-domain.emit.recife/transition-step 'settlement :business/board move 'advance)
           (outer move)))
    (is (= (list 'hive-domain.emit.recife/transition-choice 'settlement :business/board moves 'advance)
           (outer moves)))
    (is (= {:fair true} (meta (second (outer moves)))))
    (testing "each layer expands on its own to what the dispatcher reaches"
      (is (= (expand :business/board move)
             (expand-layer 'hive-domain.emit.recife/transition-step :business/board move)))
      (is (= (expand :business/board moves)
             (expand-layer 'hive-domain.emit.recife/transition-choice :business/board moves))))))