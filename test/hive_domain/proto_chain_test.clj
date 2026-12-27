(ns hive-domain.proto-chain-test
  "The proto-first chain runs end to end on handover.proto and prints what each
   stage established, with its stamp. Without recife or the kernel on the
   classpath those two stages say `:skipped`; with them (the command in
   `hive-domain.proto-chain`) every law carries the stamp its stage earned."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.proto-chain :as chain]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private invariants
  #{:handover/open-holds-nothing :handover/declared-is-positive :handover/confirmed-is-declared})

(deftest the-proto-runs-through-every-stage
  (let [rows (chain/run)
        by-stage (into {} (map (juxt :stage identity)) rows)
        stamp #(get-in by-stage [% :stamp])]
    (chain/print-table rows)
    (testing "every stage that ran established what it claims"
      (is (= [] (vec (remove :ok? rows))) (pr-str (remove :ok? rows))))
    (testing "the protovalidate bounds reach the state schema"
      (is (= [:map {:closed true} [:status :handover/status]
              [:declared [:int {:min 0, :max 2}]] [:confirmed [:int {:min 0, :max 2}]]]
             (get-in by-stage [:proto->domain-spec :established :state-schema]))))
    (testing "the defective twin is refused at generation, naming the transition"
      (is (= [[[:handover/machine :transition :handover/contest]
               :enabled-transition-leaves-finite-state-domain]]
             (get-in by-stage [:defective-twin-refused :established :refusals]))))
    (testing "the protobuf-JSON tree yields four proven refinement obligations and a stamped function"
      (is (= (if (= :proven (stamp :proto->refinement-tree)) {:proven 4} {:unproven 4})
             (get-in by-stage [:proto->refinement-tree :established :stamps])))
      (is (= (if (= :proven (stamp :proto->refinement-tree)) {:proof 4} {:evidence 4})
             (get-in by-stage [:proto->refinement-tree :established :rules])))
      (is (true? (get-in by-stage [:proto->refinement-tree :established :agrees])))
      (is (= :refine-lower/refuted
             (get-in by-stage [:defective-refinement-refused :established :reason])))
      (is (= :refine/s.3.1.assign
             (get-in by-stage [:defective-refinement-refused :established :obligation]))))
    (testing "the explorer and recife see the same five states"
      (is (= 5 (get-in by-stage [:explorer+mutants :established :states])))
      (when (= :model-checked (stamp :model-check))
        (is (= 5 (get-in by-stage [:model-check :established :distinct-states])))
        (is (= false (get-in by-stage [:model-check :established :options :no-deadlock])))))
    (testing "with the kernel, each invariant is proven and the record's stamp is current"
      (when (= :proven (stamp :kernel-proofs))
        (is (= (zipmap invariants (repeat :proven))
               (get-in by-stage [:defmachine-stamp :established :invariants])))))
    (testing "the bundle is verified exactly when recife model-checked; the kernel only upgrades invariants to :proven"
      (is (= (if (= :model-checked (stamp :model-check)) :verified :model-check-skipped)
             (stamp :evidence-bundle)))
      (is (= (zipmap invariants (repeat (if (= :proven (stamp :kernel-proofs))
                                          :proven
                                          (if (= :model-checked (stamp :model-check))
                                            :model-checked
                                            :unproven))))
             (get-in by-stage [:defmachine-stamp :established :invariants]))))
    (testing "liveness is model-checked exactly when recife ran, with or without the kernel"
      (is (= {:handover/declared-is-settled
              (if (= :model-checked (stamp :model-check)) :model-checked :unproven)}
             (get-in by-stage [:defmachine-stamp :established :liveness]))))
    (testing "a skipped model check is reported as skipped, never as a pass or a failure"
      (when (= :skipped (stamp :model-check))
        (is (= :model-check-skipped (stamp :evidence-bundle)))))))
