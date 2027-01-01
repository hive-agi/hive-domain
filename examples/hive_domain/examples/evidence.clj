(ns hive-domain.examples.evidence
  "How to read an evidence bundle, and how a law gets the status `:tested`.

   The `prove` task gives a law the status `:proven`, `:model-checked`,
   `:unproven` or `:failed`. It runs no code of yours, so it never answers
   `:tested`. You add that yourself: run your function against the law, and
   hand the numbers of the run to `evidence/bundle`.

   Here `charge` is run on random orders. The law it must keep multiplies two
   values. hive-domain does not hand such a law to the prover, so a test is the
   evidence we have.

   Run it from the root of the repository (no prover is needed):

     clojure -M:dev -m hive-domain.examples.evidence"
  (:require [clojure.java.io :as io]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.module :as module]
            [hive-domain.values :as values]
            [clojure.string :as str]
            [hive-domain.evidence.ownership :as ownership])
  (:import [java.util Random]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def law
  "The law `charge` must keep."
  :tickets/total-is-seats-times-price)

(defn box-office
  "The spec of `examples/box-office`, read as data."
  []
  (module/read-spec (module/describe (io/file "examples" "box-office"))))

(defn charge
  "The bill of an order."
  [{:keys [seats price]}]
  {:total (* seats price)})

(defn run-test
  "Run `f` on `trials` random orders. Answers `{:seeds :trials}` when every
   answer keeps the law, and `{:broken-by order}` at the first that does not."
  [spec f seed trials]
  (let [orders (values/values (get-in spec [:types :tickets/order]))
        law-holds? (domain/relation-predicate spec law)
        random (Random. seed)
        sample (repeatedly trials #(nth orders (.nextInt random (count orders))))
        broken (first (remove #(law-holds? % (f %)) sample))]
    (if broken
      {:broken-by broken}
      {:seeds [seed] :trials trials})))

(defn- entries
  "Every entry of `bundle` about the law `law-id`: the one of the law itself,
   and one for each machine that checks it."
  [bundle law-id]
  (->> (vals (:machines bundle))
       (mapcat (juxt :invariants :liveness))
       (cons (:laws bundle))
       (keep #(get % law-id))))

(defn strongest
  "What `bundle` says about the law `law-id`: the entry that failed, if one
   did, or else the entry with the strongest status."
  [bundle law-id]
  (let [found (entries bundle law-id)]
    (or (first (filter #(= :failed (:status %)) found))
        (apply max-key (comp evidence/strength :status) found))))

(defn- because
  "The evidence behind `entry`, in words."
  [{:keys [status obligations model-checked tested refuted assumes-fairness]}]
  (case status
    :proven        (let [n (max 1 (count obligations))]
                     (str n (if (= 1 n) " proof" " proofs") " checked by the kernel"
                          (when assumes-fairness
                            (str ", assuming " (str/join " and " (ownership/fairness-text
                                                                 assumes-fairness))))))
    :model-checked (str "holds in the model, " (:distinct-states model-checked) " states visited")
    :tested        (str (:trials tested) " trials passed")
    :failed        (let [states (map :hive-domain/state (get-in refuted [:counterexample :states]))]
                     (str "broken after " (dec (count states)) " steps, in " (pr-str (last states))))
    :unproven      "no evidence"))

(defn- premise-line
  "The last line of `summary`, in a vector, or nil when `bundle` has both
   premise lists and names no law whose `:when` never holds."
  [{:keys [vacuous-premises] :as bundle}]
  (cond
    (seq vacuous-premises)
    [(apply str "premise never holds, so the law says nothing: "
            (interpose ", " (map name (sort (keys vacuous-premises)))))]
    (not-every? #(contains? bundle %) [:vacuous-premises :unknown-premises])
    ["premises not judged: a premise list is missing from this bundle"]))

(defn summary
  "One line for each law of `bundle`: its name, its status and why. It also says
   when nobody could tell whether the `:when` of the law ever holds: if it never
   does, the law says nothing, proven or not. One more line at the end names the
   laws whose `:when` never holds, or says that the bundle does not tell."
  [bundle]
  (concat
   (for [id (sort (keys (:laws bundle)))
         :let [entry (strongest bundle id)
               unknown (get-in bundle [:unknown-premises id :reason])]]
     (str (name id) ": " (name (:status entry)) ", " (because entry)
          (when unknown (str ", premise not judged: " (name unknown)))))
   (premise-line bundle)))

(defn bundle-with
  "The evidence bundle of `spec` with the test runs `tests`, and no proof."
  [spec tests]
  (evidence/bundle (domain/compile-domain spec)
                   {:module "box-office" :tests tests}))

(defn -main
  "With the path of an evidence bundle: print what it says about each law.
   Without one: print the status of each law before and after a test run."
  [& [bundle-file]]
  (if bundle-file
    (run! println (summary (evidence/read bundle-file)))
    (let [spec (box-office)
          run (run-test spec charge 7 100)]
      (println "before the test")
      (doseq [line (summary (bundle-with spec {}))] (println " " line))
      (println "after the test")
      (doseq [line (summary (bundle-with spec {law run}))] (println " " line)))))
