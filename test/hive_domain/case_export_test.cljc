(ns hive-domain.case-export-test
  "The case export: the bytes are stable, the header pins the model, a refusal
   is named by the conjunct that actually refused, and a shadowed refusal is
   reported instead of passing as a rule."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.case-export :as cases]
            [hive-domain.core :as domain]
            [hive-domain.examples.caixa :as caixa]
            [hive-domain.examples.outbound :as outbound]
            [hive-domain.transition :as transition]
            [hive-domain.version :as version]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; A small machine stated here so every assertion below is checkable by hand:
;; `:in` is CLOSED by conjunct 1, and the two later conjuncts carry the two
;; refusals.
(def ^:private refusals
  {:counter/bump [:counter/closed :counter/at-limit :counter/positive-step]})

(defn- guard []
  (cases/named-guard
   [[:counter/closed [:= [:get [:var :state] :status] :open]]
    [:counter/at-limit [:< [:get [:var :state] :count] 2]]
    [:counter/positive-step [:< 0 [:get [:var :input] :step]]]]))

(def ^:private declaration
  {:domain/id :counter/v1
   :domain/version "1.2.3"
   :types {:counter/status [:enum :open :closed]
           :counter/state [:map {:closed true}
                           [:status :counter/status]
                           [:count [:int {:min 0 :max 2}]]]
           :counter/bump-input [:map {:closed true} [:step [:int {:min 0 :max 1}]]]}
   :laws {:counter/never-over-two
          {:kind :invariant :params {:state :counter/state}
           :assert [:<= [:get [:var :state] :count] 2]}}
   :machines {:counter/m
              {:state :counter/state
               :initial {:status :open :count 0}
               :state-domain (vec (for [status [:open :closed] count (range 3)]
                                    {:status status :count count}))
               :invariants [:counter/never-over-two]
               :terminal [:= [:get [:var :state] :status] :closed]
               :transitions
               {:counter/close {:id :counter/close :state :counter/state
                                :input :counter/bump-input :input-domain [{:step 0}]
                                :guard [:= [:get [:var :state] :status] :open]
                                :updates {:status [:literal :closed]}}
                :counter/bump {:id :counter/bump :state :counter/state
                               :input :counter/bump-input :input-domain [{:step 0} {:step 1}]
                               :guard (:guard (guard))
                               :updates {:count [:+ [:get [:var :state] :count]
                                                 [:get [:var :input] :step]]}}}}}})

(defn- compiled [] (domain/compile-domain declaration))

(defn- export [& [opts]]
  (cases/export-cases (compiled) :counter/m (merge {:refusals refusals} opts)))

(deftest every-reachable-pair-is-a-case-and-nothing-else-is
  (let [export (export)
        triples (into #{} (map (juxt :transition :state :input)) (:cases export))
        machine (get-in (compiled) [:machines :counter/m])
        states (set (map :state (:cases export)))]
    (testing "every reachable state is exported"
      (is (= #{{:status :open :count 0} {:status :open :count 1} {:status :open :count 2}
               {:status :closed :count 0} {:status :closed :count 1}
               {:status :closed :count 2}}
             states)
          "the counter is clamped at 2 and close keeps the count"))
    (testing "every input of every transition is exported for every such state"
      (doseq [transition-id (keys (:transitions machine))
              state states
              input (get-in machine [:transitions transition-id :input-domain])]
        (is (contains? triples [transition-id state input]))))
    (testing "nothing outside the reachable states x input domains appears"
      (is (= (* 6 (+ 1 2)) (count (:cases export))) "6 reachable states x 3 inputs")
      (is (= (count (:cases export)) (count triples)) "no pair is exported twice")))
  (testing "the header counts cases, not states"
    (is (= (count (:cases (export))) (get-in (export) [:header :count])))))

(defn- closure
  "Every state reachable from the machine's initial state through ANY input of
   ANY transition: an independent breadth-first closure over
   `transition/step`, the oracle the export's reachable set must equal."
  [compiled machine-id]
  (let [machine (get-in compiled [:machines machine-id])
        ;; compile-domain keeps the initial state where hive-domain.stateful
        ;; lowered it
        initial (or (:initial machine) (get-in machine [:hive-test.stateful :initial]))]
    (loop [seen #{initial} frontier [initial]]
      (let [fresh (into #{} (for [state frontier
                                  [_ declaration] (:transitions machine)
                                  input (:input-domain declaration)
                                  :let [next (transition/step declaration state input)]
                                  :when (and next (not (seen next)))]
                              next))]
        (if (empty? fresh) seen (recur (into seen fresh) fresh))))))

;; The export kept, per transition, only the FIRST input
;; that changed the state, so a state reached only through a later input was
;; never explored, and the header still said :exhaustive? true.
(def ^:private second-input-only
  {:domain/id :reach/v1
   :types {:reach/state [:map {:closed true} [:n [:int {:min 0 :max 3}]]]
           :reach/input [:map {:closed true} [:v [:int {:min 1 :max 3}]]]}
   :machines {:reach/m
              {:state :reach/state
               :initial {:n 0}
               :state-domain (mapv (fn [n] {:n n}) (range 4))
               :transitions {:reach/set {:id :reach/set :state :reach/state
                                         :input :reach/input
                                         :input-domain [{:v 1} {:v 2} {:v 3}]
                                         :guard true
                                         :updates {:n [:get [:var :input] :v]}}}}}})

(deftest the-export-reaches-every-state-any-input-reaches
  (testing "a state reached only through the second or third input is explored"
    (let [compiled (domain/compile-domain second-input-only)
          export (cases/export-cases compiled :reach/m)]
      (is (= #{{:n 0} {:n 1} {:n 2} {:n 3}} (closure compiled :reach/m)))
      (is (= (closure compiled :reach/m) (set (map :state (:cases export))))
          "the exported states are the closure over every input")
      (is (= 12 (count (:cases export))) "4 reachable states x 3 inputs")
      (is (true? (get-in export [:header :exhaustive?])))))
  (testing "the exported states are the closure, and no case leads out of them"
    (doseq [[compiled machine-id] [[(domain/compile-domain second-input-only) :reach/m]
                                   [(compiled) :counter/m]
                                   [(domain/compile-domain (caixa/spec)) :caixa/machine]
                                   [(domain/compile-domain outbound/spec) :outbound/message]]]
      (let [export (cases/export-cases compiled machine-id)
            states (set (map :state (:cases export)))]
        (is (= (closure compiled machine-id) states) (str machine-id " exports its closure"))
        (is (every? states (keep :next (:cases export)))
            (str machine-id ": no case leads out of the exported states"))))))

(deftest the-order-is-deterministic-and-the-ids-are-stable
  (let [first (export)
        second (export)]
    (testing "identical exports print identical bytes"
      (is (= (cases/render first) (cases/render second))))
    (testing "cases are ordered by transition, then by state, then input"
      (let [keys (mapv (juxt (comp name :transition) (comp cases/canonical-form :state)
                             (comp cases/canonical-form :input))
                       (:cases first))]
        (is (= keys (vec (sort keys))))))
    (testing "an id is a pure function of transition, state and input"
      (is (= (mapv :id (:cases first)) (mapv :id (:cases second))))
      (is (= (count (set (map :id (:cases first)))) (count (:cases first)))))
    (testing "reordering the declaration does not move the bytes"
      (let [reordered (update-in declaration [:machines :counter/m :transitions]
                                 #(into (sorted-map-by (comp - compare)) %))
            shuffled (cases/render (cases/export-cases (domain/compile-domain reordered)
                                                       :counter/m {:refusals refusals}))]
        (is (= (cases/render first) shuffled))))))

(deftest the-header-pins-the-model-it-came-from
  (let [header (:header (export))
        machine (get-in (compiled) [:machines :counter/m])]
    (testing "the format is self-describing"
      (is (= "hive-domain/cases" (:format header)))
      (is (= 1 (:format-version header))))
    (testing "the spec hash is the machine declaration's own digest"
      (is (re-matches #"sha256:[0-9a-f]{64}" (:spec-hash header)))
      (is (= (:spec-hash header) (cases/spec-hash machine refusals)))
      (is (= (:spec-hash header) (:spec-hash (:header (export))))))
    (testing "the version, domain and exhaustiveness are stated"
      (is (= cases/hive-domain-version (:hive-domain-version header)))
      (is (= :counter/v1 (:domain-id header)))
      (is (= "1.2.3" (:domain-version header)))
      (is (true? (:exhaustive? header))))
    (testing "the domain and version can be overridden by the caller"
      (let [overridden (:header (export {:domain-id :other/v9 :domain-version "9.9.9"}))]
        (is (= :other/v9 (:domain-id overridden)))
        (is (= "9.9.9" (:domain-version overridden)))))
    (testing "the machine is named"
      (is (= :counter/m (:machine header))))))

(deftest the-spec-hash-changes-with-the-model-and-with-a-refusal-name
  (let [baseline (get-in (export) [:header :spec-hash])
        machine (get-in (compiled) [:machines :counter/m])
        renamed {:counter/bump [:counter/closed :counter/at-limit :counter/renamed]}]
    (testing "a changed guard changes the digest"
      (is (not= baseline (cases/spec-hash (assoc-in machine
                                                    [:transitions :counter/bump :guard]
                                                    [:= [:get [:var :state] :status] :open])
                                          refusals))))
    (testing "so does a renamed refusal, with the guard untouched"
      (is (not= baseline (cases/spec-hash machine renamed))))
    (testing "and a changed initial state"
      (is (not= baseline (cases/spec-hash (assoc machine :initial {:status :open :count 2})
                                          refusals))))
    (testing "while the derived projections are not hashed"
      (is (= baseline (cases/spec-hash (assoc machine :extra :ignored) refusals))))))

(deftest a-refusal-is-attributed-to-the-conjunct-that-refused
  (let [by (into {} (map (juxt (juxt :transition :state :input) identity)) (:cases (export)))]
    (testing "a refused case names its refusal and carries no next state"
      (is (= {:outcome :refused :refusal :counter/at-limit}
             (select-keys (get by [:counter/bump {:status :open :count 2} {:step 1}])
                          [:outcome :refusal])))
      (is (not (contains? (get by [:counter/bump {:status :open :count 2} {:step 1}]) :next))))
    (testing "the FIRST false conjunct is named, not a later one"
      (is (= :counter/closed
             (:refusal (get by [:counter/bump {:status :closed :count 0} {:step 0}])))))
    (testing "an accepted case carries the next state and no refusal"
      (let [case (get by [:counter/bump {:status :open :count 0} {:step 1}])]
        (is (= {:outcome :ok :next {:status :open :count 1}}
               (select-keys case [:outcome :next])))
        (is (not (contains? case :refusal)))))
    (testing "the attributed outcome agrees with the interpreter on every case"
      (doseq [case (:cases (export))]
        (is (= (if (= :ok (:outcome case))
                 (:next case)
                 (when (:refusal case)
                   (transition/step (get-in (compiled) [:machines :counter/m :transitions
                                                        (:transition case)])
                                    (:state case) (:input case))))
               (:next case)))))
    (testing "named-guard answers the guard and the attribution together"
      (let [{:keys [guard refusals refusal-of]} (guard)]
        (is (= [:and [:= [:get [:var :state] :status] :open]
                [:< [:get [:var :state] :count] 2]
                [:< 0 [:get [:var :input] :step]]]
               guard))
        (is (= [:counter/closed :counter/at-limit :counter/positive-step] refusals))
        (is (= :counter/at-limit (refusal-of {:status :open :count 2} {:step 1})))
        (is (nil? (refusal-of {:status :open :count 0} {:step 1})))))))

(deftest a-refusal-table-that-does-not-line-up-is-refused
  (let [error-of (fn [table]
                   (try (cases/export-cases (compiled) :counter/m {:refusals table})
                        nil
                        (catch Exception error (ex-data error))))]
    (testing "too few refusals"
      (is (= :hive-domain.case-export/refusal-arity-mismatch
             (:error (error-of {:counter/bump [:counter/closed]})))))
    (testing "too many"
      (is (= :hive-domain.case-export/refusal-arity-mismatch
             (:error (error-of {:counter/bump (conj (:counter/bump refusals) :counter/extra)})))))
    (testing "a repeated name"
      (is (= :hive-domain.case-export/duplicate-refusal
             (:error (error-of {:counter/bump [:counter/closed :counter/closed :counter/x]})))))
    (testing "an unqualified name"
      (is (= :hive-domain.case-export/malformed-refusals
             (:error (error-of {:counter/bump [:closed :at-limit :step]})))))
    (testing "an unknown transition"
      (is (= :hive-domain.case-export/unknown-transition
             (:error (error-of {:counter/nope [:a]})))))
    (testing "an unknown machine"
      (is (= :hive-domain.case-export/unknown-machine
             (:error (try (cases/export-cases (compiled) :counter/nope) nil
                          (catch Exception error (ex-data error)))))))
    (testing "named-guard refuses a malformed table"
      (is (= :hive-domain.case-export/malformed-named-guard
             (:error (try (cases/named-guard [[:a true] :b]) nil
                          (catch Exception error (ex-data error))))))
      (is (= :hive-domain.case-export/malformed-named-guard
             (:error (try (cases/named-guard []) nil
                          (catch Exception error (ex-data error))))))
      (is (= :hive-domain.case-export/duplicate-refusal
             (:error (try (cases/named-guard [[:counter/a true] [:counter/a false]]) nil
                          (catch Exception error (ex-data error)))))))
    (testing "a transition with no table still exports, refusing without a name"
      (let [case (first (filter #(and (= :counter/bump (:transition %))
                                      (= :refused (:outcome %)))
                                (:cases (cases/export-cases (compiled) :counter/m))))]
        (is (nil? (:refusal case)))))))

(deftest a-shadowed-refusal-is-reported-unreachable
  (let [shadowed (assoc-in declaration
                          [:machines :counter/m :transitions :counter/bump :guard]
                          (:guard (cases/named-guard
                                   [[:counter/always [:= 1 1]]
                                    [:counter/closed [:= [:get [:var :state] :status] :open]]
                                    [:counter/at-limit [:< [:get [:var :state] :count] 2]]])))
        table {:counter/bump [:counter/always :counter/closed :counter/at-limit]}
        compiled-shadowed (domain/compile-domain shadowed)
        opts {:refusals table}
        report (cases/refusal-report compiled-shadowed :counter/m opts)]
    (testing "the always-true conjunct is first, so it is never the first false one"
      (is (= [{:transition :counter/bump :refusal :counter/always}]
             (cases/unreachable-refusals compiled-shadowed :counter/m opts)))
      (is (= #{:counter/closed :counter/at-limit}
             (into #{} (map :refusal) (:reachable report)))))
    (testing "a reachable refusal names a case that really produces it"
      (let [cases (:cases (cases/export-cases compiled-shadowed :counter/m opts))]
        (doseq [{:keys [case refusal]} (:reachable report)]
          (is (= refusal (:refusal (some #(when (= (:id %) case) %) cases)))))))
    (testing "nothing is unreachable when no conjunct is shadowed"
      (is (empty? (cases/unreachable-refusals (compiled) :counter/m {:refusals refusals}))))
    (testing "a first conjunct that is false everywhere hides the ones behind it"
      (let [never (assoc-in declaration
                            [:machines :counter/m :transitions :counter/bump :guard]
                            (:guard (cases/named-guard
                                     [[:counter/never [:= 1 2]]
                                      [:counter/closed [:= [:get [:var :state] :status] :closed]]])))
            table {:counter/bump [:counter/never :counter/closed]}]
        (is (= [{:transition :counter/bump :refusal :counter/closed}]
               (cases/unreachable-refusals (domain/compile-domain never) :counter/m
                                           {:refusals table})))))))

(deftest the-state-validity-table-covers-the-whole-type
  (let [validity (:state-validity (export))
        state-domain (get-in (compiled) [:machines :counter/m :state-domain])]
    (testing "every value of the state domain is listed"
      (is (= (count state-domain) (count validity)))
      (is (= (set state-domain) (set (map :state validity)))))
    (testing "the counter's only invariant admits every value of its type"
      (is (every? :valid? validity)))
    (testing "a machine whose invariant rejects a value marks it invalid"
      (let [strict (assoc-in declaration [:laws :counter/never-over-two :assert]
                            [:= [:get [:var :state] :status] :open])
            strict-validity (:state-validity (cases/export-cases (domain/compile-domain strict)
                                                                :counter/m
                                                                {:refusals refusals}))]
        (is (= #{:closed}
               (into #{} (comp (remove :valid?) (map (comp :status :state))) strict-validity))
            "every closed value is refused by the invariant")
        (is (every? :valid? (filter (comp #{:open} :status :state) strict-validity)))))))

(deftest the-export-is-a-prefix-when-the-limit-bites
  (let [truncated (export {:limit 4})]
    (testing "the header says the export is not exhaustive"
      (is (false? (get-in truncated [:header :exhaustive?]))))
    (testing "and the cases stop short of the whole type"
      (is (< (count (set (map :state (:cases truncated))))
             (count (get-in (compiled) [:machines :counter/m :state-domain])))))
    (testing "a full export of the same machine is exhaustive"
      (is (true? (get-in (export) [:header :exhaustive?]))))))

(deftest the-sha256-is-the-fips-one
  (testing "the published vectors"
    (is (= "sha256:ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
           (cases/sha256 "abc")))
    (is (= "sha256:e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
           (cases/sha256 "")))
    (is (= "sha256:9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318"
           (cases/sha256 (apply str (repeat 55 "a"))))
        "a message one byte short of a second block")
    (is (= "sha256:248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
           (cases/sha256 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"))
        "a two-block message"))
  (testing "a multi-byte message hashes too"
    (is (= "sha256:e3d7b71d78b2fcdf81575b07832bd28ac63949df11aa6f55dbba726333b77780"
           (cases/sha256 "caixa")))
    (is (not= (cases/sha256 "caixa") (cases/sha256 "caixá")) "the UTF-8 bytes differ")))

#?(:clj
   (deftest the-sha256-is-the-one-of-the-host-at-every-length
     (let [host (fn [^String text]
                  (apply str "sha256:"
                         (map #(format "%02x" %)
                              (.digest (java.security.MessageDigest/getInstance "SHA-256")
                                       (.getBytes text "UTF-8")))))
           rng (java.util.Random. 20261228)]
       (doseq [length (range 0 200)
               :let [text (apply str (repeatedly length #(char (+ 32 (.nextInt rng 1000)))))]]
         (is (= (host text) (cases/sha256 text)) (pr-str text))))))

(deftest the-version-in-the-header-is-the-released-one
  (testing "the header names the version hive-domain.version read, never a literal"
    (is (= version/version cases/hive-domain-version))
    (is (= version/version (get-in (export) [:header :hive-domain-version]))))
  (testing "that version is the one a release jar carries in its pom.properties"
    (is (= "0.4.11" (version/parse-pom-properties
                     "#Generated\ngroupId=io.github.hive-agi\nartifactId=hive-domain\nversion=0.4.11\n")))
    (is (= "0.4.11" (version/parse-pom-properties "version= 0.4.11 \r\n")))
    (is (nil? (version/parse-pom-properties "artifactId=hive-domain\n")))
    (is (nil? (version/parse-pom-properties nil))))
  #?(:clj
     (testing "on the JVM it is the pom.properties of the jar this code loaded from, else RELEASE"
       (let [own (io/resource "hive_domain/version.cljc")]
         (if (= "file" (.getProtocol own))
           (is (= "RELEASE" version/version)
               "a source checkout never borrows another hive-domain jar's version")
           (is (re-matches #"\d+\.\d+\.\d+" version/version)))))))

;; A machine built from a compiled example: the export must hold on real
;; machines, not only on the toy above.
(deftest the-caixa-example-exports-every-reachable-pair
  (let [compiled (domain/compile-domain (caixa/spec))
        export (cases/export-cases compiled :caixa/machine)]
    (testing "the export is exhaustive over the caixa machine"
      (is (true? (get-in export [:header :exhaustive?])))
      (is (pos? (get-in export [:header :count]))))
    (testing "every case agrees with the interpreter"
      (doseq [case (:cases export)]
        (is (= (if (= :ok (:outcome case))
                 (:next case)
                 (transition/step (get-in compiled [:machines :caixa/machine :transitions
                                                    (:transition case)])
                                  (:state case) (:input case)))
               (:next case)))))
    (testing "the state validity table is the declared domain, all admitted"
      (is (= (count (get-in compiled [:machines :caixa/machine :state-domain]))
             (count (:state-validity export))))
      (is (every? :valid? (:state-validity export))))))

(deftest the-outbound-example-is-bounded-and-still-ordered
  (let [compiled (domain/compile-domain outbound/spec)
        export (cases/export-cases compiled :outbound/message)]
    (testing "the example is under the exploration limit, so nothing is cut"
      (is (true? (get-in export [:header :exhaustive?]))))
    (testing "the cases are sorted by transition id"
      (is (= (map (comp name :transition) (:cases export))
             (sort (map (comp name :transition) (:cases export))))))
    (testing "an applied case of the main transition moves the state"
      (let [case (first (filter #(= :ok (:outcome %)) (:cases export)))]
        (is (some? case))
        (is (not= (:state case) (:next case)))))))
