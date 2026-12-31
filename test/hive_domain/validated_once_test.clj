(ns hive-domain.validated-once-test
  "`validate!` examines one spec value once in a process, and never answers for
   a spec with the examination of another one."
  (:require [clojure.edn :as edn]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.exact-memo :as exact-memo]
            [hive-domain.examples.caixa :as caixa]
            [hive-domain.premise :as premise]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- examinations
  "How many times `f` examines a domain: each examination that gets past the
   structure makes one premise report."
  [f]
  (let [report premise/report n (atom 0)]
    (with-redefs [premise/report (fn [domain] (swap! n inc) (report domain))]
      (f))
    @n))

(defn- fresh
  "The caixa example under ids no other test validates."
  []
  (caixa/spec (str "once" (System/nanoTime))))

(defn- refusal [spec]
  (try (domain/validate! spec) nil
       (catch clojure.lang.ExceptionInfo e [(ex-message e) (ex-data e)])))

(deftest an-equal-spec-is-examined-once
  (let [spec (fresh)
        again (edn/read-string (pr-str spec))]
    (is (= spec again))
    (is (not (identical? spec again)))
    (is (= 1 (examinations #(dotimes [_ 5] (domain/validate! spec)))))
    (testing "the key is the value, not the object"
      (is (zero? (examinations #(domain/validate! again)))))
    (testing "and the answer is the one of an examination"
      (is (= (domain/normalize spec) (domain/validate! again))))))

(deftest a-changed-spec-under-the-same-id-is-examined-again
  (let [spec (fresh)
        renamed (assoc spec :domain/version "9.9.9")]
    (domain/validate! spec)
    (is (= 1 (examinations #(domain/validate! renamed))))
    (is (= "9.9.9" (:domain/version (domain/validate! renamed))))))

(defn- half
  "A machine whose initial `v` is `initial`, over a type that takes anything."
  [initial]
  (let [v [:get [:var :state] :v]]
    {:domain/id :once/half
     :types {:once/state [:map {:closed true} [:v :any]] :once/go [:enum :go]}
     :machines {:once/machine
                {:state :once/state :initial {:v initial}
                 :state-domain [{:v initial} {:v :done}] :terminal [:= v :done]
                 :transitions {:once/up {:id :once/up :state :once/state :input :once/go
                                         :input-domain [:go] :guard [:not= v :done]
                                         :updates {:v [:literal :done]}}}}}}))

(deftest an-equal-value-of-another-kind-is-not-the-same-spec
  (doseq [[kept other reason] [[[1] '(1) :list-not-vector]
                               [0.5 (float 0.5) :float-not-double]]]
    (testing (pr-str reason)
      (is (= (half kept) (half other)) "the two specs are equal")
      (domain/validate! (half kept))
      (is (contains? (set (map :reason (:errors (second (refusal (half other)))))) reason)))))

(deftest the-named-mutants-of-the-key-are-killed
  ;; mutant `by-id`: the key is the id of the domain. Mutant `by-equality`: the
  ;; key is the value alone. Each answers for a spec with that of another.
  (let [answers (fn [exact a b]
                  (with-redefs [exact-memo/exact exact]
                    (let [f (exact-memo/remembering pr-str 4)] [(f a) (f b)])))
        changed [(half 0) (assoc (half 0) :domain/version "2")]
        listed [(half [1]) (half '(1))]
        right? (fn [exact [a b]] (= [(pr-str a) (pr-str b)] (answers exact a b)))]
    (is (every? #(right? exact-memo/exact %) [changed listed]))
    (is (not (right? :domain/id changed)) "by-id")
    (is (not (right? identity listed)) "by-equality")))

(deftest the-key-tells-apart-what-a-check-tells-apart
  (doseq [[a b] [[[1] '(1)] [0.5 (float 0.5)] [{:a [1]} {:a '(1)}] [#{[1]} #{'(1)}]
                 [{[1] :a} {'(1) :a}] [{:a nil} {}] [1 1.0]]]
    (is (not= (exact-memo/exact a) (exact-memo/exact b)) (pr-str a b)))
  (is (= (exact-memo/exact {:re #"a+"}) (exact-memo/exact {:re #"a+"}))
      "a regular expression read twice is one value"))

(deftest only-the-last-answers-are-kept
  (let [asked (atom [])
        f (exact-memo/remembering #(do (swap! asked conj %) %) 2)]
    (run! f [:a :b :a :c :a])
    (is (= [:a :b :c :a] @asked) "an answer leaves when two newer ones are kept")))

(deftest a-refused-spec-is-refused-the-same-way-every-time
  (let [bad (half '(1))
        first-answer (refusal bad)]
    (is (= :hive-domain/invalid (:error (second first-answer))))
    (is (= first-answer (refusal bad)))
    (is (= (:errors (domain/check bad)) (:errors (second first-answer))))))

(deftest a-broken-invariant-is-named-on-every-answer
  (let [spec (-> (half 0)
                 (assoc-in [:laws :once/low] {:kind :invariant :params {:state :once/state}
                                              :assert [:not= [:get [:var :state] :v] :done]})
                 (assoc-in [:machines :once/machine :invariants] [:once/low]))
        broken #(map :reason (:hive-domain/broken-invariants (meta (domain/validate! spec))))]
    (is (= [:reachable-violates-invariant] (broken)))
    (is (= [:reachable-violates-invariant] (broken)))))
