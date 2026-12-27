(ns hive-domain.emit.go-test
  "The Go core emitter: what it renders, what it refuses by name, what its
   header claims, and the golden text of the horizon watermark decision.

   The live half (go vet, go test, and a mutant that turns the generated test
   red) is `hive-domain.emit.go-live-test`; it needs a Go toolchain."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.emit.go :as go]
            [hive-domain.emit.go-fixtures :as fx]
            [hive-domain.emit.go.order :as order]
            [hive-domain.emit.go.gate :as gate]
            [hive-domain.version :as version]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- horizon-render []
  (go/render (fx/horizon) :horizon/follower
             {:package "horizon" :refusals fx/horizon-refusals :file-stem "follower"}))

(defn- counter-render []
  (go/render (fx/counter) :counter/m {:package "counter" :refusals fx/counter-refusals}))

(def ^:private golden-dir "test/hive_domain/golden/go/horizon")

(defn- with-running-version
  "Golden `text` with the case-export version its header names set to the one
   running: that number is read from the jar (\"RELEASE\" from a source
   checkout), so it is the one line a golden cannot pin."
  [text]
  (str/replace text
               #"exported by hive-domain\.case-export \S+?\.\n"
               (str "exported by hive-domain.case-export " version/version ".\n")))

(defn- golden [file-name]
  (with-running-version (slurp (io/file golden-dir file-name))))

(deftest the-horizon-decision-renders-and-matches-its-golden
  (let [result (horizon-render)]
    (is (= :rendered (:status result)))
    (is (= :go/core (:emitter result)))
    (testing "the files are the golden ones, byte for byte"
      (is (= (golden "follower.go") (get-in result [:files "follower.go"])))
      (is (= (golden "follower_test.go") (get-in result [:files "follower_test.go"]))))
    (testing "the export is exhaustive over the check scope"
      (is (true? (get-in result [:export-header :exhaustive?])))
      (is (= 1024 (get-in result [:export-header :count])) "4 states x 256 inputs"))
    (testing "rendering twice prints the same bytes"
      (is (= (:files result) (:files (horizon-render)))))))

(deftest the-header-claims-only-what-holds
  (let [core (get-in (horizon-render) [:files "follower.go"])]
    (testing "the check scope and the type contract are both stated"
      (is (str/includes? core "exhaustive over the check scope: true"))
      (is (str/includes? core "state watermark 0..3"))
      (is (str/includes? core "the type is the contract")))
    (testing "the horizon decision is order invariant and every pattern is realised"
      (is (str/includes? core "horizon/save: exhaustive up to order"))))
  (testing "the wrong twin: a literal and + never get the order claim"
    (let [{:keys [order-clauses files]} (counter-render)
          by-id (into {} (map (juxt :transition identity)) order-clauses)]
      (is (= {:holds? false :reason :not-order-invariant}
             (select-keys (by-id :counter/bump) [:holds? :reason])))
      (is (str/includes? (get files "m.go")
                         "counter/bump: exhaustive over the check scope only (not-order-invariant)"))
      (testing "close reads only the enum and writes an enum literal: it holds"
        (is (true? (:holds? (by-id :counter/close))))))))

(deftest the-wide-types-are-the-runtime-contract
  (let [core (get-in (horizon-render) [:files "follower.go"])]
    (testing "a field bounded by 0 .. int64 max checks only the lower bound"
      (is (str/includes? core "if v.Watermark < 0 {"))
      (is (not (str/includes? core "v.Watermark > "))))
    (testing "checked constructors exist for state and input"
      (is (str/includes? core "func NewHorizonState(watermark int64) (HorizonState, error)"))
      (is (str/includes? core "func NewHorizonPass(")))))

(defn- horizon-with
  "The horizon spec with `f` applied to it, compiled, rendered. The horizon
   machine stops at watermark 3 with no declared end, which `check` refuses;
   the emitter is exercised on the lowering."
  [f]
  (go/render (domain/compile-unchecked (domain/normalize (f (fx/horizon-spec))))
             :horizon/follower
             {:package "horizon" :refusals fx/horizon-refusals}))

(defn- with-update [expression]
  (fn [spec] (assoc-in spec [:machines :horizon/follower :transitions :horizon/save
                             :updates :watermark] expression)))

(defn- with-input-field
  "Add the input field `field` of `schema`, every input of the domain taking
   `value` there, so the spec still compiles and only the emitter refuses."
  [field schema value]
  (fn [spec]
    (-> spec
        (update-in [:types :horizon/pass] conj [field schema])
        (update-in [:machines :horizon/follower :transitions :horizon/save :input-domain]
                   (partial mapv #(assoc % field value))))))

(deftest a-machine-outside-the-slice-is-refused-by-name
  (testing "division is refused by name"
    (is (= :go/division-not-in-the-slice
           (:reason (horizon-with (with-update [:quot [:get [:var :state] :watermark] 2]))))))
  (testing "an expression that can leave int64 over the TYPE bounds is refused"
    ;; Inside the check scope the sum is at most 6 and the step stays closed, so
    ;; compile-domain accepts it; over the type bounds it can pass int64 max.
    (let [refusal (horizon-with (with-update [:if [:<= 0 [:+ [:get [:var :state] :watermark]
                                                          [:get [:var :input] :settled]]]
                                              fx/horizon-target
                                              [:get [:var :state] :watermark]]))]
      (is (= :go/int64-overflow (:reason refusal)))
      (is (= :horizon/save (:transition refusal)))
      (is (= :watermark (:field refusal)))))
  (testing "an int field without both bounds is refused"
    (is (= :go/unbounded-int (:reason (horizon-with (with-input-field :age :int 0))))))
  (testing "an optional field is refused"
    (is (= :go/optional-field
           (:reason (horizon-with (fn [spec] (update-in spec [:types :horizon/pass] conj
                                                         [:age {:optional true} :boolean])))))))
  (testing "a string field is refused"
    (is (= :go/unsupported-field-type (:reason (horizon-with (with-input-field :note :string ""))))))
  (testing "a bad package name is refused before anything is read"
    (is (= :go/invalid-package-name
           (:reason (go/render (fx/horizon) :horizon/follower {:package "Horizon"})))))
  (testing "an unknown machine is refused"
    (is (= :go/unknown-machine
           (:reason (go/render (fx/horizon) :horizon/nope {:package "horizon"})))))
  (testing "a refusal is data with no text"
    (is (nil? (:files (horizon-with (with-update [:mod 1 2])))))))

(defn- with-guard
  "The horizon spec with its guard replaced; the refusal table keeps two
   conjuncts, so `guard` must have two."
  [guard]
  (fn [spec] (assoc-in spec [:machines :horizon/follower :transitions :horizon/save :guard] guard)))

(defn- clause-of [result transition]
  (some #(when (= transition (:transition %)) %) (:order-clauses result)))

(deftest an-integer-inside-a-set-literal-is-an-integer-literal
  ;; A bare set #{2} hid its member from
  ;; the order check, and the header claimed exhaustive up to order (false: 75
  ;; of the 300 signatures held cases with different outcomes).
  (let [settled [:get [:var :input] :settled]
        [first-conjunct second-conjunct] (rest (:guard fx/horizon-guard))]
    (doseq [members [#{2} [:literal #{2}]]]
      (let [guard [:and first-conjunct [:and second-conjunct [:not [:in settled members]]]]
            result (horizon-with (with-guard guard))]
        (testing (pr-str members)
          (is (= :rendered (:status result)))
          (is (= :not-order-invariant (:reason (clause-of result :horizon/save))))
          (is (not (str/includes? (get-in result [:files "follower.go"])
                                  "exhaustive up to order"))))))
    (testing "the horizon decision itself still holds every pattern"
      (is (= {:holds? true :realised 300 :required 300}
             (select-keys (clause-of (horizon-render) :horizon/save)
                          [:holds? :realised :required]))))))

(deftest an-expression-inside-a-literal-set-is-refused
  ;; The model reads every member of an :in set as a
  ;; literal VALUE (a vector member is the vector, never equal to an int or an
  ;; enum), while the emitter lowered it as an expression: Go answered
  ;; in.A == in.B where the model answers false, and the header still claimed
  ;; exhaustive up to order. Such a member is refused, so no Go text can
  ;; disagree with the model.
  (let [settled [:get [:var :input] :settled]
        fence [:get [:var :input] :fence]
        [first-conjunct second-conjunct] (rest (:guard fx/horizon-guard))]
    (doseq [members [#{fence} #{[:+ fence fence]} #{[:* fence fence]}
                     [:literal #{[:+ fence fence]}] [:literal #{[:literal 2]}] #{[:literal 2]}]]
      (testing (pr-str members)
        (let [guard [:and first-conjunct [:and second-conjunct [:not [:in settled members]]]]
              result (horizon-with (with-guard guard))]
          (is (= :unsupported (:status result)))
          (is (= :go/expression-inside-a-literal-set (:reason result)))
          (is (not (contains? result :files)) "no Go text")
          (is (not (order/order-invariant? [:in settled members]))
              "and the order clause never reads it as order invariant"))))
    (testing "literal members, bare or wrapped, still render"
      (doseq [members [#{0 3} [:literal #{0 3}]]]
        (is (= :rendered (:status (horizon-with (with-guard [:and first-conjunct
                                                             [:and second-conjunct
                                                              [:not [:in settled members]]]])))))))))

(deftest a-non-exhaustive-export-is-refused
  ;; With exhaustive? false the header
  ;; still printed "every case of the check scope is replayed". Now no claim,
  ;; and no order claim, can be derived from a prefix of the cases.
  (let [result (go/render (fx/horizon) :horizon/follower
                          {:package "horizon" :refusals fx/horizon-refusals :limit 2})]
    (is (= :unsupported (:status result)))
    (is (= :go/export-not-exhaustive (:reason result)))
    (is (not (contains? result :files)) "no Go text")
    (is (not (contains? result :order-clauses)) "no order claim"))
  (testing "with the default limit the same machine renders"
    (is (= :rendered (:status (horizon-render))))))

(defn- with-scope
  "The horizon spec with every int of state and input drawn from `values`."
  [values]
  (fn [spec]
    (-> spec
        (assoc-in [:machines :horizon/follower :state-domain]
                  (mapv #(hash-map :watermark %) values))
        (assoc-in [:machines :horizon/follower :transitions :horizon/save :input-domain]
                  (vec (for [s values f values l values e [false true] b [false true]]
                         {:settled s :fence f :last-read l :exhausted e :budget-spent b}))))))

(defn- header-of
  "The comment header of the core file of `result`, so a failing assertion
   prints the header, not the whole package."
  [result]
  (first (str/split (get-in result [:files "follower.go"] "") #"\npackage ")))

(deftest the-header-prints-the-check-scope-exactly
  ;; A scope of {0, 3} printed as 0..3,
  ;; and the scope is what is reachable from :initial, which was not said.
  (let [header (header-of (horizon-with (with-scope [0 3])))]
    (testing "a sparse scope is printed as its distinct values"
      (is (str/includes? header "state watermark {0, 3}"))
      (is (str/includes? header "input settled {0, 3}"))
      (is (not (str/includes? header "0..3")))))
  (testing "a dense scope keeps the range form"
    (is (str/includes? (header-of (horizon-render)) "state watermark 0..3")))
  (testing "the scope is said to be what is reachable from :initial"
    (let [header (header-of (horizon-with #(assoc-in % [:machines :horizon/follower :initial]
                                                    {:watermark 2})))]
      (is (str/includes? header "reachable from :initial"))
      (is (str/includes? header "state watermark 2..3")))))

(defn- printed-hash
  "The hash a header line starting with `label` prints, or nil."
  [header label]
  (second (re-find (re-pattern (str label " (sha256:[0-9a-f]+)")) header)))

(deftest the-header-hash-identifies-what-the-emitter-read
  ;; The printed spec-hash ignored
  ;; :initial and :types, so three different packages printed one hash.
  (let [variants [identity
                  #(assoc-in % [:machines :horizon/follower :initial] {:watermark 2})
                  #(assoc-in % [:types :horizon/state]
                             [:map {:closed true} [:watermark [:int {:min 0 :max 3}]]])]
        headers (map #(header-of (horizon-with %)) variants)
        model-hashes (map #(printed-hash % "model-hash") headers)]
    (is (every? some? model-hashes) "every header prints a model hash")
    (is (= 3 (count (distinct model-hashes))) "three models, three hashes")
    (testing "the case-table hash is kept, under its own label"
      (is (every? #(printed-hash % "case-table hash") headers)))
    (testing "the hash is stable: the same model prints the same hash"
      (is (= (first model-hashes) (printed-hash (header-of (horizon-render)) "model-hash"))))))

(defn- with-boolean-inputs
  "Add boolean input fields `fields` (false in every input of the domain)."
  [& fields]
  (fn [spec] (reduce (fn [s f] ((with-input-field f :boolean false) s)) spec fields)))

(deftest a-name-go-would-reject-is-refused-before-any-text
  ;; These rendered Go that go vet or
  ;; go build rejects. An unsupported input never produces Go text.
  (doseq [[label result reason]
          [["a field named like the Validate method"
            (horizon-with (with-boolean-inputs :validate)) :go/field-name-collision]
           ["a field named like the Valid method"
            (horizon-with (with-boolean-inputs :valid)) :go/field-name-collision]
           ["two parameters equal after the Arg suffix"
            (horizon-with (with-boolean-inputs :v :v-arg)) :go/parameter-name-collision]
           ["a Go keyword as package name"
            (go/render (fx/horizon) :horizon/follower {:package "func"}) :go/invalid-package-name]
           ["a predeclared identifier as package name"
            (go/render (fx/horizon) :horizon/follower {:package "string"}) :go/invalid-package-name]]]
    (testing label
      (is (= :unsupported (:status result)))
      (is (= reason (:reason result)))
      (is (not (contains? result :files))))))

(deftest package-main-is-refused-by-name
  ;; Package main is a command, not the
  ;; library the emitter writes (no func main, and a test cannot import it);
  ;; the gate answered "cannot import main" only after starting go. It is
  ;; refused by name, in render and in the gate, before any process runs.
  (let [result (go/render (fx/counter) :counter/m {:package "main" :refusals fx/counter-refusals})]
    (is (= :unsupported (:status result)))
    (is (= :go/package-main (:reason result)))
    (is (not (contains? result :files))))
  (testing "the gate refuses it without starting go"
    (let [files (:files (go/render (fx/counter) :counter/m
                                   {:package "counter" :refusals fx/counter-refusals}))
          answer (binding [gate/*go* "/nonexistent/hive-domain/go"]
                   (try (gate/check! "main" files)
                        (catch clojure.lang.ExceptionInfo e (ex-data e))))]
      (is (= :go/package-main (:reason answer))
          "not :go/gate-unavailable: no go was looked for"))))

(deftest the-order-clause-says-why-it-does-not-hold
  ;; These reasons had no test, so a
  ;; clause ignoring the pattern count (M6) or the type (M15) survived.
  (testing "three values for four int reads cannot realise every order pattern"
    (is (= {:holds? false :reason :order-patterns-missing :realised 204 :required 300}
           (select-keys (clause-of (horizon-with (with-scope [0 1 2])) :horizon/save)
                        [:holds? :reason :realised :required]))))
  (testing "an update that can leave its field type loses the claim"
    (is (= :update-may-leave-type
           (:reason (clause-of (horizon-with #(assoc-in % [:types :horizon/state]
                                                         [:map {:closed true}
                                                          [:watermark [:int {:min 0 :max 3}]]]))
                               :horizon/save))))))

(deftest a-comparison-chain-checks-every-pair
  ;; F6: M11 (a chain keeping only its first pair) survived.
  (let [watermark [:get [:var :state] :watermark]
        [first-conjunct second-conjunct] (rest (:guard fx/horizon-guard))
        chain [:<= watermark [:get [:var :input] :last-read] [:get [:var :input] :settled]]
        result (horizon-with (with-guard [:and first-conjunct [:and second-conjunct chain]]))]
    (is (= :rendered (:status result)))
    (is (str/includes? (get-in result [:files "follower.go"])
                       "(s.Watermark <= in.LastRead && in.LastRead <= in.Settled)"))))

(deftest the-counter-matches-its-golden
  (let [result (go/render (fx/counter) :counter/m
                          {:package "counter" :refusals fx/counter-refusals :file-stem "counter"})
        golden #(with-running-version (slurp (io/file "test/hive_domain/golden/go/counter" %)))]
    (is (= :rendered (:status result)))
    (is (= (golden "counter.go") (get-in result [:files "counter.go"])))
    (is (= (golden "counter_test.go") (get-in result [:files "counter_test.go"])))))

(deftest a-refusal-of-case-export-is-answered-not-thrown
  ;; A refusal table naming an unknown
  ;; transition, or repeating an id, threw out of render.
  (doseq [[label refusals]
          [["an unknown transition" (assoc fx/horizon-refusals :horizon/nope [:horizon/x])]
           ["a repeated refusal id" {:horizon/save [:horizon/x :horizon/x]}]]]
    (testing label
      (let [result (try (go/render (fx/horizon) :horizon/follower
                                   {:package "horizon" :refusals refusals})
                        (catch Exception e {:thrown (ex-message e)}))]
        (is (= :unsupported (:status result)))
        (is (= :go/case-export-refused (:reason result)))
        (is (qualified-keyword? (:case-export-error result)))
        (is (not (contains? result :files)))))))
