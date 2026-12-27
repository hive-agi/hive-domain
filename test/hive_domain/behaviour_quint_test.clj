(ns hive-domain.behaviour-quint-test
  "The Quint checker's pure half, pinned to real recorded tool output.

   Nothing here runs the tool: every case replays a directory under
   `test/fixtures/quint/recorded`, which holds what quint 0.35.0 really
   answered, its exit status and its wall time."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.behaviour :as behaviour]
            [hive-domain.behaviour.quint :as quint]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private recorded-root "test/fixtures/quint/recorded")

(defn- recorded
  "One recorded case as the process result `parse-verdict` takes."
  [case]
  (let [dir (io/file recorded-root (name case))]
    {:exit (Long/parseLong (str/trim (slurp (io/file dir "exit.txt"))))
     :out (slurp (io/file dir "stdout.txt"))
     :err (slurp (io/file dir "stderr.txt"))
     :wall-ms (Long/parseLong (str/trim (slurp (io/file dir "wall-ms.txt"))))}))

(def ^:private bounded {:id :bounded :kind :invariant :name "bounded" :expect :holds})
(def ^:private too-low {:id :too-low :kind :invariant :name "tooLow" :expect :violated})
(def ^:private settles {:id :settles :kind :temporal :name "settles" :expect :holds})

(deftest typecheck-command-names-the-file
  (is (= ["/q/quint" "typecheck" "behaviour/counter.qnt"]
         (quint/typecheck-command "/q/quint" "behaviour/counter.qnt"))))

(deftest an-invariant-check-selects-one-invariant-on-tlc
  (is (= ["/q/quint" "verify" "behaviour/counter.qnt" "--backend" "tlc"
          "--main" "counter" "--invariant" "bounded"]
         (quint/verify-command "/q/quint" "behaviour/counter.qnt" "counter" bounded))))

(deftest a-temporal-check-drops-the-invariant-and-names-the-property
  (testing "TLC checks one or the other, and only TLC answers liveness"
    (is (= ["/q/quint" "verify" "behaviour/counter.qnt" "--backend" "tlc"
            "--main" "counter" "--no-invariant" "--temporal" "settles"]
           (quint/verify-command "/q/quint" "behaviour/counter.qnt" "counter" settles)))))

(deftest a-clean-typecheck-holds
  (let [verdict (quint/parse-verdict {:id :typecheck :kind :typecheck :expect :holds}
                                     (recorded "typecheck-ok"))]
    (is (= :holds (:verdict verdict)))
    (is (:ok? (quint/judge {:id :typecheck :expect :holds} verdict)))))

(deftest a-typecheck-refusal-is-an-error-with-the-tool-s-own-words
  (let [verdict (quint/parse-verdict {:id :typecheck :kind :typecheck :expect :holds}
                                     (recorded "typecheck-error"))]
    (is (= :error (:verdict verdict)))
    (is (str/includes? (:detail verdict) "Couldn't unify int and str"))
    (is (not (:ok? (quint/judge {:id :typecheck :expect :holds} verdict))))))

(deftest a-found-violation-is-the-verdict-the-output-names
  (let [verdict (quint/parse-verdict too-low (recorded "invariant-violated"))]
    (is (= :violated (:verdict verdict)))
    (is (:ok? (quint/judge too-low verdict)))
    (testing "the counterexample trace is kept as the detail"
      (is (str/includes? (:detail verdict) "value = 0")))))

(deftest a-stuttering-temporal-counterexample-is-a-violation
  (let [verdict (quint/parse-verdict settles (recorded "temporal-violated"))]
    (is (= :violated (:verdict verdict)))
    (is (str/includes? (:detail verdict) "Stuttering"))
    (is (:ok? (quint/judge (assoc settles :expect :violated) verdict)))))

(deftest a-run-that-found-nothing-holds
  (doseq [case ["invariant-holds" "temporal-holds"]]
    (let [verdict (quint/parse-verdict bounded (recorded case))]
      (is (= :holds (:verdict verdict)) case)
      (is (:ok? (quint/judge bounded verdict)) case))))

(deftest a-refused-flag-name-is-an-error-not-a-violation
  (testing "the exit status of a refused name is the same 1 a violation reports,
            so the output has to decide and the expectation must not be met"
    (let [verdict (quint/parse-verdict too-low (recorded "unknown-name"))]
      (is (= 1 (:exit (recorded "unknown-name"))))
      (is (= :error (:verdict verdict)))
      (is (str/includes? (:detail verdict) "QNT404"))
      (is (not (:ok? (quint/judge too-low verdict)))))))

(deftest an-expected-violation-that-was-not-found-is-not-ok
  (let [verdict (quint/parse-verdict too-low (recorded "invariant-holds"))]
    (is (= :holds (:verdict verdict)))
    (is (not (:ok? (quint/judge too-low verdict))))))

(deftest an-error-is-never-ok-even-when-an-error-is-what-was-expected
  (let [verdict {:id :bounded :verdict :error :wall-ms 3 :detail "boom"}]
    (is (not (:ok? (quint/judge bounded verdict))))
    (is (not (:ok? (quint/judge (assoc bounded :expect :error) verdict))))))

(deftest a-timeout-is-an-error
  (let [verdict (quint/parse-verdict bounded {:exit nil :out "" :err "" :timeout? true})
        also (quint/parse-verdict bounded {:exit nil :out "[ok] No violation found"
                                           :err ""})]
    (is (= :error (:verdict verdict)))
    (is (= :error (:verdict also)))))

(deftest a-wall-time-and-an-id-survive-parsing
  (let [verdict (quint/parse-verdict bounded (recorded "invariant-holds"))]
    (is (= :bounded (:id verdict)))
    (is (number? (:wall-ms verdict)))))

(def ^:private parse-json
  "The real `quint parse` output of the counter fixture, recorded. The qualifier
   gate reads it, so every fake answer to a parse hands this over."
  (slurp (io/file recorded-root "parse-counter" "stdout.json")))

(defn- answer-parse
  "Write the recorded parse JSON to the `--out` of a parse argv."
  [argv]
  (spit (last argv) parse-json)
  {:exit 0 :out "" :err "" :wall-ms 1})

(defn- fake-runner
  "A runner answering by the last argv element: a named check gets its recorded
   result, a parse gets the recorded JSON, and anything else is a clean run."
  [answers calls]
  (fn [argv _options]
    (swap! calls conj (vec argv))
    (if (= "parse" (second argv))
      (answer-parse argv)
      (or (get answers (last argv))
          {:exit 0 :out "[ok] No violation found (1ms)." :err "" :wall-ms 1}))))

(def ^:private entry
  {:notation :quint
   :file "behaviour/counter.qnt"
   :main "counter"
   :checks [too-low settles]})

(deftest a-typecheck-runs-first-and-then-every-check-in-order
  (let [calls (atom [])
        runner (fake-runner {"tooLow" (recorded "invariant-violated")
                             "settles" (recorded "temporal-holds")}
                            calls)
        outcome (quint/check-entry runner "/q/quint" "modules/counter" entry)]
    (is (= ["/q/quint" "typecheck" "behaviour/counter.qnt"] (first @calls)))
    (testing "one parse follows, then the checks in the entry's order"
      (is (= "parse" (second (second @calls))))
      (is (= ["tooLow" "settles"] (mapv last (drop 2 @calls)))))
    (is (= [:too-low :settles] (mapv :id (:results outcome))))
    (is (:ok? outcome))
    (testing "the found expected violation and the clean run both count as met"
      (is (= [true true] (mapv :ok? (:results outcome)))))))

(deftest a-file-that-does-not-typecheck-runs-no-check
  (let [calls (atom [])
        runner (fn [_ _] (swap! calls conj :ran) (recorded "typecheck-error"))
        outcome (quint/check-entry runner "/q/quint" "modules/counter" entry)]
    (is (= 1 (count @calls)))
    (is (empty? (:results outcome)))
    (is (false? (:ok? outcome)))
    (is (= :error (get-in outcome [:typecheck :verdict])))))

(deftest one-disagreeing-check-fails-the-entry
  (let [calls (atom [])
        runner (fake-runner {"tooLow" (recorded "invariant-holds")
                             "settles" (recorded "temporal-holds")}
                            calls)
        outcome (quint/check-entry runner "/q/quint" "modules/counter" entry)]
    (is (= [false true] (mapv :ok? (:results outcome))))
    (is (false? (:ok? outcome)))))

(deftest the-entry-passes-the-runner-directory-and-timeout-through
  (let [seen (atom nil)
        runner (fn [argv options]
                 (reset! seen [argv options])
                 {:exit 0 :out "[ok] No violation found" :err "" :wall-ms 1})]
    (quint/check-entry runner "/q/quint" "modules/counter"
                       {:file "a.qnt" :main "m" :checks []}
                       {:timeout-ms 1234})
    (is (= {:dir "modules/counter" :timeout-ms 1234} (second @seen)))))

(deftest an-entry-with-no-check-is-not-evidence
  (doseq [checks [nil []]]
    (let [calls (atom [])
          runner (fn [_ _] (swap! calls conj :ran) {:exit 0 :out "" :err "" :wall-ms 1})
          outcome (quint/check-entry runner "/q/quint" "modules/counter"
                                     {:file "a.qnt" :main "m" :checks checks})]
      (testing (str "checks " (pr-str checks))
        (is (true? (:ok? (get-in outcome [:typecheck]))))
        (is (empty? (:results outcome)))
        (is (false? (:ok? outcome)))
        (is (str/includes? (:detail outcome) "no checks are declared")))))
  (testing "a typecheck alone does not run more than one process"
    (let [calls (atom [])]
      (quint/check-entry (fn [_ _] (swap! calls conj :ran) {:exit 0 :out "" :err ""})
                         "/q/quint" "." {:file "a.qnt" :main "m" :checks nil})
      (is (= [:ran] @calls)))))

(deftest an-unrunnable-check-is-one-error-that-does-not-stop-the-others
  (testing "an unknown kind is an error naming the kind, never ok"
    (let [calls (atom [])
          runner (fake-runner {} calls)
          verdict (first (:results (quint/check-entry runner "/q/quint" "."
                                                      {:file "a.qnt" :main "m"
                                                       :checks [{:id :a :kind :ltl
                                                                 :name "x" :expect :holds}]})))]
      (is (= :error (:verdict verdict)))
      (is (str/includes? (:detail verdict) ":ltl"))
      (is (not (:ok? verdict)))
      (testing "nothing was run for it: only the typecheck and the parse"
        (is (= ["typecheck" "parse"] (mapv second @calls))))))
  (testing "a check with no :expect is an error naming the missing key"
    (let [verdict (first (:results (quint/check-entry (fake-runner {} (atom [])) "/q/quint" "."
                                                     {:file "a.qnt" :main "m"
                                                      :checks [{:id :a :kind :invariant :name "x"}]})))]
      (is (= :error (:verdict verdict)))
      (is (str/includes? (:detail verdict) ":expect"))
      (is (not (:ok? verdict)))))
  (testing "the other checks of the entry still run and can still pass"
    (let [runner (fake-runner {"tooLow" (recorded "invariant-violated")} (atom []))
          outcome (quint/check-entry runner "/q/quint" "."
                                     {:file "a.qnt" :main "counter"
                                      :checks [{:id :bad :kind :ltl :name "x" :expect :holds}
                                               too-low]})]
      (is (= [:error :violated] (mapv :verdict (:results outcome))))
      (is (= [false true] (mapv :ok? (:results outcome))))
      (is (false? (:ok? outcome))))))

(def ^:private parsed
  ;; The recorded parse output is JSON, so it goes through the same reader the
  ;; checker uses.
  (quint/read-json (slurp (io/file recorded-root "parse-counter" "stdout.json"))))

(deftest read-json-reads-data-and-never-evaluates
  (is (= {:a [1 true nil] :b "null"} (quint/read-json "{\"a\": [1, true, null], \"b\": \"null\"}")))
  (testing "a string holding null, a colon or an escaped quote is copied untouched"
    (is (= {:s "x\": null" :t "a:b"} (quint/read-json "{\"s\":\"x\\\": null\",\"t\" : \"a:b\"}"))))
  (testing "tool output is data: a reader-eval form is refused, not run"
    (is (thrown? Exception (quint/read-json "{\"a\": #=(+ 1 2)}")))))

(defn- on-small-stack
  "Run `f` on a new thread with a 1 MB stack, the JVM's default for a thread,
   and answer `[:value v]` or `[:threw t]`, an Error included."
  [f]
  (let [result (promise)
        thread (Thread. (.getThreadGroup (Thread/currentThread))
                        ^Runnable (fn []
                                    (deliver result (try [:value (f)]
                                                         (catch Throwable t [:threw t]))))
                        "quint-json-small-stack"
                        (long (* 1024 1024)))]
    (.start thread)
    (.join thread)
    @result))

(defn- nested
  "JSON text of `depth` arrays, one inside the other, around the number 1."
  [depth]
  (str (str/join (repeat depth "[")) "1" (str/join (repeat depth "]"))))

(defn- unwrap
  "The value `depth` single-element vectors deep inside `value`."
  [value depth]
  (loop [v value n depth]
    (if (and (pos? n) (vector? v) (= 1 (count v))) (recur (first v) (dec n)) v)))

(deftest read-json-reads-a-long-string-and-deep-nesting
  (testing "a string of 5000 characters, the size a Quint /// doc comment takes,
            reads on a 1 MB stack"
    (let [doc (str/join (repeat 5000 "d"))
          [tag value] (on-small-stack #(quint/read-json (str "{\"doc\": \"" doc "\"}")))]
      (is (= :value tag) (str value))
      (is (= {:doc doc} value))))
  (testing "arrays nested 500 deep read on a 1 MB stack"
    (let [[tag value] (on-small-stack #(quint/read-json (nested 500)))]
      (is (= :value tag) (str value))
      (is (= 1 (unwrap value 500)))))
  (testing "arrays nested to Jackson's default depth bound, 1000, read on a 1 MB
            stack, so no StackOverflowError is reachable below the bound"
    (let [[tag value] (on-small-stack #(quint/read-json (nested 1000)))]
      (is (= :value tag) (str value))
      (is (= 1 (unwrap value 1000))))))

(deftest a-parse-that-cannot-be-read-fails-closed-and-never-throws
  (let [doc (str/join (repeat 6000 "d"))
        with-doc (str/replace-first parse-json "\"name\":\"counter\""
                                    (str "\"name\":\"counter\",\"doc\":\"" doc "\""))
        run (fn [text]
              (on-small-stack
               #(quint/check-entry (fn [argv _]
                                     (if (= "parse" (second argv))
                                       (do (spit (last argv) text)
                                           {:exit 0 :out "" :err "" :wall-ms 1})
                                       {:exit 0 :out "[ok] No violation found (1ms)."
                                        :err "" :wall-ms 1}))
                                   "/q/quint" "."
                                   {:file "a.qnt" :main "counter" :checks [bounded]})))]
    (testing "the recorded parse with a 6000-character doc string still runs its check"
      (let [[tag outcome] (run with-doc)]
        (is (= :value tag) (str outcome))
        (is (= [:holds] (mapv :verdict (:results outcome))))
        (is (true? (:ok? outcome)))))
    (doseq [[label text] [["malformed JSON" "{\"modules\": ["]
                          ["nesting 5000 deep" (nested 5000)]]]
      (testing (str label ": every check is an error naming the missing definition")
        (let [[tag outcome] (run text)]
          (is (= :value tag) (str outcome))
          (is (= [:error] (mapv :verdict (:results outcome))))
          (is (str/includes? (str (get-in outcome [:results 0 :detail]))
                             "declares no definition")))))))

(deftest a-qualifier-is-read-from-the-module-by-name
  (is (= "temporal" (quint/qualifier-of parsed "counter" "settles")))
  (is (= "val" (quint/qualifier-of parsed "counter" "tooLow")))
  (is (= "action" (quint/qualifier-of parsed "counter" "advance")))
  (testing "a name the module does not have, and a module it does not have"
    (is (nil? (quint/qualifier-of parsed "counter" "nope")))
    (is (nil? (quint/qualifier-of parsed "other" "bounded")))))

(deftest a-kind-that-disagrees-with-the-definition-is-refused
  (testing "the reviewer's case: a state predicate passed as --temporal is green
            on its own, so the mismatch has to be caught before the run"
    (is (str/includes? (quint/kind-problem parsed "counter"
                                          {:id :a :kind :temporal :name "tooLow" :expect :holds})
                       "is a val, not a temporal property")))
  (testing "a temporal property passed as --invariant is refused too"
    (is (str/includes? (quint/kind-problem parsed "counter"
                                          {:id :a :kind :invariant :name "settles" :expect :violated})
                       "not a state predicate")))
  (testing "an action is not a state predicate"
    (is (str/includes? (quint/kind-problem parsed "counter"
                                          {:id :a :kind :invariant :name "advance" :expect :holds})
                       "is a action, not a state predicate")))
  (testing "a name the module does not define is refused"
    (is (str/includes? (quint/kind-problem parsed "counter"
                                          {:id :a :kind :invariant :name "nope" :expect :holds})
                       "declares no definition")))
  (testing "the right pairs pass"
    (is (nil? (quint/kind-problem parsed "counter" bounded)))
    (is (nil? (quint/kind-problem parsed "counter" settles)))))

(deftest a-mismatched-check-is-one-error-and-the-others-still-run
  (let [calls (atom [])
        runner (fake-runner {"tooLow" (recorded "invariant-violated")} calls)
        bogus {:id :bogus :kind :temporal :name "tooLow" :expect :holds}
        outcome (quint/check-entry runner "/q/quint" "."
                                   {:file "a.qnt" :main "counter"
                                    :checks [bogus too-low]})]
    (testing "tooLow is a state predicate, so the :temporal check beside it is red"
      (is (= [:error :violated] (mapv :verdict (:results outcome))))
      (is (= [false true] (mapv :ok? (:results outcome))))
      (is (str/includes? (get-in outcome [:results 0 :detail]) "not a temporal property")))
    (testing "the mismatched check was not run, the good one was"
      (is (= ["tooLow"] (mapv last (filter #(= "verify" (second %)) @calls)))))))

(deftest resolve-quint-reads-a-given-environment
  (testing "HIVE_QUINT wins over PATH"
    (is (= "/opt/quint" (quint/resolve-quint {"HIVE_QUINT" "/opt/quint"
                                              "PATH" "/nowhere"}))))
  (testing "a PATH entry is searched when HIVE_QUINT is unset or blank"
    (let [dir (System/getProperty "java.io.tmpdir")
          fake (io/file dir "quint")]
      (spit fake "")
      (.setExecutable fake true)
      (try
        (is (= (.getPath fake) (quint/resolve-quint {"PATH" (str dir)})))
        (is (nil? (quint/resolve-quint {"HIVE_QUINT" "  " "PATH" "/nowhere"})))
        (finally (.delete fake)))))
  (testing "nothing found is nil, and HIVE_QUINT is taken as given"
    (is (nil? (quint/resolve-quint {})))
    (is (= "/nope/quint" (quint/resolve-quint {"HIVE_QUINT" "/nope/quint" "PATH" "/nowhere"})))))

(deftest a-notation-resolves-its-own-tool-and-says-unavailable-when-it-cannot
  (testing "with no :quint in the context the method resolves the tool itself,
            from the context's :env"
    (let [calls (atom [])
          outcome (behaviour/check-behaviour {:notation :quint :file "a.qnt" :main "counter"
                                              :checks [bounded]}
                                              {:runner (fake-runner {} calls)
                                               :env {"HIVE_QUINT" "/q/quint"}
                                               :module-dir "."})]
      (is (:ok? outcome))
      (testing "the resolved path is what the argv starts with"
        (is (= "/q/quint" (ffirst @calls))))))
  (testing "an empty environment answers :unavailable, never a pass, and nothing runs"
    (let [outcome (behaviour/check-behaviour {:notation :quint :file "a.qnt" :main "m"
                                              :checks [bounded]}
                                              {:runner (fn [_ _] (throw (Exception. "ran")))
                                               :env {}
                                               :module-dir "."})]
      (is (false? (:ok? outcome)))
      (is (= :unavailable (:verdict outcome)))
      (is (str/includes? (:detail outcome) "no quint")))))

(deftest an-unknown-notation-is-an-error-that-names-it
  (is (= {:ok? false :verdict :error :detail "unknown behaviour notation :tla"}
         (behaviour/check-behaviour {:notation :tla} {})))
  (testing "an entry with no notation at all is the same error"
    (is (= :error (:verdict (behaviour/check-behaviour {} {}))))))
