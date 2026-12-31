(ns hive-domain.declared-test
  "Only `hive-domain.declared` reads a law's `:when` and `:assert` or a
   transition's `:guard`. Any other mention of those keys in `src` is counted
   here with the reason it is not such a read, so a new reader that tests the
   value fails this test until it asks `hive-domain.declared`."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.declared :as declared]
            [rewrite-clj.node :as n]
            [rewrite-clj.parser :as parser]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private fields #{:when :assert :guard})
(def ^:private field-names '#{when assert guard})

(defn- without-modifiers
  "The binding vector of a `for` or `doseq` without its `:when` modifiers."
  [bindings]
  (mapcat (fn [[target expression]] (if (= :when target) [expression] [target expression]))
          (partition-all 2 bindings)))

(defn- mentions
  "How often `form` names a field: the keyword anywhere but as a `for`
   modifier, or the symbol in a `:keys` destructuring. rewrite-clj reads a
   reader conditional as `(read-string text)`, so its text is parsed again."
  [form]
  (cond
    (contains? fields form) 1
    (and (seq? form) (= 'read-string (first form)) (string? (second form)))
    (reduce + (map (comp mentions n/sexpr)
                   (filter n/sexpr-able? (n/children (parser/parse-string (second form))))))
    (and (seq? form) ('#{for doseq} (first form)) (vector? (second form)))
    (reduce + (map mentions (concat (without-modifiers (second form)) (drop 2 form))))
    (map? form)
    (reduce + (map (fn [[k v]]
                     (if (and (keyword? k) (= "keys" (name k)) (vector? v))
                       (count (filter #(field-names (symbol (name %))) v))
                       (+ (mentions k) (mentions v))))
                   form))
    (coll? form) (reduce + (map mentions form))
    :else 0))

(defn- form-name [form]
  (if (and (seq? form) (symbol? (second form))) (str (second form)) (pr-str (first form))))

(defn- file-mentions
  "`{\"path::form\" n}` of every top-level form of `text` naming a field."
  [path text]
  (->> (n/children (parser/parse-string-all text))
       (filter n/sexpr-able?)
       (keep (fn [node]
               (let [form (n/sexpr node)
                     found (mentions form)]
                 (when (pos? found) {(str path "::" (form-name form)) found}))))
       (apply merge-with + {})))

(defn- source-roots
  "The sources of the library and of every module."
  []
  (into [(io/file "src/hive_domain")]
        (comp (map #(io/file % "src/hive_domain")) (filter #(.isDirectory ^java.io.File %)))
        (.listFiles (io/file "modules"))))

(defn- source-mentions []
  (into (sorted-map)
        (mapcat (fn [^java.io.File root]
                  (eduction
                   (comp (filter #(re-find #"\.clj[cs]?$" (.getName ^java.io.File %)))
                         (map #(str/replace (str (.relativize (.toPath root) (.toPath ^java.io.File %)))
                                            java.io.File/separator "/"))
                         (remove #{"declared.cljc"})
                         (mapcat #(file-mentions % (slurp (io/file root %)))))
                   (file-seq root))))
        (source-roots)))

(def ^:private not-reads
  "Every other mention: `[count why it does not decide presence by value]`."
  (let [label "names the guard part in a refusal or finding"
        writes "builds the field, reads nothing"
        copies "select-keys keeps the entry as declared"
        loop-guard "the guard of a refinement loop, required by Stmt"
        option "the proto option text, nil when the option is not written"]
    {"case_export.cljc::machine-essence" [1 copies]
     "case_export.cljc::named-guard" [1 writes]
     "check_machine.cljc::guard-violations" [2 label]
     "core.cljc::valid-report" [1 "names the premise in a warning"]
     "emit/go/claims.clj::read-transition" [1 copies]
     "emit/go/plan.clj::transition-plan" [1 label]
     "emit/tla.clj::action" [1 label]
     "emit/web/plan.clj::transition-plan" [1 label]
     "examples/refine.cljc::Stmt" [1 loop-guard]
     "examples/refine.cljc::expressions" [1 loop-guard]
     "examples/refine.cljc::loop-rule" [1 loop-guard]
     "examples/refine.cljc::run-loop" [1 loop-guard]
     "flow.cljc::Violation" [1 label]
     "flow.cljc::transition-violations" [1 label]
     "lower/inductive.cljc::step-claim" [1 label]
     "machine.clj::substituted-spec" [1 writes]
     "premise.cljc::refusals" [2 "names the premise it refuses"]
     "mutate.cljc::guard-mutants" [1 writes]
     "mutate/negate.cljc::negate-mutants" [1 writes]
     "proto/behaviour.cljc::guard-of" [3 label]
     "proto/behaviour.cljc::transition" [2 option]
     "proto/behaviour.cljc::transition-method?" [1 option]
     "proto/options.clj::method-numbers" [1 option]
     "proto/refinement.clj::statement" [2 loop-guard]
     "refine/assigned.cljc::visit-loop" [1 loop-guard]
     "refine/inside.cljc::walk" [1 loop-guard]
     "refine/lower.clj::loop-form" [1 loop-guard]
     "schema.cljc::LawDef" [2 "declares the keys"]
     "schema.cljc::TransitionDef" [1 "declares the key"]
     "transition.cljc::DomainIndex" [1 "declares the key of the index"]
     "transition.cljc::domain-index" [1 "builds the index entry of the declared guard"]
     "transition.cljc::enabled?" [1 "reads the index, not the transition"]}))

(deftest only-declared-reads-the-optional-fields-of-laws-and-transitions
  (is (= (update-vals not-reads first) (source-mentions))
      (str "read the field through hive-domain.declared; a mention that is no read of a law"
           " or a transition goes into `not-reads` with its reason")))

(deftest the-scan-sees-each-way-to-test-the-value
  (doseq [source ["(defn r [law] (if (:when law) 1 2))"
                  "(defn r [law] (some? (get law :assert)))"
                  "(defn r [spec] (get-in spec [:laws :x :assert]))"
                  "(defn r [{:keys [guard]}] (if (nil? guard) true guard))"
                  "(defn r [{g :guard}] (or g true))"
                  "(defn r [laws] (for [law laws :when (:when law)] law))"
                  "(defn r [law] (keep #(get law %) [:when]))"
                  "(defn r [law] #?(:clj (:when law) :cljs nil))"
                  "(defn r [t] (t :guard))"]]
    (is (= {"f.clj::r" 1} (file-mentions "f.clj" source)) source))
  (testing "a comprehension modifier is no mention"
    (is (= {} (file-mentions "f.clj" "(defn r [xs] (for [x xs :let [y x] :when y] y))")))))

;; --- a caller that asks `declared` and then tests the value ----------------------------
;; An accessor answers an `:entry` or a `:claim`, truthy when the field is there,
;; or with a default the `:value`, which may be nil or false. Testing a value is
;; the defect again, so the scan follows what a form does with the answer.

(defn- answer-of
  "What `form` is under `env` (symbol -> :entry, :claim or :value), or nil."
  [env form]
  (if (symbol? form)
    (get env form)
    (when (and (seq? form) (seq form))
      (let [[head arg :as call] form
            accessor (when (and (symbol? head)
                                (#{"declared" "hive-domain.declared"} (namespace head)))
                       (name head))]
        (cond
          (= "claim" accessor) :claim
          accessor (if (= 2 (count call)) :entry :value)
          (and (= :expression head) (= :claim (answer-of env arg))) :value
          (and (= 'get head) (= :expression (nth call 2 nil)) (= :claim (answer-of env arg))) :value
          (and ('#{val second peek last nth} head) (= :entry (answer-of env arg))) :value)))))

(defn- bound
  "`env` after `target` is bound to an answer of kind `answer`."
  [env target answer]
  (cond
    (symbol? target) (if answer (assoc env target answer) (dissoc env target))
    (vector? target) (let [whole (second (drop-while #(not= :as %) target))
                           value (second target)]
                       (cond-> env
                         (symbol? value) (bound value (when (= :entry answer) :value))
                         whole (bound whole answer)))
    (map? target) (reduce (fn [env [k v]]
                            (cond
                              (= :keys k) (reduce #(bound %1 %2 (when (and (= :claim answer)
                                                                           (= 'expression %2))
                                                                  :value))
                                                  env v)
                              (= :as k) (bound env v answer)
                              (symbol? k) (bound env k (when (and (= :claim answer)
                                                                  (= :expression v))
                                                         :value))
                              :else env))
                          env target)
    :else env))

(defn- tested
  "The operands whose truth or nilness the call `form` asks for."
  [[head & args]]
  (case head
    (if if-not when when-not nil? some? not true? false? boolean some-> some->>) (take 1 args)
    (and or) args
    cond (take-nth 2 args)
    (cond-> cond->>) (take-nth 2 (rest args))
    (= not=) (when (some nil? args) args)
    nil))

(declare value-tests)

(defn- binding-tests
  "`[env found]` after the bindings of `head`, comprehension modifiers
   included."
  [env head bindings]
  (reduce (fn [[env found] [target init]]
            (case target
              :let (let [[env more] (binding-tests env 'let init)] [env (into found more)])
              (:when :while) [env (into found (value-tests env (list 'when init)))]
              (let [answer (answer-of env init)
                    asks? ('#{if-let when-let if-some when-some} head)]
                [(bound env target answer)
                 (cond-> (into found (value-tests env init))
                   (and asks? (= :value answer)) (conj (list head target init)))])))
          [env []]
          (partition-all 2 bindings)))

(defn- value-tests
  "Every call in `form` that asks whether the value of an accessor is nil or
   false."
  [env form]
  (cond
    (and (seq? form) (= 'read-string (first form)) (string? (second form)))
    (mapcat (comp (partial value-tests env) n/sexpr)
            (filter n/sexpr-able? (n/children (parser/parse-string (second form)))))
    (and (seq? form) (vector? (second form))
         ('#{let loop for doseq if-let when-let if-some when-some} (first form)))
    (let [[env found] (binding-tests env (first form) (second form))]
      (into found (mapcat #(value-tests env %)) (drop 2 form)))
    (and (seq? form) (seq form))
    (concat (when (some #(= :value (answer-of env %)) (tested form)) [form])
            (mapcat #(value-tests env %) form))
    (coll? form) (mapcat #(value-tests env %) form)
    :else nil))

(defn- file-value-tests [text]
  (->> (n/children (parser/parse-string-all text))
       (filter n/sexpr-able?)
       (mapcat #(value-tests {} (n/sexpr %)))
       vec))

(deftest no-caller-tests-the-value-an-accessor-answers
  (is (= {} (into {}
                  (comp (filter #(re-find #"\.clj[cs]?$" (.getName ^java.io.File %)))
                        (keep (fn [file]
                                (when-let [found (seq (file-value-tests (slurp file)))]
                                  [(str file) found]))))
                  (mapcat file-seq (source-roots))))
      "ask for the entry, `(declared/premise law)`: it is truthy when the field is declared"))

(deftest the-scan-follows-an-answer-to-its-test
  (doseq [source ["(defn r [law] (if (declared/premise law nil) 1 2))"
                  "(defn r [t] (or (declared/guard t nil) true))"
                  "(defn r [law] (let [p (declared/premise law nil)] (when (some? p) p)))"
                  "(defn r [law] (when-let [p (declared/premise law nil)] p))"
                  "(defn r [law] (let [[_ p] (declared/premise law)] (if p 1 2)))"
                  "(defn r [law] (let [[_ p :as e] (declared/premise law)] (when (and e p) p)))"
                  "(defn r [law] (when (:expression (declared/claim law)) 1))"
                  "(defn r [law] (let [c (declared/claim law)] (nil? (:expression c))))"
                  "(defn r [law] (let [{:keys [expression]} (declared/claim law)] (not expression)))"
                  "(defn r [law] (let [{e :expression} (declared/claim law)] (= nil e)))"
                  "(defn r [laws] (for [law laws :let [p (declared/premise law nil)] :when p] p))"
                  "(defn r [law] (cond (second (declared/assertion law)) 1 :else 2))"
                  "(defn r [law] #?(:clj (if (hive-domain.declared/premise law nil) 1 2)))"]]
    (is (= 1 (count (file-value-tests source))) source))
  (doseq [source ["(defn r [law] (if (declared/premise law) 1 2))"
                  "(defn r [law] (if-let [[_ p] (declared/premise law)] [p] []))"
                  "(defn r [law] (let [[_ p :as e] (declared/premise law)] (when e (f p))))"
                  "(defn r [law] (let [c (declared/claim law)] (and c (holds? (:expression c)))))"
                  "(defn r [law] (holds? (declared/premise law true)))"
                  "(defn r [law] (let [p (declared/premise law nil) p (f p)] (when p 1)))"]]
    (is (= [] (file-value-tests source)) source)))

(deftest a-declared-falsy-expression-is-present
  (doseq [[accessor k] [[declared/premise :when] [declared/assertion :assert]
                        [declared/guard :guard]]
          expression [nil false [:literal nil] true]]
    (is (= [k expression] (accessor {k expression})))
    (is (= expression (accessor {k expression} ::none))))
  (doseq [accessor [declared/premise declared/assertion declared/guard]
          declaration [{} nil]]
    (is (nil? (accessor declaration)))
    (is (= ::none (accessor declaration ::none)))))

(deftest a-claim-is-the-assertion-under-a-declared-premise
  (is (= {:expression nil} (declared/claim {:assert nil})))
  (is (= {:expression [:implies nil false]} (declared/claim {:when nil :assert false})))
  (is (= {:expression [:implies true false]}
         (declared/claim {:kind :always-eventually :when true :assert false})))
  (testing "the premise of a leads-to is its antecedent"
    (is (= {:expression false} (declared/claim {:kind :leads-to :when nil :assert false}))))
  (testing "a compiled law carries its claim"
    (is (= {:expression nil} (declared/claim {:id :x/y :expression nil}))))
  (is (nil? (declared/claim {:when true})))
  (is (nil? (declared/claim nil))))
