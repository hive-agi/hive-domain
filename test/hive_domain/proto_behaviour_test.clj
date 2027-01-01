(ns hive-domain.proto-behaviour-test
  "One proto file yields the DomainSpec machine of each worked example."
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.evidence :as evidence]
            [hive-domain.examples.caixa :as caixa]
            [hive-domain.examples.outbound :as outbound]
            [hive-domain.examples.parcela :as parcela]
            [hive-domain.machine :as machine]
            [hive-domain.emit.recife]
            [hive-domain.mutate]
            [hive-domain.proof]
            [hive-domain.proof :as proof]
            [hive-domain.proto :as proto]
            [hive-domain.workspace :as workspace]
            [hive-domain.proto.behaviour :as behaviour]
            [hive-domain.proto-behaviour-fixtures :as fixtures]
            [hive-domain.stateful]
            [clojure.string :as str]
            [clojure.edn :as edn]
            [hive-domain.refused-machine :as refused]
            [hive-domain.kernel-skip :as kernel]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def behaviour-root "test/fixtures/proto/behaviour")

(defn- temp-project []
  (.toFile (java.nio.file.Files/createTempDirectory
            "hive-domain-proto-behaviour"
            (make-array java.nio.file.attribute.FileAttribute 0))))

(defn- config [root file domain-id version]
  {:project-dir (.getAbsolutePath (temp-project))
   :proto-paths [(.getCanonicalPath (io/file root))
                 (.getCanonicalPath (io/file "proto"))]
   :files [file]
   :namespace 'hive-domain.generated.behaviour
   :tooling? false
   :domain-id domain-id
   :domain-version version})

(defn- generated
  "The DomainSpec `file` under `root` generates."
  [root file domain-id version]
  (:domain (proto/transpile! (config root file domain-id version))))

(defn- behaviour-view
  "`spec` without what Proto adds to every type and spec it generates: the
   lossless `:wire` facts and the `:metadata` provenance."
  [spec]
  (-> spec
      (dissoc :metadata)
      (update :types update-vals #(dissoc % :wire))))

(def examples
  "name -> [hand-written spec, machine id]."
  {"parcela" [(parcela/spec) :parcela/machine]
   "caixa" [(caixa/spec) :caixa/machine]
   "outbound" [outbound/spec :outbound/message]})

(defn- invariant-states [spec machine-id]
  (parcela/invariant-states spec machine-id))

(deftest the-fixtures-are-rendered-from-the-examples
  (doseq [[example [spec machine-id]] examples
          :let [normal (domain/normalize spec)]]
    (testing example
      (is (= (slurp (io/file behaviour-root (str example ".proto")))
             (fixtures/render normal machine-id (invariant-states normal machine-id)))))))

(deftest one-proto-yields-the-hand-written-machine
  (doseq [[example [spec machine-id]] examples
          :let [normal (domain/normalize spec)
                from-proto (behaviour-view
                            (generated behaviour-root (str example ".proto")
                                       (:domain/id normal) (:domain/version normal)))]]
    (testing (str example ": the machine, its laws and its types are equal")
      (is (= (get-in normal [:machines machine-id])
             (get-in from-proto [:machines machine-id])))
      (is (= (:laws normal) (:laws from-proto)))
      (is (= normal from-proto)))
    (testing (str example ": the spec hash evidence computes is the same")
      (is (= (evidence/spec-hash normal) (evidence/spec-hash from-proto)))
      (is (= (machine/declaration-hash {:domain normal :machine machine-id})
             (machine/declaration-hash {:domain from-proto :machine machine-id}))))
    (testing (str example ": annotated RPCs are transitions, not operations")
      (is (= {} (:operations from-proto))))))

(defn- refusal [file]
  (try (generated "test/fixtures/proto/refused" file :counter/v1 "0.1.0")
       nil
       (catch clojure.lang.ExceptionInfo error (ex-data error))))

(deftest an-inexpressible-option-is-refused-naming-the-method
  (testing "a guard outside the Expr vocabulary"
    (is (= {:error :hive-domain.proto/inexpressible :service "Counter" :method "Bump"
            :option :guard :reason :not-an-expression}
           (select-keys (refusal "inexpressible_guard.proto")
                        [:error :service :method :option :reason]))))
  (testing "an update reading a variable a transition does not bind"
    (is (= {:service "Counter" :method "Bump" :option :updates :reason :unbound-variable}
           (select-keys (refusal "unbound_update.proto")
                        [:service :method :option :reason]))))
  (testing "a transition option on a service with no machine state"
    (is (= {:service "Counter" :method "Bump" :option :machine-state :reason :missing}
           (select-keys (refusal "orphan_guard.proto")
                        [:service :method :option :reason])))))

(deftest machine-terminates-is-refused-by-name
  ;; 0.2's bool machine_terminates has no meaning in 0.3: machine_terminal
  ;; carries the end-state expression instead.
  (is (= {:error :hive-domain.proto/inexpressible :service "Counter"
          :option :machine-terminates :reason :removed}
         (select-keys (refusal "terminates_removed.proto")
                      [:error :service :option :reason]))))

(deftest behaviour-and-resolve-domains-declare-contracts
  (let [schemas (get (malli.core/function-schemas) 'hive-domain.proto.behaviour)]
    (is (contains? schemas 'behaviour))
    (is (contains? schemas 'resolve-domains)))
  (testing "what behaviour answers conforms to its declared output"
    (is (malli.core/validate behaviour/Behaviour
                             (behaviour/behaviour
                              [{:service "Counter" :id :counter/machine :state-id :counter/state
                                :initial "{:n 0}"
                                :methods [{:method "Bump" :id :counter/bump :input :counter/no-input
                                           :guard "true" :updates "{}"}]}])))))

(deftest an-absent-machine-initial-is-refused-by-name
  ;; A machine_state with no machine_initial used to lower to :initial nil and
  ;; was only refused later, by declaration-hash.
  (is (= {:error :hive-domain.proto/inexpressible :service "Counter"
          :option :machine-initial :reason :missing}
         (try (behaviour/behaviour
               [{:service "Counter" :id :counter/machine :state-id :counter/state
                 :methods [{:method "Bump" :id :counter/bump :input :counter/no-input
                            :guard "true" :updates "{}"}]}])
              nil
              (catch clojure.lang.ExceptionInfo error
                (select-keys (ex-data error) [:error :service :option :reason]))))))

(defn- guard-refusal
  "The refusal of a one-transition service whose guard option is `text`, or
   the guard it yields when nothing is refused."
  [text]
  (try (get-in (behaviour/behaviour
                [{:service "Counter" :id :counter/machine :state-id :counter/state
                  :initial "{:n 0}"
                  :methods [{:method "Bump" :id :counter/bump :input :counter/no-input
                             :guard text :updates "{:n 1}"}]}])
               [:machines :counter/machine :transitions :counter/bump :guard])
       (catch clojure.lang.ExceptionInfo error
         (select-keys (ex-data error) [:service :method :option :reason]))))

(deftest an-option-holds-exactly-one-edn-form
  (testing "an option with no form is refused, never read as a nil guard"
    (doseq [text ["" "   " ";; only a comment" "#_ [:= 1 1]"]]
      (is (= {:service "Counter" :method "Bump" :option :guard :reason :no-form}
             (guard-refusal text))
          (pr-str text))))
  (testing "a second form is refused, never silently dropped"
    (is (= {:service "Counter" :method "Bump" :option :guard :reason :several-forms}
           (guard-refusal "[:= 1 1] [:= 1 2]"))))
  (testing "one form, a trailing comment allowed"
    (is (= [:= 1 1] (guard-refusal "[:= 1 1] ;; why")))))

(deftest an-unreadable-option-names-where-in-its-text-reading-stopped
  (let [refused (fn [text]
                  (try (behaviour/behaviour
                        [{:service "Counter" :id :counter/machine :state-id :counter/state
                          :initial "{:n 0}"
                          :methods [{:method "Bump" :id :counter/bump :input :counter/no-input
                                     :guard text :updates "{}"}]}])
                       nil
                       (catch clojure.lang.ExceptionInfo error
                         (select-keys (ex-data error) [:method :option :reason :position]))))]
    (testing "an unbalanced form on the second line is placed on that line"
      (let [{:keys [reason position] :as data} (refused "[:and true\n  [:= 1 1}]")]
        (is (= {:method "Bump" :option :guard :reason :unreadable-edn}
               (dissoc data :position)))
        (is (= 2 (:line position)) (pr-str position))
        (is (pos-int? (:column position)))
        (is (= :unreadable-edn reason))))
    (testing "a readable option carries no position"
      (is (nil? (refused "[:= 1 1]"))))))

(deftest a-number-no-lowering-reads-alike-is-refused
  (testing "a ratio, a bigint, a decimal, ##NaN and ##Inf are open literals,
            alone or inside an application"
    (doseq [literal ["1/2" "1N" "1.0M" "##NaN" "##Inf" "##-Inf"]
            text [literal (str "[:= [:get [:var :state] :n] " literal "]")
                  (str "[:in 1 #{" literal "}]")]]
      (is (= {:service "Counter" :method "Bump" :option :guard :reason :open-literal}
             (guard-refusal text))
          text)))
  (testing "a long and a finite double stay closed"
    (is (= [:= 1 1] (guard-refusal "[:= 1 1]")))
    (is (= [:< 0.5 1.5] (guard-refusal "[:< 0.5 1.5]"))))
  (testing "closed-literal? itself"
    (is (behaviour/closed-literal? {:n 1 :tags #{:a} :xs [1.5 "s" nil true]}))
    (doseq [x [1/2 1N 1.0M ##NaN ##Inf ##-Inf [1 1N] {:n 1/2} #{1.0M}]]
      (is (not (behaviour/closed-literal? x)) (pr-str x)))))

(defn- duplicate-refusal
  "The refusal `services` raise, or the behaviour they yield."
  [services]
  (try (behaviour/behaviour services)
       (catch clojure.lang.ExceptionInfo error
         (select-keys (ex-data error) [:service :method :option :value :reason]))))

(def ^:private counter
  {:service "Counter" :id :counter/machine :state-id :counter/state :initial "{:n 0}"})

(deftest a-second-declaration-of-one-id-is-refused-not-overwritten
  (testing "two RPCs lowering to one transition id (Replay_R1 and ReplayR1)"
    (is (= {:service "Counter" :method "Replay_R1" :option :transition
            :value :counter/replay-r1 :reason :duplicate-id}
           (duplicate-refusal
            [(assoc counter :methods
                    [{:method "ReplayR1" :id :counter/replay-r1 :input :counter/no-input
                      :guard "true" :updates "{}"}
                     {:method "Replay_R1" :id :counter/replay-r1 :input :counter/no-input
                      :guard "false" :updates "{}"}])]))))
  (testing "one law id declared twice, here by two services"
    (let [law "{:id :counter/positive :kind :invariant :params {:state :counter/state} :assert true :targets #{:ansatz}}"]
      (is (= {:service "Other" :option :law :value :counter/positive :reason :duplicate-id}
             (duplicate-refusal [(assoc counter :laws [law])
                                 {:service "Other" :id :counter/other :state-id :counter/state
                                  :initial "{:n 0}" :laws [law]}])))))
  (testing "one named type declared twice"
    (is (= {:service "Counter" :option :domain-type :value :counter/x :reason :duplicate-id}
           (duplicate-refusal [(assoc counter :types ["{:id :counter/x :schema :int}"
                                                      "{:id :counter/x :schema :string}"])])))))

(deftest a-proto-without-behaviour-generates-what-it-did-before
  (let [payment (generated "test/fixtures/proto" "hive/domain/test/v1/payment.proto"
                           :hive.domain.test/payment "1.0.0")]
    (is (= {} (:machines payment)))
    (is (= {} (:laws payment)))
    (is (seq (:operations payment)))))

(def ^:private counter-proto
  "A counter from 0 to 2 that may stop at 2; `%s` is the bound of its invariant."
  "syntax = \"proto3\";
package counter;
import \"hive/domain/v1/options.proto\";
message State { int64 n = 1 [(hive.domain.v1.domain_schema) = \"[:int {:min 0, :max 2}]\"]; }
message NoInput {}
service Counter {
  option (hive.domain.v1.machine_state) = \"counter.State\";
  option (hive.domain.v1.machine_initial) = \"{:n 0}\";
  option (hive.domain.v1.machine_terminal) = \"[:= [:get [:var :state] :n] 2]\";
  option (hive.domain.v1.machine_invariants) = \":counter/small\";
  option (hive.domain.v1.law) = \"{:id :counter/small :kind :invariant :params {:state :counter/state} :assert [:<= [:get [:var :state] :n] %s] :targets #{:ansatz}}\";
  rpc Bump(NoInput) returns (State) {
    option (hive.domain.v1.guard) = \"[:< [:get [:var :state] :n] 2]\";
    option (hive.domain.v1.updates) = \"{:n [:+ [:get [:var :state] :n] 1]}\";
  }
}
")

(deftest transpile-tells-its-caller-which-invariant-is-broken
  (let [transpiled (fn [bound]
                     (let [dir (temp-project)]
                       (spit (io/file dir "counter.proto") (format counter-proto bound))
                       (proto/transpile! (config (.getPath dir) "counter.proto"
                                                 :counter/v1 "0.1.0"))))
        broken (transpiled 1)]
    (is (= [[[:counter/counter :invariants :counter/small]
             :reachable-violates-invariant {:n 2}]]
           (map (juxt :subject :reason :state) (:broken-invariants broken))))
    (is (= (:errors (domain/check (:domain broken))) (:broken-invariants broken)))
    (testing "the module is written all the same, so prove can show the counterexample"
      (is (.isFile (io/file (:output-file broken)))))
    (testing "a machine that keeps its invariants has no such key"
      (is (not (contains? (transpiled 2) :broken-invariants))))))

(defn- satisfying
  "`spec` with every law claiming to satisfy `requirements`."
  [spec requirements]
  (update spec :laws update-vals #(assoc % :satisfies requirements)))

(defn- lowered
  "What every lowering produces for the caixa machine of `spec`, as data:
   proof obligations, recife forms, guard mutants and stateful law ids."
  [spec]
  (let [compiled (domain/compile-domain spec)
        machine (get-in compiled [:machines :caixa/machine])
        stateful (hive-domain.stateful/machine machine)]
    {:obligations (hive-domain.proof/obligations compiled)
     :recife (hive-domain.emit.recife/forms (get-in machine [:recife :plan]))
     :mutants (map #(dissoc % :machine) (hive-domain.mutate/guard-mutants machine))
     :stateful (map #(select-keys % [:id]) (concat (:invariants stateful) (:goals stateful)))}))

(deftest satisfies-traces-a-law-and-changes-only-the-hash
  (let [spec (caixa/spec)
        traced (satisfying spec ["REQ-caixa-1" "REQ-caixa-2"])]
    (testing "every lowering ignores it"
      (is (= (lowered spec) (lowered traced))))
    (testing "it is part of the declaration, so its hash changes"
      (is (not= (evidence/spec-hash spec) (evidence/spec-hash traced)))
      (is (not= (machine/declaration-hash {:domain spec :machine :caixa/machine})
                (machine/declaration-hash {:domain traced :machine :caixa/machine}))))
    (testing "it must be a vector of strings, and unknown law keys stay refused"
      (is (thrown? clojure.lang.ExceptionInfo (domain/validate! (satisfying spec [:req]))))
      (is (thrown? clojure.lang.ExceptionInfo
                   (domain/validate! (update spec :laws update-vals #(assoc % :bogus 1))))))))

(defn- proto-twin
  "The DomainSpec caixa.proto generates with `edit` applied to its text, or
   the ex-data of the refusal."
  [edit]
  (let [dir (temp-project)
        text (edit (slurp (io/file behaviour-root "caixa.proto")))]
    (spit (io/file dir "caixa.proto") text)
    (try (generated (.getPath dir) "caixa.proto" :caixa/v1 "0.1.0")
         (catch clojure.lang.ExceptionInfo error (ex-data error)))))

(defn- proto-twin-unchecked
  "The DomainSpec caixa.proto generates with `edit` applied, lowered through
   `hive-domain.proto/descriptor->domain-unchecked`: the seam for a twin
   `check` refuses, where `descriptor->domain` would throw."
  [edit]
  (let [dir (temp-project)
        text (edit (slurp (io/file behaviour-root "caixa.proto")))]
    (spit (io/file dir "caixa.proto") text)
    (let [cfg (config (.getPath dir) "caixa.proto" :caixa/v1 "0.1.0")]
      (proto/descriptor->domain-unchecked (#'proto/protoc-descriptor! cfg) cfg))))

(defn- in-namespace
  "`spec` with every `caixa`-namespaced keyword renamed into `run`. A theorem
   name is installed in the kernel environment of the JVM, so a twin measured
   after the real caixa keeps its own ids instead of re-installing proven
   names."
  [spec run]
  (let [rename #(if (= "caixa" (namespace %)) (keyword run (name %)) %)
        walk (fn walk [value]
               (cond
                 (keyword? value) (rename value)
                 (map? value) (into (empty value) (map (fn [[k v]] [(walk k) (walk v)])) value)
                 (vector? value) (mapv walk value)
                 (set? value) (into #{} (map walk) value)
                 :else value))]
    (walk spec)))

(def ^:private apply-r1-guard
  "[:and [:= [:get [:var :state] :status] :open] [:= [:get [:var :state] :applied-1] 0]]")

(def ^:private narrowed-guard "[:= [:get [:var :state] :status] :open]")

(defn- edit-guard-only
  "The reviewer's twin: the guard of ApplyR1 widened, nothing else."
  [text]
  (str/replace-first text (str "guard) = \"" apply-r1-guard)
                     (str "guard) = \"" narrowed-guard)))

(defn- hand-twin
  "The hand-written caixa under ids in `run` with the guard of apply-r1
   widened and its step laws generated again: the twin edited in guard and
   premise."
  [run]
  (let [machine (keyword run "machine")
        base (assoc-in (caixa/spec run)
                       [:machines machine :transitions (keyword run "apply-r1") :guard]
                       (edn/read-string narrowed-guard))]
    (update base :laws merge (caixa/step-laws (domain/normalize base) machine))))

(deftest a-premise-narrower-than-the-guard-is-refused-on-both-paths
  ;; The widened guard lets apply-r1 post a second time. That step leaves the
  ;; state domain from a reachable state, so `check` names it first, then
  ;; every step law whose premise the guard no longer implies.
  (testing "proto: the guard edited alone is refused, with a witness"
    (let [{:keys [errors]} (proto-twin edit-guard-only)
          [exit refusal] errors]
      (is (= [:enabled-transition-leaves-finite-state-domain :law-premise-narrower-than-guard]
             (distinct (map :reason errors))))
      (is (= [:caixa/machine :transition :caixa/apply-r1] (:subject exit)))
      (is (= [1 2] (map #(get-in exit [% :applied-1]) [:state :next])))
      (is (= [:caixa/machine :law :caixa/applied-is-final-1.apply-r1.1 :checked-on]
             (:subject refusal)))
      (is (= :caixa/apply-r1 (:transition refusal)))
      (is (= 1 (get-in refusal [:state :applied-1])))))
  (testing "hand-written: the same edit is refused the same way"
    (is (= [:enabled-transition-leaves-finite-state-domain :law-premise-narrower-than-guard]
           (distinct (map :reason (:errors (domain/check
                                            (assoc-in (caixa/spec)
                                                      [:machines :caixa/machine :transitions
                                                       :caixa/apply-r1 :guard]
                                                      (edn/read-string narrowed-guard)))))))))
  (testing "guard and premise edited together: no premise is narrower, and the
            second post is still refused, alike on both paths"
    (let [{:keys [errors]} (proto-twin #(str/replace % apply-r1-guard narrowed-guard))]
      (is (= [[[:caixa/machine :transition :caixa/apply-r1]
               :enabled-transition-leaves-finite-state-domain]
              [[:caixa/machine :law :caixa/applied-is-final-1.apply-r1.1 :checked-on]
               :step-violates-law]
              [[:caixa/machine :law :caixa/applied-is-final-1.apply-r1.2 :checked-on]
               :step-violates-law]]
             (map (juxt :subject :reason) errors)))
      (is (= [1 2] (map #(get-in (first errors) [% :applied-1]) [:state :next])))
      (is (= errors (:errors (domain/check (hand-twin "caixa"))))))))

(def ^:private bump
  {:method "Bump" :id :counter/bump :input :counter/no-input :guard "true" :updates "{}"})

(def ^:private step-law
  "{:id :counter/stays :kind :relation :params {:state :counter/state} :assert true}")

(deftest proto-facts-the-ir-cannot-see-are-refused
  (testing "i: behaviour options on a streaming rpc"
    (is (= {:service "Counter" :method "Bump" :option :transition :reason :streaming-rpc}
           (select-keys (duplicate-refusal [(assoc counter :methods [(assoc bump :streaming? true)])])
                        [:service :method :option :reason]))))
  (testing "j: a machine option on a service with no machine_state"
    (doseq [[k option text] [[:laws :law [step-law]]
                             [:invariants :machine-invariants [":counter/stays"]]
                             [:initial :machine-initial "{:n 0}"]]]
      (is (= {:service "Plain" :option option :reason :no-machine-state}
             (select-keys (duplicate-refusal [{:service "Plain" :id :counter/plain k text}])
                          [:service :option :reason]))
          (pr-str k))))
  (testing "a law on a transition method is checked on that transition"
    (is (= {:transition :counter/bump}
           (get-in (duplicate-refusal [(assoc counter :methods [(assoc bump :laws [step-law])])])
                   [:laws :counter/stays :checked-on]))))
  (testing "a law on a method naming another transition is refused"
    (is (= {:service "Counter" :method "Bump" :option :law :reason :checked-on-mismatch}
           (select-keys
            (duplicate-refusal
             [(assoc counter :methods
                     [(assoc bump :laws [(str "{:id :counter/stays :kind :relation"
                                              " :params {:state :counter/state} :assert true"
                                              " :checked-on {:transition :counter/other}}")])])])
            [:service :method :option :reason])))))

(deftest ^:kernel the-kernel-refuses-the-twin-edited-in-guard-and-premise
  ;; `check` refuses this twin on both paths, so the generator emits nothing
  ;; for the edited proto file. The kernel verdicts are measured on BOTH
  ;; twins, lowered without the check: the hand-written one, and the one the
  ;; edited proto lowers to through `descriptor->domain-unchecked`. Each is
  ;; moved to its own namespace (a theorem name is installed in the JVM's
  ;; kernel environment, so both must be fresh), and the proto one also gets
  ;; its step laws generated again from the widened guard. The two are then
  ;; the same machine, and must answer alike at every obligation.
  (if-let [ports (workspace/ansatz-ports (temp-project))]
    (let [backend (proof/ansatz-backend ports)
          ;; the obligations under ids in any namespace, keyed by local name
          verdicts (fn [artifact]
                     (into (sorted-map)
                           (for [[id obligation] (proof/obligations artifact)
                                 :when (re-find #"applied-is-final-1\.apply-r[12]\.[12]$"
                                                (name id))]
                             [(name id) (:status (proof/attempt backend obligation))])))
          ;; the kernel refuses the broken step: :rejected, never :error
          expected {"applied-is-final-1.apply-r1.1" :rejected "applied-is-final-1.apply-r1.2" :rejected
                    "applied-is-final-1.apply-r2.1" :proven "applied-is-final-1.apply-r2.2" :proven}
          regenerate (fn [spec run]
                       (let [spec (in-namespace spec run)
                             machine (keyword run "machine")]
                         (update spec :laws merge (caixa/step-laws (domain/normalize spec) machine))))
          hand (verdicts (refused/exits-only (hand-twin (str "twin" (System/nanoTime)))))]
      (testing "the hand-written twin"
        (is (= expected hand)))
      (testing "the proto twin, through the unchecked proto seam"
        (let [proto (verdicts (refused/exits-only
                               (regenerate (proto-twin-unchecked edit-guard-only)
                                           (str "proto" (System/nanoTime)))))]
          (is (= expected proto))
          (is (= hand proto) "the two twins agree at every obligation"))))
    (kernel/skip! "the twin verdicts were not measured")))

(deftest descriptor-facts-are-refused-through-the-real-path
  (testing "i: a streaming rpc with behaviour options, read from the descriptor"
    (doseq [file ["streaming_transition.proto" "streaming_client_transition.proto"
                  "streaming_bidi_transition.proto"]]
      (is (= {:error :hive-domain.proto/inexpressible :service "Counter" :method "Bump"
              :option :transition :reason :streaming-rpc}
             (select-keys (refusal file) [:error :service :method :option :reason]))
          file)))
  (testing "M2: :invariant-states over a law reading a missing field is named"
    (is (= [[[:counter/counter :law :counter/small :assert] :unknown-field]]
           (map (juxt :subject :reason)
                (:errors (refusal "invariant_states_unknown_field.proto"))))))
  (testing "M2: the proto refusal message names the subject and the reason, as core's does"
    (is (= (str "Invalid DomainSpec: "
                (pr-str [[:counter/counter :law :counter/small :assert] :unknown-field]))
           (try (generated "test/fixtures/proto/refused" "invariant_states_unknown_field.proto"
                           :counter/v1 "0.1.0")
                nil
                (catch clojure.lang.ExceptionInfo error (ex-message error)))))))
