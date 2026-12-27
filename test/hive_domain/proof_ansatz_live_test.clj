(ns hive-domain.proof-ansatz-live-test
  "`proof/ansatz-backend` over the REAL hive-ansatz ports and the real Ansatz
   kernel: a lowered Int-fragment law is proven, stored as a content-addressed
   artifact, and re-verified from the stored bytes.

   hive-ansatz and the Ansatz kernel are not dependencies of hive-domain, so
   both are resolved lazily. Without them on the classpath the test says it
   measured nothing. To measure it (hive-ansatz with the CBOR codec, kernel
   0.2.715 or later):

     clojure -Sdeps '{:deps {io.github.hive-agi/hive-ansatz {:local/root \"../hive-ansatz\"}
                             org.replikativ/ansatz          {:mvn/version \"0.2.715\"}}}' \\
             -M:test -n hive-domain.proof-ansatz-live-test

   A theorem name is installed in the kernel environment of the JVM, so each
   run proves under fresh law ids."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.lower.ansatz]
            [hive-domain.lower-enum-test :refer [job] :rename {job job-spec}]
            [hive-domain.proof :as proof]
            [hive-domain.tools :as tools]
            [hive-domain.kernel-skip :as kernel]
            [hive-domain.lower.inductive :as inductive])
  (:import [java.io File]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- adapter [sym]
  (try (requiring-resolve sym) (catch Throwable _not-on-the-classpath nil)))

(defn- temp-store ^File []
  (.toFile (Files/createTempDirectory "hive-domain-ansatz-live"
                                      (make-array FileAttribute 0))))

(defn- file-bytes ^bytes [^File file]
  (Files/readAllBytes (.toPath file)))

(defn- live-ports
  "The ports `proof/ansatz-backend` takes, bound to the live kernel and to
   `store` through `hive-domain.tools/ansatz-ports`, plus `:artifact-file`;
   nil when the kernel is not on the classpath.

   `:persist` exports exactly the proven theorem and names the file by the hash
   of its bytes. `:verify-artifact` trusts neither the name nor the prover: it
   re-hashes the stored bytes, compares the stored theorem's type with the
   certificate's statement, then lets `persistence/import!` kernel-check it."
  [^File store]
  (when-let [ports (tools/ansatz-ports store)]
    (let [file-of (adapter 'hive-ansatz.lift/artifact-file)]
      (assoc ports :artifact-file (fn [address] (io/file store (file-of address)))))))

(defn- env-size
  "The number of constants in the live kernel Env, booting its stdlib first
   so the count before a verdict and the one after it measure the same Env."
  []
  ((adapter 'hive-ansatz.ports/present?) ((adapter 'hive-ansatz.adapters.ansatz/live-env)) "Nat")
  (count (.allConstants ((adapter 'ansatz.core/env)))))

(defn- refusal-installs-nothing
  "Answer the verdict `(verdict-of)` answers and, when it is anything but
   true, assert that the live kernel Env did not grow: a refused artifact
   must leave nothing behind for a later one to cite. Every refusal in this file goes through here."
  [label verdict-of]
  (let [before (env-size)
        verdict (verdict-of)]
    (when-not (true? verdict)
      (is (= before (env-size))
          (str label ": the refused verdict " verdict " changed the live Env")))
    verdict))

(defn- guarded
  "`backend` whose `:verify` asserts `refusal-installs-nothing` on every call."
  [backend]
  (update backend :verify
          (fn [verify]
            (fn [certificate]
              (refusal-installs-nothing (str (:theorem certificate)) #(verify certificate))))))

(defn- spec
  "Two laws over two integers, under ids unique to `run`: strictly-below
   implies at-most, true for every pair, and strictly-below on its own, false
   whenever the two are equal.

   `the-kernel-proves-the-linear-fragment-and-nothing-false` covers the rest of
   the fragment."
  [run]
  (let [id (fn [label] (keyword (str "live" run) label))]
    {:true-law (id "below-is-at-most")
     :false-law (id "always-below")
     :domain
     {:domain/id (id "v1")
      :types {(id "n") :int}
      :operations {}
      :laws
      {(id "below-is-at-most")
       {:kind :invariant
        :params {:x (id "n") :y (id "n")}
        :when [:< [:var :x] [:var :y]]
        :assert [:<= [:var :x] [:var :y]]
        :targets #{:ansatz}}
       (id "always-below")
       {:kind :invariant
        :params {:x (id "n") :y (id "n")}
        :assert [:< [:var :x] [:var :y]]
        :targets #{:ansatz}}}
      :machines {}}}))

(defn- fragment-spec
  "Laws under ids unique to `run`. `:holds` are true for every value their
   schemas admit; `:fails` are false for some. `:open` is where a law that
   holds and that the kernel refuses is pinned; on 0.2.715 there is none (a
   disjunction as the goal was the last, refused by 0.2.79)."
  [run]
  (let [id (fn [label] (keyword (str "frag" run) label))
        law (fn [params expression] {:kind :invariant
                                     :params params
                                     :assert expression
                                     :targets #{:ansatz}})
        due [:get [:var :state] :due]
        paid [:get [:var :state] :paid]
        balance [:>= [:- due paid] 0]
        holds {(id "integer-literal")
               (law {:x (id "n")} [:implies [:> [:var :x] 5] [:> [:var :x] 3]])
               (id "negative-literal")
               (law {:x (id "n")} [:implies [:>= [:var :x] -3]
                                   [:> [:+ [:var :x] 4] 0]])
               (id "literal-addition")
               (law {:x (id "n")} [:< [:var :x] [:+ [:var :x] 1]])
               (id "subtraction")
               (law {:x (id "n")} [:= [:- [:var :x] [:var :x]] 0])
               (id "doubling")
               (law {:x (id "n")} [:implies [:> [:var :x] 0]
                                   [:>= [:* [:var :x] 2] [:var :x]]])
               (id "conjunction-goal")
               (law {:x (id "n")} [:and [:<= [:var :x] [:var :x]]
                                   [:>= [:var :x] [:var :x]]])
               (id "negated-antecedent")
               (law {:x (id "n") :y (id "n")}
                    [:implies [:not [:<= [:var :x] [:var :y]]]
                     [:> [:var :x] [:var :y]]])
               (id "settled-balance")
               (law {:state (id "parcela")} [:implies [:<= paid due] balance])
               (id "bounded-below")
               (law {:state (id "parcela")} [:> [:+ due 1] 0])
               (id "relation-input-natural")
               {:kind :relation
                :assert [:> [:+ [:var :input] 1] 0]
                :targets #{:ansatz}}
               (id "disjunction-goal")
               (law {:x (id "n") :y (id "n")}
                    [:or [:<= [:var :x] [:var :y]] [:> [:var :x] [:var :y]]])}
        fails {(id "unsettled-balance") (law {:state (id "parcela")} balance)
               (id "unbounded-below") (law {:x (id "n")} [:> [:+ [:var :x] 1] 0])}
        open {}]
    {:holds (set (keys holds))
     :fails (set (keys fails))
     :open (set (keys open))
     :domain {:domain/id (id "v1")
              :types {(id "n") :int
                      (id "cents") [:int {:min 0}]
                      (id "parcela") [:map [:due (id "cents")] [:paid (id "cents")]]}
              ;; The relation law reads `:input`, typed by this method alone.
              :operations {(id "bump") {:input (id "cents") :output (id "cents")
                                        :law (id "relation-input-natural")}}
              :laws (merge holds fails open)
              :machines {}}}))

(deftest ^:kernel the-kernel-proves-the-linear-fragment-and-nothing-false
  (let [ports (live-ports (temp-store))]
    (if-not ports
      (println "SKIP: the Ansatz kernel is not on the classpath;"
               "the linear fragment was not measured")
      (let [{:keys [holds fails open domain]} (fragment-spec (System/nanoTime))
            result (proof/prove! (domain/compile-domain domain)
                                 (guarded (proof/ansatz-backend ports)))
            status (fn [ids] (into {} (map (juxt identity
                                                 #(get-in result [:proofs % :status])))
                                   ids))]
        (testing "literals, subtraction, coefficients, conjunctions and schema
                  bounds all reach a kernel-verified proof"
          (is (= (zipmap holds (repeat :proven)) (status holds))
              (pr-str (update-vals (select-keys (:proofs result) holds)
                                   (juxt :status :error)))))
        (testing "a law false for some admitted value is REFUSED, never proven
                  (the kernel refused the proof, so
                  the obligation is :rejected :kernel-refused and keeps the
                  prover's own message as :error)"
          (is (= (zipmap fails (repeat :rejected)) (status fails)))
          (is (every? #(= :kernel-refused (get-in result [:proofs % :reason])) fails))
          (is (every? #(string? (get-in result [:proofs % :error])) fails)
              "the prover's refusal text stays on the result"))
        (testing "a true law the kernel cannot close is a refusal, never a proof.
                  When one of these starts to prove, the gap has closed upstream
                  and this list should shrink."
          (is (= (zipmap open (repeat :rejected)) (status open))))
        (is (= (sort holds) (get-in result [:report :assurance :proven])))))))

(deftest ^:kernel the-kernel-does-not-stamp-a-bare-false-assertion
  (if-let [ports (live-ports (temp-store))]
    (let [run (str "false-literal-" (System/nanoTime))
          bare (keyword run "bare")
          wrapped (keyword run "wrapped")
          law {:kind :invariant :targets #{:ansatz}}
          artifact (domain/compile-domain
                    {:domain/id (keyword run "v1")
                     :laws {bare (assoc law :assert false)
                            wrapped (assoc law :assert [:literal false])}})
          proved (proof/prove! artifact (guarded (proof/ansatz-backend ports)))]
      (is (false? (:expression (get (proof/obligations artifact) bare))))
      (doseq [id [bare wrapped]]
        (is (= [:rejected :kernel-refused]
               ((juxt :status :reason) (get-in proved [:proofs id])))))
      (is (empty? (get-in proved [:report :assurance :proven])))
      (is (empty? (proof/certificate-index proved))))
    (kernel/skip! "the bare false assertion was not checked by the live kernel")))

(deftest ^:kernel a-constant-past-long-is-proven-exactly-and-reverified
  ;; `[+ Long/MAX_VALUE 1]` folds to 2^63. A lowering that emitted the digits
  ;; without the reader's suffix, or one that wrapped to a `Long`, would state a
  ;; different number here and these proofs would not close: every law below is
  ;; true only because the constant is read exactly. The last one is false, so a
  ;; passing proof is not vacuous. The same turned-up fact pins the whole
  ;; prove -> store -> re-verify path, whose artifact carries the constant.
  (let [store (temp-store)
        ports (live-ports store)]
    (if-not ports
      (println "SKIP: the Ansatz kernel is not on the classpath;"
               "the BigInt constants were not measured")
      (let [run (str "big" (System/nanoTime))
            id #(keyword run %)
            two63 9223372036854775808N
            law (fn [params expression] {:kind :invariant
                                         :params params
                                         :assert expression
                                         :targets #{:ansatz}})
            holds {(id "folded-constant")
                   (law {:x (id "n")} [:= [:+ Long/MAX_VALUE 1] two63])
                   (id "doubled-constant")
                   (law {:x (id "n")} [:= [:* two63 2] 18446744073709551616N])
                   (id "subtracted-back")
                   (law {:x (id "n")} [:= [:+ [:- two63 two63] 1] 1])
                   (id "added-then-compared")
                   (law {:x (id "n")} [:implies [:> [:var :x] 0]
                                       [:> [:+ [:var :x] two63] two63]])
                   (id "membership")
                   (law {:x (id "n")} [:implies [:= [:var :x] two63]
                                       [:in [:var :x] #{two63}]] )
                   (id "huge-product")
                   (law {:x (id "n")}
                        [:> [:* Long/MAX_VALUE Long/MAX_VALUE] 0])}
            fails {(id "wrapped-would-hold") (law {:x (id "n")} [:= two63 Long/MAX_VALUE])}
            spec {:domain/id (id "v1")
                  :types {(id "n") :int}
                  :operations {}
                  :laws (merge holds fails)
                  :machines {}}
            artifact (domain/compile-domain spec)
            backend (guarded (proof/ansatz-backend ports))
            result (proof/prove! artifact backend)
            status (fn [ids] (zipmap ids (map #(get-in result [:proofs % :status]) ids)))]
        (testing "every law that holds only for the exact constant is proven"
          (is (= (zipmap (keys holds) (repeat :proven)) (status (keys holds)))
              (pr-str (update-vals (select-keys (:proofs result) (keys holds))
                                   (juxt :status :error)))))
        (testing "a law that only holds if the constant is NOT 2^63 is refused"
          (is (= :rejected (get-in result [:proofs (id "wrapped-would-hold") :status])))
          (is (= :kernel-refused
                 (get-in result [:proofs (id "wrapped-would-hold") :reason]))))
        (testing "the stored artifacts re-verify, so the constant survived CBOR"
          (let [index (proof/certificate-index result)]
            (is (= (sort (keys holds)) (sort (keys index))))
            (is (every? #(= :valid %)
                        (vals (proof/reverify artifact backend index))))))))))

(deftest ^:kernel a-lowered-law-is-proven-stored-and-reverified-by-the-kernel
  (let [store (temp-store)
        ports (live-ports store)]
    (if-not ports
      (kernel/skip! "the live proof backend was not measured")
      (let [{:keys [true-law false-law domain]} (spec (System/nanoTime))
            artifact (domain/compile-domain domain)
            backend (guarded (proof/ansatz-backend ports))
            result (proof/prove! artifact backend)
            certificate (get-in result [:proofs true-law :certificate])
            stored ^File ((:artifact-file ports) (:artifact certificate))]
        (testing "the kernel accepts the true law, and only that one is proven"
          (is (= :proven (get-in result [:proofs true-law :status]))
              (pr-str (get-in result [:proofs true-law])))
          (is (true? (get-in result [:proofs true-law :verified?])))
          (is (= [true-law] (get-in result [:report :assurance :proven]))))
        (testing "the certificate names a stored artifact by the hash of its bytes"
          (is (str/starts-with? (str (:artifact certificate)) "sha256:"))
          (is (.isFile stored))
          (is (= :ansatz (:prover certificate)))
          (is (= true-law (:law-id certificate))))
        (testing "the kernel refuses the false law, which stores nothing.
                  A refused proof is :rejected
                  :kernel-refused, and the prover's message stays on the result
                  as a top-level :error"
          (is (= :rejected (get-in result [:proofs false-law :status])))
          (is (= :kernel-refused (get-in result [:proofs false-law :reason])))
          (is (string? (get-in result [:proofs false-law :error])))
          (is (= 1 (count (.listFiles store)))))
        (let [index (proof/certificate-index result)]
          (testing "only the proven law is indexed, and the index re-verifies"
            (is (= [true-law] (keys index)))
            (is (= {true-law :valid} (proof/reverify artifact backend index))))
          (testing "the same artifact cited for another statement is refused, named"
            (let [other (update certificate :prop (fn [p] (list '=> '(= Int 0 0) p)))]
              (is (= (:artifact certificate) (:artifact other)))
              (is (= :artifact-statement-mismatch ((:verify backend) other)))
              (testing "binders dropped leave a statement the kernel cannot read"
                (is (= :artifact-statement-unreadable
                       ((:verify backend) (assoc certificate :params '[]))))))
            (is (= :artifact-missing
                   ((:verify backend) (assoc certificate :artifact
                                             (str "sha256:" (apply str (repeat 64 "0"))))))))
          (testing "a changed artifact no longer matches its address"
            (is (= :artifact-hash-mismatch
                   (do (spit stored "x" :append true)
                       ((:verify backend) certificate)))))
          (testing "a changed artifact is invalid in the index"
            (spit stored "x" :append true)
            (is (= {true-law :invalid} (proof/reverify artifact backend index))))
          (testing "a missing artifact verifies nothing"
            (is (.delete stored))
            (is (= {true-law :invalid} (proof/reverify artifact backend index)))))))))

(defn- forge!
  "Write `decls` into `store` as one declaration envelope under its content
   address, the way an honest artifact is stored; the address."
  [^File store decls]
  (let [write-decls! (adapter 'hive-ansatz.ports/write-decls!)
        codec ((adapter 'hive-ansatz.adapters.ansatz/cbor-codec))
        address-of (adapter 'hive-ansatz.lift/content-address)
        file-of (adapter 'hive-ansatz.lift/artifact-file)
        tmp (File/createTempFile "forged-" ".tmp" store)]
    (write-decls! codec (.getPath tmp) decls)
    (let [address (address-of (file-bytes tmp))]
      (.renameTo tmp (io/file store (file-of address)))
      address)))

(deftest ^:kernel a-forged-artifact-is-refused-and-installs-nothing
  ;; The law is FALSE (x = y
  ;; refutes it), so any :proven below would be a proof of a falsehood.
  (let [store (temp-store)
        ports (live-ports store)]
    (if-not ports
      (kernel/skip! "the forged artifacts were not measured")
      (let [mk-axiom (adapter 'ansatz.kernel.env/mk-axiom)
            mk-thm (adapter 'ansatz.kernel.env/mk-thm)
            const #((adapter 'ansatz.kernel.expr/const')
                    ((adapter 'ansatz.kernel.name/from-string) %) [])
            name-of (adapter 'ansatz.kernel.name/from-string)
            env ((adapter 'hive-ansatz.adapters.ansatz/live-env))
            present? #((adapter 'hive-ansatz.ports/present?) env %)
            {:keys [true-law domain]} (spec (System/nanoTime))
            backend (guarded (proof/ansatz-backend ports))
            honest (get-in (proof/prove! (domain/compile-domain domain) backend)
                           [:proofs true-law :certificate])
            params '[x :- Int y :- Int]
            prop '(< Int x y)
            stated (:type-ansatz ((adapter 'ansatz.core/elab-signature)
                                  ((adapter 'ansatz.core/env))
                                  ((adapter 'ansatz.core/parse-params) params) prop))
            run (str "forged" (System/nanoTime))
            certificate (fn [theorem decls]
                          {:status :proven :prover :ansatz :theorem (symbol theorem)
                           :params params :prop prop
                           :artifact (forge! store decls)})
            thm (fn [theorem proof] (mk-thm (name-of theorem) [] stated proof))]
        (testing "the honest artifact still re-verifies"
          (is (true? ((:verify backend) honest))))
        (testing "an axiom of the statement's type shipped beside the theorem"
          (let [axiom (str run "_axiom")
                theorem (str run "_beside")]
            (is (= :artifact-extra-declarations
                   ((:verify backend)
                    (certificate theorem [(mk-axiom (name-of axiom) [] stated)
                                          (thm theorem (const axiom))]))))
            (is (not (present? axiom)) "the refused artifact declared nothing")
            (is (not (present? theorem)))))
        (testing "a theorem resting on an axiom already in the environment"
          (let [axiom (str run "_resident")
                theorem (str run "_on_resident")]
            ((adapter 'hive-ansatz.ports/add-decl!) env (mk-axiom (name-of axiom) [] stated))
            (is (= :artifact-axiom-not-allowed
                   ((:verify backend) (certificate theorem [(thm theorem (const axiom))]))))
            (is (not (present? theorem)))))
        (testing "a theorem the kernel refuses is not left behind for another to cite"
          (let [bogus (str run "_bogus")
                citing (str run "_citing")]
            (is (= :artifact-theorem-unverified
                   ((:verify backend) (certificate bogus [(thm bogus (const "Nat.zero"))]))))
            (is (not (present? bogus)))
            (is (= :artifact-theorem-unverified
                   ((:verify backend) (certificate citing [(thm citing (const bogus))]))))))))))

(deftest ^:kernel the-rules-certificate-with-its-definitions-passes-and-an-extra-axiom-does-not
  ;; Hive-ansatz's rules certificate carries 66
  ;; declarations (definitions such as Valid, inductives Exec and Stmt with
  ;; their constructors and recursors, lemmas, the 8 soundness theorems) and
  ;; no axiom. Its statements name its own definitions, so it is imported
  ;; first, as the CbC pilot does.
  (let [store (temp-store)
        r (io/resource "hive_ansatz/cbc/rules_soundness.cbor")
        statements (some-> (adapter 'hive-ansatz.cbc.soundness/statements) deref)
        ports (live-ports store)]
    (if-not (and r statements ports)
      (kernel/skip! "(hive-ansatz 0.1.7 carries the rules certificate)"
                    "the rules certificate was not measured")
      (let [bytes (with-open [in (io/input-stream r)] (.readAllBytes in))
            fns (assoc (#'tools/resolve-ports @#'tools/ansatz-symbols)
                       :type-of (fn [decl] (.type decl)))
            env ((:live-env fns))
            codec ((:cbor-codec fns))
            fns (assoc fns :statement-of
                       (fn [params prop]
                         ((:present? fns) env "Nat")
                         (:type-ansatz ((:elab-signature fns) ((:kernel-env fns))
                                        ((:parse-params fns) params) prop))))
            k {:fns fns :env env :codec codec :store store}
            honest ((:address-of fns) bytes)
            _ (io/copy bytes (io/file store ((:file-of fns) honest)))
            decls (:decls ((:read-decls fns) codec (.getPath (io/file store ((:file-of fns) honest)))))
            ;; hive-ansatz 0.1.7 import! verifies before it installs, all or
            ;; nothing; a decl already resident, record for record, lands in
            ;; :skipped (an earlier run in this JVM), a new one in :added.
            imported ((adapter 'hive-ansatz.persistence/import!) env env codec (.getPath (io/file store ((:file-of fns) honest))))
            theorems (map #(symbol (str "hs-cbc-" (name %) "-sound"))
                          [:skip :assign :seq :case :loop :call :weaken :strengthen])
            rule-of #(keyword (second (re-find #"^hs-cbc-(.+)-sound$" (str %))))
            verdict (fn [address theorem]
                      (let [{:keys [paramv prop]} (get statements (rule-of theorem))]
                        (tools/artifact-verdict k address theorem paramv prop)))
            axioms-of (:axioms-of (tools/with-axiom-ports fns env))]
        (testing "import! (0.1.7) verified every declaration before installing any"
          (is (true? (:installed imported)) (pr-str (:refused imported)))
          (is (= {} (:refused imported)))
          (is (true? (:all-verified imported)))
          (is (every? true? (vals (:results imported))))
          (is (= (set (map #(str (.name %)) decls))
                 (set (concat (:added imported) (:skipped imported))))
              "every declaration is either added now or already resident"))
        (testing "the certificate's shape: 66 declarations, none an axiom"
          (is (= 66 (count decls)))
          (is (not-any? tools/trusted-unchecked? decls))
          (is (some #(.isInduct %) decls))
          (is (some #(.isDef %) decls)))
        (testing "every soundness theorem passes, its axiom closure inside the allowlist"
          (doseq [t theorems]
            (is (true? (verdict honest t)) (str t))
            (let [{:keys [verified? axioms]} (axioms-of decls (str t))]
              (is (true? verified?) (str t))
              (is (every? tools/allowed-axioms axioms) (str t axioms)))))
        (testing "the same certificate with one axiom added is refused and installs nothing"
          (let [axiom (str "rules_forged_axiom" (System/nanoTime))
                stated (.type (first (filter #(= "hs-cbc-assign-sound" (str (.name %))) decls)))
                forged (forge! store (conj decls ((adapter 'ansatz.kernel.env/mk-axiom)
                                                  ((adapter 'ansatz.kernel.name/from-string) axiom)
                                                  [] stated)))]
            (doseq [t theorems]
              (is (= :artifact-extra-declarations (verdict forged t)) (str t)))
            (is (not ((:present? fns) env axiom)))))))))

(deftest ^:kernel a-carried-declaration-neither-squats-a-resident-name-nor-rests-on-a-foreign-axiom
  ;; BLOCKER 1: a declaration under a resident
  ;; name was skipped without being compared, so the theorem was checked
  ;; against the resident meaning, not the stored bytes. BLOCKER 2: only the
  ;; named theorem's axiom closure was walked, yet import! installs every
  ;; declaration the artifact carries.
  (let [store (temp-store)
        ports (live-ports store)]
    (if-not ports
      (kernel/skip! "resident-name squatting and carried axioms were not measured")
      (let [expr (fn [sym] (adapter (symbol "ansatz.kernel.expr" sym)))
            name-of (adapter 'ansatz.kernel.name/from-string)
            zero @(adapter 'ansatz.kernel.level/zero)
            one ((adapter 'ansatz.kernel.level/succ) zero)
            const (fn [n & levels] ((expr "const'") (name-of n) (vec levels)))
            int (const "Int")
            over-x (fn [body] ((expr "lam") (name-of "x") int body :default))
            mk-def (fn [n type value] ((adapter 'ansatz.kernel.env/mk-def) (name-of n) [] type value))
            mk-thm (fn [n type value] ((adapter 'ansatz.kernel.env/mk-thm) (name-of n) [] type value))
            env ((adapter 'hive-ansatz.adapters.ansatz/live-env))
            present? #((adapter 'hive-ansatz.ports/present?) env %)
            _ (present? "Nat")
            stated (fn [params prop]
                     (:type-ansatz ((adapter 'ansatz.core/elab-signature)
                                    ((adapter 'ansatz.core/env))
                                    ((adapter 'ansatz.core/parse-params) params) prop)))
            resident-value #(.value ((adapter 'ansatz.kernel.env/lookup)
                                     ((adapter 'ansatz.core/env)) (name-of %)))
            backend (guarded (proof/ansatz-backend ports))
            verify (fn [theorem params prop decls]
                     ((:verify backend) {:status :proven :prover :ansatz :theorem (symbol theorem)
                                         :params params :prop prop
                                         :artifact (forge! store decls)}))
            run (str "squat" (System/nanoTime))
            xs '[x :- Int]
            refl-prop '(= Int x x)
            refl (over-x ((expr "app*") (const "Eq.refl" one) int ((expr "bvar") 0)))
            intro (over-x (const "True.intro"))
            predicate ((expr "forall'") (name-of "x") int ((expr "sort'") zero) :default)
            always (over-x (const "True"))
            never (over-x ((expr "app*") (const "LT.lt" zero) int (const "Int.instLTInt")
                           ((expr "bvar") 0) ((expr "bvar") 0)))
            sound (str run "_Sound")]
        (testing "X, an honest theorem with a side definition, passes and installs it"
          (let [x (str run "_X")]
            (is (true? (verify x xs refl-prop [(mk-def sound predicate always)
                                              (mk-thm x (stated xs refl-prop) refl)])))
            (is (present? sound))
            (is (= always (resident-value sound)))))
        (testing "the same definition, identical to the resident one, may ride along again"
          (let [x2 (str run "_X2")]
            (is (true? (verify x2 xs refl-prop [(mk-def sound predicate always)
                                               (mk-thm x2 (stated xs refl-prop) refl)])))))
        (testing "Y redefines the resident Sound as x < x and is refused, named"
          (let [y (str run "_Y")
                prop (list (symbol sound) 'x)]
            (is (= :artifact-redeclares-resident
                   (verify y xs prop [(mk-def sound predicate never)
                                      (mk-thm y (stated xs prop) intro)])))
            (is (not (present? y)) "the refused artifact installed nothing")
            (is (= always (resident-value sound)) "the resident Sound is unchanged")))
        (testing "B redefines a resident Valid := True as False and is refused, named"
          (let [valid (str run "_Valid")
                t (str run "_t")
                prop0 ((expr "sort'") zero)]
            ((adapter 'hive-ansatz.ports/add-decl!) env (mk-def valid prop0 (const "True")))
            (is (= :artifact-redeclares-resident
                   (verify t xs (symbol valid) [(mk-def valid prop0 (const "False"))
                                                (mk-thm t (stated xs (symbol valid)) intro)])))
            (is (not (present? t)))
            (is (= (const "True") (resident-value valid)))))
        (testing "a carried lemma proven by sorryAx, beside an honest theorem that does
                  not cite it, is refused and installs nothing"
          (let [side (str run "_side_sorry")
                main (str run "_main")
                false-claim (stated '[x :- Int y :- Int] '(< Int x y))]
            (is (= :artifact-axiom-not-allowed
                   (verify main xs refl-prop
                           [(mk-thm side false-claim
                                    ((expr "app*") (const "sorryAx" zero) false-claim
                                     (const "Bool.false")))
                            (mk-thm main (stated xs refl-prop) refl)])))
            (is (not (present? side)))
            (is (not (present? main)))))))))

(deftest ^:kernel a-name-that-does-not-round-trip-neither-hides-an-axiom-nor-is-installed
  ;; A kernel Name is not determined by its
  ;; printed form: (mkStr anonymous "R.evil") prints as "R.evil" but is not
  ;; (from-string "R.evil"), and neither is (mkStr R "1") or a numeric
  ;; component on top of a one-component dotted Name. A closure walk that
  ;; goes Name -> string -> Name looks such a decl up, finds nothing, and
  ;; never reads its refs: a sorryAx proof of a false theorem was accepted.
  ;; Each case runs under every such name and must be refused with nothing
  ;; installed. A partial definition is refused the way an unsafe one is.
  (let [store (temp-store)
        ports (live-ports store)]
    (if-not ports
      (kernel/skip! "non-canonical names were not measured")
      (let [expr (fn [sym] (adapter (symbol "ansatz.kernel.expr" sym)))
            name-of (adapter 'ansatz.kernel.name/from-string)
            mk-str (adapter 'ansatz.kernel.name/mk-str)
            mk-num (adapter 'ansatz.kernel.name/mk-num)
            anonymous ((adapter 'ansatz.kernel.name/anonymous))
            kenv (fn [sym] (adapter (symbol "ansatz.kernel.env" sym)))
            core-env (adapter 'ansatz.core/env)
            zero @(adapter 'ansatz.kernel.level/zero)
            one ((adapter 'ansatz.kernel.level/succ) zero)
            const (fn [n & levels] ((expr "const'") (if (string? n) (name-of n) n) (vec levels)))
            int (const "Int")
            prop0 ((expr "sort'") zero)
            live ((adapter 'hive-ansatz.adapters.ansatz/live-env))
            _ ((adapter 'hive-ansatz.ports/present?) live "Nat")
            size #(count (.allConstants (core-env)))
            resident? #(some? ((kenv "lookup") (core-env) %))
            stated (fn [params prop]
                     (:type-ansatz ((adapter 'ansatz.core/elab-signature) (core-env)
                                    ((adapter 'ansatz.core/parse-params) params) prop)))
            sorry (fn [type] ((expr "app*") (const "sorryAx" zero) type (const "Bool.false")))
            backend (guarded (proof/ansatz-backend ports))
            certificate (fn [theorem params prop decls]
                          {:status :proven :prover :ansatz :theorem (symbol (str theorem))
                           :params params :prop prop :artifact (forge! store decls)})
            xys '[x :- Int y :- Int]
            below '(< Int x y)
            false-claim (stated xys below)
            xs '[x :- Int]
            refl-prop '(= Int x x)
            refl ((expr "lam") (name-of "x") int
                  ((expr "app*") (const "Eq.refl" one) int ((expr "bvar") 0)) :default)
            mk-thm (fn [n type value] ((kenv "mk-thm") n [] type value))
            run (str "noncanon" (System/nanoTime))
            names (fn [base]
                    {:dotted (mk-str anonymous (str run "." base))
                     :digit (mk-str (name-of (str run "_" base)) "1")
                     :numeric-on-dotted (mk-num (mk-str anonymous (str run "." base "_n")) 1)})
            refused #{:artifact-axiom-not-allowed :artifact-name-not-canonical}
            ;; The kernel's :axioms-of port, read on its own: the walk by Name
            ;; must reach sorryAx even with the name check of artifact-verdict
            ;; set aside.
            axioms-of (:axioms-of (tools/with-axiom-ports
                                    (#'tools/resolve-ports @#'tools/ansatz-symbols) live))
            closure (fn [decls theorem]
                      (let [{:keys [verified? axioms]} (axioms-of decls (str theorem))]
                        (when verified? axioms)))
            refuses! (fn [label verdict-of _decls installed]
                       (let [before (size)
                             verdict (verdict-of)]
                         (is (contains? refused verdict) (str label " " verdict))
                         (is (= before (size)) (str label ": the refused artifact installed nothing"))
                         (doseq [n installed]
                           (is (not (resident? n)) (str label " " n)))))]
        (testing "the names under test print like a hierarchical name but do not round-trip"
          (doseq [[k n] (names "probe")]
            (is (not= n (name-of (str n))) (str k))))
        (testing "(1) a false theorem proven by sorryAx"
          (doseq [[k t] (names "evil")]
            (let [decls [(mk-thm t false-claim (sorry false-claim))]]
              (refuses! (str "(1) " k)
                        #((:verify-artifact ports) (forge! store decls) (symbol (str t)) xys below)
                        decls [t])
              (testing "the walk by Name reaches sorryAx even with the name check aside"
                (is (contains? (closure decls (str t)) "sorryAx") (str k))))))
        (testing "(2) a sorry side lemma beside an honest main"
          (doseq [[k side] (names "side_sorry")]
            (let [main (name-of (str run "_main_" (name k)))
                  decls [(mk-thm side false-claim (sorry false-claim))
                         (mk-thm main (stated xs refl-prop) refl)]]
              (refuses! (str "(2) " k)
                        #((:verify backend) (certificate main xs refl-prop decls))
                        decls [side main])
              (is (contains? (closure decls (str main)) "sorryAx") (str k)))))
        (testing "(3) an inductive block whose constructor field rests on sorryAx"
          (doseq [[k d] (names "D")]
            (let [ctor (mk-str d "mk")
                  decl ((kenv "mk-inductive-decl") [] 0 false
                        [[d ((expr "sort'") one)
                          [[ctor ((expr "forall'") (name-of "h")
                                  ((expr "app*") (const "sorryAx" one) prop0 (const "Bool.false"))
                                  (const d) :default)]]]])
                  block ((kenv "inductive-decl-constants")
                         ((kenv "add-inductive") (core-env) decl) decl)
                  main (name-of (str run "_honest_" (name k)))
                  decls (conj (vec block) (mk-thm main (stated xs refl-prop) refl))]
              (is (= 3 (count block)) (str k))
              (refuses! (str "(3) " k)
                        #((:verify backend) (certificate main xs refl-prop decls))
                        decls (conj (mapv #(.name %) block) main))
              (is (contains? (closure decls (str main)) "sorryAx") (str k)))))
        (testing "(4) end to end: proof/ansatz-backend :verify on a :proven certificate
                  of a false law"
          (doseq [[k t] (names "all_below")]
            (let [decls [(mk-thm t false-claim (sorry false-claim))]]
              (refuses! (str "(4) " k)
                        #((:verify backend) (certificate t xys below decls))
                        decls [t]))))
        (testing "a partial definition loop : False := loop beside an honest theorem"
          (let [loop-name (name-of (str run "_loop"))
                loop ((kenv "mk-def") loop-name [] (const "False") (const loop-name)
                      :safety :partial)
                main (name-of (str run "_beside_loop"))
                decls [loop (mk-thm main (stated xs refl-prop) refl)]
                before (size)]
            (is (tools/trusted-unchecked? loop))
            (is (= :artifact-extra-declarations
                   ((:verify backend) (certificate main xs refl-prop decls))))
            (is (= before (size)))
            (is (not (resident? loop-name)))
            (is (not (resident? main)))))
        (testing "a hierarchical name still round-trips and an honest artifact still passes"
          (let [main (name-of (str run "_still_honest"))]
            (is (true? ((:verify backend)
                        (certificate main xs refl-prop
                                     [(mk-thm main (stated xs refl-prop) refl)]))))
            (is (resident? main))))))))

(deftest ^:kernel a-declaration-named-like-an-inductive-is-refused-and-a-refusal-installs-nothing
  ;; PLANT: `thm D : False := True.intro`
  ;; beside an inductive block D / D.mk / D.rec was keyed into the block's
  ;; admission unit (both keyed #{D}), so the kernel never checked it; the
  ;; verdict was refused, but import! had already installed it. EXPLOIT: a
  ;; later artifact proved forall x y : Int, x < y from D and got TRUE.
  ;; Every placement of the impostor (before, inside, after the block), as a
  ;; theorem or a definition, under a flat and a hierarchical name, must be
  ;; refused with the live Env unchanged and nothing resident, and the
  ;; exploit must then be refused too.
  (let [store (temp-store)
        ports (live-ports store)]
    (if-not ports
      (kernel/skip! "same-name impostors were not measured")
      (let [expr (fn [sym] (adapter (symbol "ansatz.kernel.expr" sym)))
            kenv (fn [sym] (adapter (symbol "ansatz.kernel.env" sym)))
            name-of (adapter 'ansatz.kernel.name/from-string)
            mk-str (adapter 'ansatz.kernel.name/mk-str)
            core-env (adapter 'ansatz.core/env)
            zero @(adapter 'ansatz.kernel.level/zero)
            one ((adapter 'ansatz.kernel.level/succ) zero)
            const (fn [n & levels] ((expr "const'") (if (string? n) (name-of n) n) (vec levels)))
            int (const "Int")
            prop0 ((expr "sort'") zero)
            _ (env-size)
            mk-thm-of (fn [n type value] ((kenv "mk-thm") n [] type value))
            resident? #(some? ((kenv "lookup") (core-env) %))
            stated (fn [params prop]
                     (:type-ansatz ((adapter 'ansatz.core/elab-signature) (core-env)
                                    ((adapter 'ansatz.core/parse-params) params) prop)))
            backend (guarded (proof/ansatz-backend ports))
            certificate (fn [theorem params prop decls]
                          {:status :proven :prover :ansatz :theorem (symbol (str theorem))
                           :params params :prop prop :artifact (forge! store decls)})
            xs '[x :- Int]
            refl-prop '(= Int x x)
            refl ((expr "lam") (name-of "x") int
                  ((expr "app*") (const "Eq.refl" one) int ((expr "bvar") 0)) :default)
            xys '[x :- Int y :- Int]
            below '(< Int x y)
            false-claim (stated xys below)
            ;; inductive D : Prop | mk : D, built in a scratch Env
            block-of (fn [d]
                       (let [decl ((kenv "mk-inductive-decl") [] 0 false
                                   [[d prop0 [[(mk-str d "mk") (const d)]]]])]
                         (vec ((kenv "inductive-decl-constants")
                               ((kenv "add-inductive") (core-env) decl) decl))))
            impostors {:thm (fn [d] ((kenv "mk-thm") d [] (const "False") (const "True.intro")))
                       :def (fn [d] ((kenv "mk-def") d [] (const "False") (const "True.intro")))}
            placements {:bad-first (fn [[ind ctor rec] bad] [bad ind ctor rec])
                        :bad-mid (fn [[ind ctor rec] bad] [ind bad ctor rec])
                        :bad-last (fn [[ind ctor rec] bad] [ind ctor rec bad])}
            ;; fun x y => False.elim.{0} (x < y) D
            exploit-proof (fn [d]
                            ((expr "lam") (name-of "x") int
                             ((expr "lam") (name-of "y") int
                              ((expr "app*") (const "False.elim" zero)
                               ((expr "app*") (const "LT.lt" zero) int (const "Int.instLTInt")
                                ((expr "bvar") 1) ((expr "bvar") 0))
                               (const d))
                              :default)
                             :default))
            run (str "dupname" (System/nanoTime))
            spellings {:flat #(name-of (str run "_" %))
                       :hierarchical #(name-of (str run ".Ns." %))}]
        (doseq [[spelling spell] spellings
                [kind impostor] impostors
                [placement place] placements]
          (let [label (str spelling " " kind " " placement)
                tag (str "D_" (name spelling) "_" (name kind) "_" (name placement))
                d (spell tag)
                block (block-of d)
                main (spell (str tag "_main"))
                plant (conj (place block (impostor d)) (mk-thm-of main (stated xs refl-prop) refl))
                all-below (spell (str tag "_all_below"))]
            (testing (str "PLANT " label)
              (is (= (name-of (str d)) d) (str label ": the name is canonical"))
              (is (= :artifact-duplicate-declaration
                     ((:verify backend) (certificate main xs refl-prop plant)))
                  label)
              (doseq [n (conj (mapv #(.name %) block) main)]
                (is (not (resident? n)) (str label ": " n " is not resident"))))
            (testing (str "EXPLOIT " label ": a later artifact citing D")
              (is (= :artifact-theorem-unverified
                     ((:verify backend)
                      (certificate all-below xys below
                                   [(mk-thm-of all-below false-claim (exploit-proof d))])))
                  label)
              (is (not (resident? all-below)) label))))
        (testing "the block alone beside an honest theorem still passes and is installed"
          (let [d (name-of (str run "_honest_D"))
                block (block-of d)
                main (name-of (str run "_honest_D_main"))
                before (env-size)]
            (is (true? ((:verify backend)
                        (certificate main xs refl-prop
                                     (conj block (mk-thm-of main (stated xs refl-prop) refl))))))
            (is (= (+ before 4) (env-size)))
            (is (every? resident? (conj (mapv #(.name %) block) main)))))
        (testing "a recursive inductive with every auxiliary the kernel generates for it
                  (L.brecOn.eq is a universe-polymorphic theorem, which verifies?
                  never accepts) beside an honest theorem still passes"
          (let [cell @(adapter 'ansatz.core/ansatz-env)
                base (core-env)
                l (str run "_RecL")
                ;; define-inductive also installs into the live Env: build the
                ;; block from it, then put the live Env back as it was, so the
                ;; artifact's declarations reach the verdict as new ones
                defined (try ((adapter 'ansatz.inductive/define-inductive) base l '[]
                              [['nil []] ['cons ['h 'Nat 't (symbol l)]]] :in 'Type)
                             (finally (reset! cell base)))
                carried (vec (remove #((kenv "lookup") base (.name %)) (.allConstants defined)))
                main (name-of (str run "_RecL_main"))
                before (env-size)]
            (is (some #(and (.isThm %) (seq (.levelParams %))) carried)
                "the block carries a level-polymorphic theorem")
            (is (not-any? #(resident? (.name %)) carried) "none of it is resident yet")
            (is (true? ((:verify backend)
                        (certificate main xs refl-prop
                                     (conj carried (mk-thm-of main (stated xs refl-prop) refl))))))
            (is (= (+ before (count carried) 1) (env-size)))
            (is (resident? main))))))))

(deftest ^:kernel a-resident-level-polymorphic-theorem-is-rechecked-by-the-kernel
  ;; A main theorem already
  ;; resident, record for record, was not admitted again, and a
  ;; level-polymorphic one skipped `verifies?`: nothing re-checked it. A false
  ;; `J_poly_false.{u} : forall x y : Int, x < y := True.intro`, refused when
  ;; new, was installed by hive-ansatz 0.1.6 `import!` (it installs before it
  ;; verifies; 0.1.7 refuses it) or by `add-decl!`, and its artifact then
  ;; verified TRUE. The
  ;; main theorem must be re-checked whatever its residency and level params,
  ;; under a fresh probe Name absent from the Env, and its proof must not
  ;; reach its own Name (directly, or through a carried declaration).
  (let [store (temp-store)
        ports (live-ports store)]
    (if-not ports
      (kernel/skip! "resident level-polymorphic theorems were not measured")
      (let [expr (fn [sym] (adapter (symbol "ansatz.kernel.expr" sym)))
            kenv (fn [sym] (adapter (symbol "ansatz.kernel.env" sym)))
            name-of (adapter 'ansatz.kernel.name/from-string)
            core-env (adapter 'ansatz.core/env)
            zero @(adapter 'ansatz.kernel.level/zero)
            one ((adapter 'ansatz.kernel.level/succ) zero)
            u (name-of "u")
            at-u ((adapter 'ansatz.kernel.level/param) u)
            const (fn [n & levels] ((expr "const'") (if (string? n) (name-of n) n) (vec levels)))
            int (const "Int")
            live ((adapter 'hive-ansatz.adapters.ansatz/live-env))
            codec ((adapter 'hive-ansatz.adapters.ansatz/cbor-codec))
            import! (adapter 'hive-ansatz.persistence/import!)
            add-decl! (adapter 'hive-ansatz.ports/add-decl!)
            file-of (adapter 'hive-ansatz.lift/artifact-file)
            _ (env-size)
            lookup (kenv "lookup")
            resident? #(some? (lookup (core-env) %))
            stated (fn [params prop]
                     (:type-ansatz ((adapter 'ansatz.core/elab-signature) (core-env)
                                    ((adapter 'ansatz.core/parse-params) params) prop)))
            backend (guarded (proof/ansatz-backend ports))
            poly-thm (fn [n type value] ((kenv "mk-thm") n [u] type value))
            mono-thm (fn [n type value] ((kenv "mk-thm") n [] type value))
            certificate (fn [theorem params prop address]
                          {:status :proven :prover :ansatz :theorem (symbol (str theorem))
                           :params params :prop prop :artifact address})
            xys '[x :- Int y :- Int]
            below '(< Int x y)
            false-claim (stated xys below)
            xs '[x :- Int]
            refl-prop '(= Int x x)
            refl ((expr "lam") (name-of "x") int
                  ((expr "app*") (const "Eq.refl" one) int ((expr "bvar") 0)) :default)
            run (str "polyres" (System/nanoTime))
            axioms-of (:axioms-of (tools/with-axiom-ports
                                    (#'tools/resolve-ports @#'tools/ansatz-symbols) live))]
        (testing "J_poly_false is refused, and hive-ansatz 0.1.7 import! no longer plants it"
          ;; 0.1.6 import! installed J before verifying it (+1, :added [J]).
          ;; 0.1.7 verifies first: the snapshot is refused :kernel-refused,
          ;; :installed false, :added and :skipped both [], the Env unchanged.
          ;; The resident case is still covered by add-decl! (G, K, T/L) below.
          (let [j (name-of (str run "_J_poly_false"))
                address (forge! store [(poly-thm j false-claim (const "True.intro"))])
                cert (certificate j xys below address)]
            (is (= :artifact-theorem-unverified ((:verify backend) cert)) "new, it is refused")
            (is (not (resident? j)))
            (let [before (env-size)
                  report (import! live live codec (.getPath (io/file store (file-of address))))]
              (is (false? (:installed report)) (pr-str report))
              (is (= {(str j) :kernel-refused} (:refused report)) (pr-str report))
              (is (= [] (:added report)))
              (is (= [] (:skipped report)))
              (is (= {(str j) false} (:results report)))
              (is (= before (env-size)) "a refused import! leaves the live Env unchanged")
              (is (not (resident? j)) "import! did not install it"))
            (is (= :artifact-theorem-unverified ((:verify backend) cert))
                "after the refused import!, it is still refused")
            (add-decl! live (poly-thm j false-claim (const "True.intro")))
            (is (resident? j) "planted unchecked through add-decl!")
            (is (= :artifact-theorem-unverified ((:verify backend) cert))
                "resident, it is still refused")))
        (testing "the same false theorem planted with add-decl! is refused"
          (let [g (name-of (str run "_G_poly_false"))
                decl (poly-thm g false-claim (const "True.intro"))]
            (add-decl! live decl)
            (is (resident? g))
            (is (= :artifact-theorem-unverified
                   ((:verify backend) (certificate g xys below (forge! store [decl])))))))
        (testing "a resident poly theorem whose proof cites itself is refused"
          (let [k (name-of (str run "_K_self"))
                decl (poly-thm k false-claim (const k at-u))]
            (add-decl! live decl)
            (is (resident? k))
            (is (= :artifact-theorem-unverified
                   ((:verify backend) (certificate k xys below (forge! store [decl])))))))
        (testing "a resident poly theorem T := L with L := T carried beside it (a cycle
                  through the artifact) is refused, and so is L, and L is not installed"
          (let [t (name-of (str run "_T_cycle"))
                l (name-of (str run "_L_cycle"))
                t-decl (poly-thm t false-claim (const l))
                l-decl (mono-thm l false-claim (const t zero))]
            (add-decl! live t-decl)
            (is (resident? t))
            (is (= :artifact-theorem-unverified
                   ((:verify backend) (certificate t xys below (forge! store [l-decl t-decl])))))
            (is (= :artifact-theorem-unverified
                   ((:verify backend) (certificate l xys below (forge! store [l-decl t-decl])))))
            (is (not (resident? l)))))
        (testing "an honest poly main passes when new and again once resident"
          (let [p (name-of (str run "_P_poly_honest"))
                address (forge! store [(poly-thm p (stated xs refl-prop) refl)])
                before (env-size)]
            (is (true? ((:verify backend) (certificate p xs refl-prop address))))
            (is (= (inc before) (env-size)))
            (is (true? ((:verify backend) (certificate p xs refl-prop address))))
            (is (= (inc before) (env-size)))))
        (testing "a booted level-polymorphic stdlib theorem rechecks true"
          (doseq [n ["Eq.symm" "LawfulFunctor.id_map"]]
            (let [decl (lookup (core-env) (name-of n))]
              (is (and (.isThm decl) (seq (.levelParams decl))) n)
              (is (true? (:verified? (axioms-of [decl] n))) n))))
        (testing "the probe Name is fresh per call, and a probe Name already held fails closed"
          (let [probe-name (resolve 'hive-domain.tools/probe-name)
                main (name-of (str run "_Q_poly_honest"))
                decls [(poly-thm main (stated xs refl-prop) refl)]]
            (is (some? probe-name) "hive-domain.tools/probe-name exists")
            (when probe-name
              (let [a (probe-name name-of) b (probe-name name-of)]
                (is (not= a b))
                (is (not (resident? a)))
                (is (= a (name-of (str a))) "the probe Name is canonical"))
              (with-redefs-fn {probe-name (fn [_] (name-of "Nat.zero"))}
                #(is (false? (:verified? (axioms-of decls (str main))))
                     "a held probe Name is refused, not overwritten"))
              (is (true? (:verified? (axioms-of decls (str main))))
                  "with a fresh probe Name the same honest theorem passes"))))))))

(defn- machine-spec
  "A machine under ids unique to `run`: two integers trade one unit per move.
   `:conserved` (their sum is 3) is inductive. `:low` (the first is at most 2)
   holds at the initial state and is broken by the move out of `{:n 2 :m 1}`."
  [run]
  (let [id (fn [label] (keyword (str "tank" run) label))
        n [:get [:var :state] :n]
        m [:get [:var :state] :m]
        by [:get [:var :input] :by]]
    {:machine (id "machine")
     :conserved (id "conserved")
     :low (id "low")
     :move (id "move")
     :domain
     {:domain/id (id "v1")
      :types {(id "state") [:map {:closed true}
                            [:n [:int {:min 0 :max 3}]]
                            [:m [:int {:min 0 :max 3}]]]
              (id "input") [:map {:closed true} [:by [:int {:min 1 :max 1}]]]}
      :operations {}
      :laws {(id "conserved") {:kind :invariant
                               :params {:state (id "state")}
                               :assert [:= [:+ n m] 3]
                               :targets #{:ansatz}}
             (id "low") {:kind :invariant
                         :params {:state (id "state")}
                         :assert [:<= n 2]
                         :targets #{:ansatz}}}
      :machines {(id "machine")
                 {:state (id "state")
                  :initial {:n 0 :m 3}
                  :commands {}
                  :invariants [(id "conserved") (id "low")]
                  :liveness []
                  ;; every unit moved: m = 0 is the declared end
                  :terminal [:= m 0]
                  :transitions
                  {(id "move") {:id (id "move")
                                :state (id "state")
                                :input (id "input")
                                :input-domain [{:by 1}]
                                :guard [:> m 0]
                                :updates {:n [:+ n by] :m [:- m by]}}}}}}}))

(deftest ^:kernel the-kernel-proves-an-inductive-invariant-and-names-the-step-that-breaks-another
  (let [ports (live-ports (temp-store))]
    (if-not ports
      (kernel/skip! "the inductive obligations were not measured")
      (let [{:keys [machine conserved low move domain]} (machine-spec (System/nanoTime))
            artifact (domain/compile-domain domain)
            backend (guarded (proof/ansatz-backend ports))
            result (proof/prove! artifact backend)
            report (get-in result [:report :assurance :inductive machine])]
        (testing "the initial state and the step are both kernel-verified, but the
                  step assumes the invariant that is not inductive"
          (is (= {:status :open :obligations 2 :assumes-unproven [low]}
                 (get report conserved))
              (pr-str (get report conserved))))
        (testing "the kernel refuses the step of the invariant that is not
                  inductive, and the report names its transition and input"
          (is (= :open (get-in report [low :status])))
          (is (= [{:kind :inductive-step
                   :transition move
                   :input {:by 1}
                   :status :rejected
                   :reason :kernel-refused}]
                 (mapv #(dissoc % :law) (get-in report [low :failing])))))
        (testing "every proven obligation is stored and re-verifies from its artifact"
          (let [index (proof/certificate-index result)
                inductive (filter (comp :machine val) (:proofs result))
                proven (keep (fn [[id proof*]]
                               (when (= :proven (:status proof*)) id))
                             inductive)]
            (is (= 3 (count proven)))
            (is (every? #(= :valid %)
                        (vals (select-keys (proof/reverify artifact backend index)
                                           proven))))))))))

(deftest ^:kernel the-kernel-proves-an-enum-phase-invariant-and-names-the-step-that-breaks-another
  (let [ports (live-ports (temp-store))]
    (if-not ports
      (kernel/skip! "the enum encoding was not measured")
      (let [run (str "job" (System/nanoTime))
            id #(keyword run %)
            machine (id "machine")
            result (proof/prove! (domain/compile-domain (job-spec run))
                                 (guarded (proof/ansatz-backend ports)))
            report (get-in result [:report :assurance :inductive machine])]
        (testing "every obligation of an invariant over an enum phase is
                  kernel-verified, assuming the invariant that is not inductive"
          (is (= {:status :open :obligations 4 :assumes-unproven [(id "never-done")]}
                 (get report (id "idle-is-fresh")))
              (pr-str (get report (id "idle-is-fresh")))))
        (testing "the invariant that is not inductive is refused at the move that
                  breaks it, and only there"
          (is (= {:status :open
                  :obligations 4
                  :failing [{:kind :inductive-step
                             :transition (id "finish")
                             :input {:go true}
                             :status :rejected
                             :reason :kernel-refused}]}
                 (update (get report (id "never-done")) :failing
                         #(mapv (fn [f] (dissoc f :law)) %)))))
        (testing "the certificate states the encoding it was proven under"
          (is (= {[:state :phase] {:idle 0 :running 1 :done 2}}
                 (-> (proof/machine-obligations (domain/compile-domain (job-spec run)))
                     (get (inductive/obligation-id machine (id "idle-is-fresh")
                                                   ["step" (id "start") 1]))
                     hive-domain.lower.ansatz/lower
                     :encodings))))))))
