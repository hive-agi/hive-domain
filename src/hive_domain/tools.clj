(ns hive-domain.tools
  "The boundary to the external tools a proof run uses: the Ansatz kernel (through
   hive-ansatz), TLC and the guard-mutant checker.

   Every tool is a PORT, a plain function the pipeline calls. One small resolver
   per tool answers either that function or `(unavailable reason)`, so a tool
   that is not on the classpath is a value the evidence bundle records, never a
   silent pass."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [hive-domain.resource :as resource]
            [hive-domain.stage :as stage]
            [malli.core :as m]
            [hive-domain.version :as version])
  (:import [java.io File]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn unavailable
  "The value a resolver answers when its tool cannot be used, with the `reason`."
  [reason]
  {:status :unavailable :reason reason})

(defn unavailable?
  "True when `port` is an `unavailable` value rather than a callable port."
  [port]
  (and (map? port) (= :unavailable (:status port))))

(defn- absent-namespace?
  [t]
  (boolean (some #(instance? java.io.FileNotFoundException %)
                 (take-while some? (iterate ex-cause t)))))

(defn resolve-port
  "The var `sym` names, or nil when its namespace is not on the classpath."
  [sym]
  (try (requiring-resolve sym)
       (catch Throwable t
         (when-not (absent-namespace? t) (throw t)))))

(defn resolve-ports
  "`symbols` (key -> qualified symbol) resolved to key -> var, or nil when any
   one of them is absent."
  [symbols]
  (let [found (update-vals symbols resolve-port)]
    (when (every? some? (vals found)) found)))

;; -----------------------------------------------------------------------------
;; Versions
;; -----------------------------------------------------------------------------

(defn artifact-version
  "The version of the Maven artifact `group`/`artifact` on the classpath, or nil."
  [group artifact]
  (some-> (io/resource (str "META-INF/maven/" group "/" artifact "/pom.properties"))
          slurp
          (->> (re-find #"(?m)^version=(.*)$"))
          second
          str/trim
          not-empty))

(defn coordinate-of
  "The deps coordinate of the hive-domain that runs from the URL `source`, its
   jar or its `hive_domain/tools.clj`: `{:mvn/version v}` from the pom.properties
   of its own jar, `{:git/sha sha}` in the checkout tools.deps makes of a git
   dependency (`<gitlibs>/libs/<group>/<artifact>/<sha>/`), else `{:local/root
   dir}`. Nil for no source, or a jar without a version. Never read from another
   jar: a dependency can bring an older hive-domain onto the classpath."
  [^java.net.URL source]
  (case (some-> source .getProtocol)
    nil nil
    "jar" (when-let [found (version/jar-version source)]
            {:mvn/version found})
    "file" (let [root (nth (iterate #(.getParentFile ^File %) (io/file source)) 3)]
             (if-let [[_ sha] (re-find #"/libs/[^/]+/[^/]+/([0-9a-f]{40})(?:/|$)" (str root))]
               {:git/sha sha}
               {:local/root (str root)}))
    nil))

(defn hive-domain-coordinate
  "`coordinate-of` the hive-domain that is running."
  []
  (coordinate-of (version/running-code "hive_domain/tools.clj")))

(defn version-of
  "The version a bundle records for hive-domain at `coordinate`: the version of
   its jar, the sha of a git dependency, or \"RELEASE\" for a checkout, whose
   content no version names."
  [coordinate]
  (or (:mvn/version coordinate) (:git/sha coordinate) version/unpublished))

(defn hive-domain-version
  "The version of the hive-domain that is running (`version-of`)."
  []
  (version-of (hive-domain-coordinate)))

(defn tool-versions
  "Versions of the tools whose output a bundle records; nil where unknown."
  []
  {:hive-domain (hive-domain-version)
   :ansatz (artifact-version "org.replikativ" "ansatz")
   :hive-ansatz (artifact-version "io.github.hive-agi" "hive-ansatz")
   :tla-edn (artifact-version "io.github.hive-agi" "tla-edn")})

(def ^:private unknown-version-reason
  (str "no META-INF/maven/<group>/<artifact>/pom.properties on the classpath: "
       "a local-root or unpackaged dependency records no version"))

(defn version-gaps
  "The `versions` whose value is nil, as `{tool {:reason string}}`. A bundle
   states why a version is unknown instead of leaving a bare nil."
  [versions]
  (into (sorted-map)
        (keep (fn [[tool version]]
                (when (nil? version) [tool {:reason unknown-version-reason}])))
        versions))

;; -----------------------------------------------------------------------------
;; Ansatz kernel through hive-ansatz
;; -----------------------------------------------------------------------------

(def ^:private ansatz-symbols
  {:live-env 'hive-ansatz.adapters.ansatz/live-env
   :cbor-codec 'hive-ansatz.adapters.ansatz/cbor-codec
   :prove! 'hive-ansatz.ports/prove!
   :export! 'hive-ansatz.persistence/export!
   :read-decls 'hive-ansatz.ports/read-decls
   :decl-name 'hive-ansatz.ports/decl-name
   :present? 'hive-ansatz.ports/present?
   :address-of 'hive-ansatz.lift/content-address
   :file-of 'hive-ansatz.lift/artifact-file
   ;; The kernel elaborates a certificate's statement, so it is compared with
   ;; the stored theorem's type: hive-ansatz 0.1.6 exposes no type accessor.
   :kernel-env 'ansatz.core/env
   :elab-signature 'ansatz.core/elab-signature
   :parse-params 'ansatz.core/parse-params
   ;; An artifact is admitted into a copy of the kernel Env (the Env is
   ;; immutable) before anything is installed, so its axioms can be read.
   ;; An inductive block is admitted as one bundle the kernel regenerates.
   :check-constant 'ansatz.kernel.env/check-constant
   :check-inductive-bundle 'ansatz.kernel.env/check-inductive-bundle
   :mk-inductive-bundle 'ansatz.kernel.env/mk-inductive-bundle
   ;; The main theorem is re-checked as a copy under a fresh probe Name
   ;; (`rechecks?`), never through `verifies?`: that one checks under the
   ;; fixed Name __verifies_chk__, which an Env can already hold, and answers
   ;; false for every level-polymorphic constant.
   :mk-thm 'ansatz.kernel.env/mk-thm
   :lookup 'ansatz.kernel.env/lookup
   :name-of 'ansatz.kernel.name/from-string
   ;; Installation, after a TRUE verdict only: the admitted scratch Env is
   ;; swapped in for the live one it was admitted from (compare-and-set),
   ;; under the kernel's session lock, which its own rollbacks hold.
   :kernel-env-cell 'ansatz.core/ansatz-env
   :session-lock 'ansatz.state/session-lock
   ;; The constants an Expr mentions, as kernel Names (not strings: a Name
   ;; is not determined by its printed form), literals' types included.
   :expr-constants 'ansatz.export.writer/expr-constants})

(def allowed-axioms
  "The axioms a stored theorem may rest on: the ones the kernel's standard
   library proofs use. Any other axiom in a theorem's closure means the
   artifact proves its statement from an assumption, not from the kernel."
  #{"propext" "Quot.sound" "Classical.choice"})

(defn trusted-unchecked?
  "True when the kernel would take `decl` on trust instead of checking it: an
   axiom, a quotient primitive, or a declaration that is not safe (unsafe,
   or partial: `partial def loop : False := loop` is admitted without a
   termination check and puts an inhabitant of False under its name). An
   artifact may carry safe definitions, inductive types with their
   constructors and recursors, and theorems beside its theorem (a rules
   certificate defines the language it states its rules over), but never
   one of these."
  [decl]
  (boolean (or (.isAxiom decl) (.isQuot decl) (.isUnsafeDeclaration decl)
               (not (zero? (.safety decl))))))

(defn- file-bytes
  ^bytes [^File file]
  (java.nio.file.Files/readAllBytes (.toPath file)))

(defn- store-artifact!
  "Export `theorem`'s artifact into the kernel's store under its content address;
   the address, or nil when the file could not be placed. `kernel` is
   `{:fns :env :codec :store}`."
  [{:keys [fns env codec ^File store]} theorem]
  (let [{:keys [export! address-of file-of]} fns
        tmp (do (.mkdirs store) (File/createTempFile "proof-" ".tmp" store))]
    (export! env env codec (.getPath tmp) {:include #{(str theorem)}})
    (let [address (address-of (file-bytes tmp))]
      (when (.renameTo tmp (io/file store (file-of address)))
        address))))

(defn- block-member?
  "True when `decl` belongs to an inductive block: a type, constructor or
   recursor, the only decls the kernel admits through the bundle check."
  [decl]
  (boolean (or (.isInduct decl) (.isCtor decl) (.isRecursor decl))))

(defn- admission-units
  "`decls` grouped as the kernel admits them: an inductive block (its types,
   constructors and recursors) is one unit, every other decl a unit alone.
   Throws `::malformed` when two decls carry the same kernel Name (a theorem
   named like an inductive would otherwise share its block's key and ride in
   the bundle unchecked), or when a unit
   holding a block member holds anything that is not one."
  [decls]
  ;; keyed by kernel Names, never by their printed form
  (let [names (map #(.name %) decls)]
    (when-not (apply distinct? ::none names)
      (throw (ex-info "artifact declares one name twice"
                      {::malformed :duplicate-declaration
                       ::names (set (for [[n c] (frequencies names) :when (< 1 c)] (str n)))}))))
  (let [by-name (into {} (map (juxt #(.name %) identity)) decls)
        block (fn [decl]
                (cond
                  (or (.isInduct decl) (.isRecursor decl)) (set (.all decl))
                  (.isCtor decl) (some->> (get by-name (.inductName decl)) .all set)))
        units (vals (reduce (fn [units decl]
                              (update units (or (block decl) #{(.name decl)}) (fnil conj []) decl))
                            {} decls))]
    (doseq [unit units
            :when (and (some block-member? unit) (not-every? block-member? unit))]
      (throw (ex-info "an inductive block's unit holds a declaration that is not part of it"
                      {::malformed :mixed-unit ::names (set (map #(str (.name %)) unit))})))
    units))

(defn- canonical-name?
  "True when `decl`'s kernel Name is the one its printed form reads back to.
   A Name is not determined by its string: a one-component Name holding a
   dot (mkStr anonymous \"R.evil\"), a string component of digits (mkStr R
   \"1\") or a numeric component under either prints like a hierarchical
   name it is not equal to. Anything that keys a declaration by its string
   (certificates, `present?`, the loader's results) would then see another
   constant, or none."
  [name-of decl]
  (let [n (.name decl)]
    (= n (name-of (str n)))))

(defn- decl-constants
  "The kernel Names of every constant `decl` mentions: in its type and value,
   its constructors (an inductive), and its recursor rules (each rule's
   constructor and right-hand side). Names, not strings, so a constant is
   looked up as itself."
  [expr-constants decl]
  (let [out (java.util.HashSet.)]
    (some-> (.type decl) (expr-constants out))
    (some-> (.value decl) (expr-constants out))
    (doseq [c (.ctors decl)] (.add out c))
    (doseq [rule (.rules decl)]
      (some->> (.ctor rule) (.add out))
      (some-> (.rhs rule) (expr-constants out)))
    (set out)))

(defn declaration-record
  "Everything the kernel records for `decl`, as a comparable value: kind,
   name, level params, type, value, reducibility hints, safety, and for an
   inductive block every inductive, constructor and recursor field (rules
   included). Two decls with the same record mean the same thing to the
   kernel; the derived definitional height is left out."
  [decl]
  {:tag (.tag decl) :name (.name decl) :level-params (mapv str (.levelParams decl))
   :type (.type decl) :value (.value decl) :hints (.hints decl) :safety (.safety decl)
   :quot-kind (.quotKind decl) :num-params (.numParams decl) :num-indices (.numIndices decl)
   :ctors (vec (.ctors decl)) :all (vec (.all decl)) :num-nested (.numNested decl)
   :rec? (.isRec decl) :reflexive? (.isReflexive decl) :unsafe? (.isUnsafe decl)
   :induct-name (.inductName decl) :cidx (.cidx decl)
   :num-fields (.numFields decl) :num-motives (.numMotives decl) :num-minors (.numMinors decl)
   :rules (mapv (fn [rule] [(.ctor rule) (.nfields rule) (.rhs rule)]) (.rules decl))
   :k? (.isK decl)})

(defn- redeclared
  "The names in `unit` that `env` already holds under a different record."
  [lookup env unit]
  (set (keep (fn [decl]
               (when-let [resident (lookup env (.name decl))]
                 (when (not= (declaration-record decl) (declaration-record resident))
                   (str (.name decl)))))
             unit)))

(defn- admit-unit
  "`env` with `unit` admitted by the kernel: an inductive block through the
   bundle check (the kernel regenerates the block and requires every record
   to equal what it generated), any other decl through `check-constant`. A
   unit the environment already holds, record for record, is not added
   again. A decl under a name the environment holds with another record
   throws `::redeclared`: the artifact would otherwise be checked against
   the resident meaning, not its own bytes. Throws when the kernel refuses."
  [{:keys [check-constant check-inductive-bundle mk-inductive-bundle lookup]} env unit]
  (cond
    (seq (redeclared lookup env unit))
    (throw (ex-info "artifact redeclares a resident constant"
                    {::redeclared (redeclared lookup env unit)}))
    (every? #(lookup env (.name %)) unit) env
    (some #(.isInduct %) unit)
    (let [inductives (filter #(.isInduct %) unit)
          head (first inductives)]
      (check-inductive-bundle env (mk-inductive-bundle (seq (.levelParams head))
                                                       (.numParams head)
                                                       (.isUnsafe head)
                                                       inductives
                                                       (filter #(.isCtor %) unit)
                                                       (filter #(.isRecursor %) unit))))
    :else (reduce check-constant env unit)))

(defn probe-name
  "A kernel Name for one re-check, fresh per call (a random UUID in its only
   component), so no input can occupy it ahead of time. `rechecks?` still
   confirms it is absent from the Env it checks in and fails closed when it
   is held: a checker's scratch names
   must be un-squattable."
  [name-of]
  (name-of (str "_hive_domain_recheck_" (str/replace (str (random-uuid)) "-" "_"))))

(defn- cites-itself?
  "True when `thm`'s proof reaches `thm`'s own Name: the constants its value
   mentions, then every constant theirs mention (type, value, constructors,
   recursor rules), looked up by Name in `env`. A kernel that admitted `thm`
   could never let its proof cite it, so this only happens to a theorem that
   was installed without a check (hive-ansatz 0.1.6 `import!`, `add-decl!`),
   directly (T := T) or through another declaration (T := L, L := T). Checked
   against the resident T, such a proof re-checks; it proves nothing."
  [{:keys [lookup expr-constants]} env thm]
  (let [self (.name thm)
        roots (let [out (java.util.HashSet.)]
                (some-> (.value thm) (expr-constants out))
                (seq out))]
    (loop [todo (into () roots) seen #{}]
      (if-let [[n & more] (seq todo)]
        (cond
          (= self n) true
          (seen n) (recur more seen)
          :else (recur (into more (some->> (lookup env n) (decl-constants expr-constants)))
                       (conj seen n)))
        false))))

(defn- resource-failure
  "Re-throws `t` when it is a resource failure (an exhausted heap or stack,
   an exhausted solver budget, a timeout), wrapped in `::resource`, so the gate
   that catches it fails closed on the RESOURCE and not on the theorem; nil
   otherwise. A genuine kernel refusal (ill-typed proof, unknown constant) is
   no resource failure and is left to the caller's own answer."
  [t]
  ;; already named (re-thrown by `rechecks?` inside `admitted`): pass it on as
  ;; itself; its rebuilt message is never re-read
  (when (::resource (ex-data t)) (throw t))
  (when-let [failure (resource/classify t)]
    (throw (ex-info (:message failure) {::resource failure} t))))

(defn- answer-of-throw
  "What `artifact-verdict` answers when a check raised: the named resource
   refusal when `t` is a resource failure (its heap, stack, solver budget or
   wall-clock limit ran out, or a port named one through `resource-failure`),
   else `:artifact-theorem-unverified`, as before. Failing closed either way;
   the resource is named so nobody reads an exhausted JVM as a false proof."
  [t]
  (if-let [failure (or (::resource (ex-data t)) (resource/classify t))]
    (resource/verdict failure)
    :artifact-theorem-unverified))

(defn- rechecks?
  "True when the kernel re-checks `thm`'s proof in `env`, whatever `thm`'s
   level params and whether or not `env` already holds it: a copy built as
   (mk-thm <probe Name> level-params type value) is admitted by
   `check-constant` (the result is discarded). Without this, a main theorem
   already resident, record for record, was not checked at all (`admit-unit`
   does not re-add it): a false level-polymorphic theorem planted by
   hive-ansatz 0.1.6 `import!`, which installs before it verifies, verified
   TRUE. False when the probe Name is held
   in `env`, when the proof reaches `thm`'s own Name (`cites-itself?`), or
   when the kernel refuses or throws."
  [{:keys [check-constant mk-thm lookup name-of] :as fns} env thm]
  (let [probe (probe-name name-of)]
    (boolean
     (and (nil? (lookup env probe))
          (not (cites-itself? fns env thm))
          (try (check-constant env (mk-thm probe (vec (.levelParams thm)) (.type thm) (.value thm)))
               true
               (catch Throwable t (resource-failure t) false))))))

(defn- admitted-throw
  "`admitted`'s answer for a throw `t`: a resource failure (heap, stack, solver
   budget, timeout) is re-thrown named by `resource-failure`, so the gate
   answers the resource and never a verdict on the theorem; anything else is a
   resident redeclaration or the named malformed reason the grouping found."
  [t]
  (resource-failure t)
  (let [data (ex-data t)]
    (cond
      (::redeclared data) {:redeclared (::redeclared data)}
      (= :duplicate-declaration (::malformed data)) {:malformed :artifact-duplicate-declaration}
      (= :mixed-unit (::malformed data)) {:malformed :artifact-malformed-block}
      :else nil)))

(defn- admitted
  "Admit `decls` into `kernel-env` WITHOUT touching the live environment
   (the kernel answers a new immutable Env) and answer `{:env :theorem}`,
   `:theorem` the artifact's own decl of that name; `{:redeclared names}`
   when a decl has the name of a constant `kernel-env` holds with another
   record; `{:malformed reason}` when two decls share a Name
   (:artifact-duplicate-declaration) or an inductive block's unit holds a
   decl that is not a type, constructor or recursor
   (:artifact-malformed-block); or nil when the kernel refuses a decl, a
   decl names a constant neither the artifact nor the environment holds,
   or the theorem is not admitted. The units are admitted in dependency
   order, each by the kernel's own check (`admit-unit`). The theorem is
   then ALWAYS re-checked from its own proof term (`rechecks?`), whatever
   its level params and whether or not it was already resident: a unit the
   environment holds record for record is not admitted again, so a theorem
   installed without a check (hive-ansatz 0.1.6 `import!`, `add-decl!`)
   would otherwise pass unchecked.
   Auxiliaries are never re-checked this way; they rest on their admission.
   Every lookup is by the kernel Name a decl or an Expr carries, never by
   its printed form, which does not determine it."
  [{:keys [lookup expr-constants] :as fns} kernel-env decls theorem]
  (try
    (if-let [names (not-empty (redeclared lookup kernel-env decls))]
      {:redeclared names}
      (let [needs (into {} (map (fn [unit]
                                  (let [own (set (map #(.name %) unit))]
                                    [unit (remove own (mapcat #(decl-constants expr-constants %)
                                                              unit))])))
                        (admission-units decls))
            env (loop [env kernel-env pending (keys needs)]
                  (if (empty? pending)
                    env
                    (let [held? #(some? (lookup env %))
                          ready (filter #(every? held? (needs %)) pending)]
                      (when (seq ready)
                        (recur (reduce #(admit-unit fns %1 %2) env ready)
                               (remove (set ready) pending))))))
            thm (first (filter #(= theorem (str (.name %))) decls))]
        (when (and env thm (.isThm thm)
                   (= (declaration-record thm)
                      (some-> (lookup env (.name thm)) declaration-record))
                   (rechecks? fns env thm))
          {:env env :theorem thm})))
    (catch Throwable t (admitted-throw t))))

(defn- axiom-closure
  "Every axiom the artifact's `decls` rest on, ALL of them, not only its
   theorem: import! installs every decl the artifact carries, so a lemma
   proven from a foreign axiom would land in the environment even when the
   theorem never cites it. Seeded with the carried decl objects themselves,
   it walks the kernel Names of the constants each one mentions (type,
   value, constructors, recursor rules; see `decl-constants`), then theirs,
   each looked up BY NAME in the admitted Env (which holds every decl of the
   artifact). A Name is never printed and read back: it does not survive
   that round trip in general, and a lookup that misses would skip the
   decl's refs. A Name the Env does not hold is answered as an axiom named
   by it, so the walk fails closed."
  [{:keys [lookup expr-constants]} env decls]
  (loop [todo (mapv #(vector :decl %) decls) seen #{} axioms #{}]
    (if-let [[[kind item] & more] (seq todo)]
      (let [decl (if (= :decl kind) item (lookup env item))
            n (if decl (.name decl) item)]
        (cond
          (seen n) (recur more seen axioms)
          (nil? decl) (recur more (conj seen n) (conj axioms (str "unresolved:" n)))
          (.isAxiom decl) (recur more (conj seen n) (conj axioms (str n)))
          :else (recur (into (vec more) (map #(vector :name %))
                             (decl-constants expr-constants decl))
                       (conj seen n) axioms)))
      axioms)))

(defn- kernel-axioms-of
  "The `:axioms-of` port over the live kernel: `{:verified? :axioms
   :redeclared}` for `theorem` admitted from `decls` into a copy of the
   kernel Env, `:axioms` the closure of every decl the artifact carries and
   `:redeclared` the names it gives a meaning other than the resident one;
   `:malformed` the reason when the artifact's declarations cannot be
   grouped as the kernel admits them. A verified answer also carries
   `:base`, the live Env the copy was taken from, and `:env`, the admitted
   copy, which is what `install-admission!` installs after a TRUE verdict."
  [fns _live]
  (fn [decls theorem]
    (let [base ((:kernel-env fns))
          {:keys [env redeclared malformed]} (admitted fns base decls theorem)]
      (cond
        malformed {:verified? false :axioms #{} :redeclared #{} :malformed malformed}
        (seq redeclared) {:verified? false :axioms #{} :redeclared redeclared}
        env {:verified? true :axioms (axiom-closure fns env decls) :redeclared #{}
             :base base :env env}
        :else {:verified? false :axioms #{} :redeclared #{}}))))

(defn- install-admission!
  "Install a TRUE verdict's admission: swap the admitted scratch `env` in
   for the live kernel Env, but only if the live Env is still `base`, the
   one the artifact was admitted from and judged against (compare-and-set,
   under the kernel's session lock). True when installed; false, with the
   live Env untouched, when it changed meanwhile or the admission carries
   no Env. Nothing here decides the verdict: it is only reached once every
   check has passed."
  [{:keys [kernel-env-cell session-lock]} {:keys [base env]}]
  ;; The scratch `env` is base's copy, and an ansatz 0.2.715 Env copy shares
  ;; base's sharedCache (a ConcurrentHashMap) BY REFERENCE, not by value.
  ;; That cache is filled only through the Env's externalLookup, which is nil
  ;; for the kernel Env here (measured: size 0), so an artifact's decls cannot
  ;; reach the live Env through it before this compare-and-set. An Env that
  ;; does have an external lookup would make the cache a shared channel
  ;; between the scratch and the live Env; re-read this before using one.
  (boolean
   (when (and base env kernel-env-cell session-lock)
     (locking @session-lock
       (compare-and-set! @kernel-env-cell base env)))))

(def ^:private malformed-reasons
  "The `:malformed` values an `:axioms-of` port may answer that
   `artifact-verdict` passes through as its own reason. Any other truthy
   value, from an injected port or a future one, is answered
   :artifact-theorem-unverified, never TRUE and never itself."
  #{:artifact-duplicate-declaration :artifact-malformed-block})

(defn with-axiom-ports
  "`fns` (resolved `ansatz-symbols`) with the `:axiom?`, `:axioms-of` and
   `:install!` ports `artifact-verdict` reads, bound to the live environment
   `live`. A caller that builds its own kernel map takes them from here.
   `artifact-verdict` trusts whatever `:axiom?` and `:axioms-of` it is
   given; these are the ones that ask the kernel, so a caller should not
   replace them with its own."
  [fns live]
  (assoc fns
         :axiom? trusted-unchecked?
         :axioms-of (kernel-axioms-of fns live)
         :install! #(install-admission! fns %)))

(defn artifact-verdict
  "`true` when the artifact stored at `address` still hashes to it, holds
   `theorem`, states exactly the statement `params` and `prop` elaborate to,
   and the kernel re-checks that theorem from it. Otherwise the reason, never
   a throw:

     :artifact-missing               no file under the address
     :artifact-hash-mismatch         the bytes no longer hash to the address
     :artifact-unreadable            the bytes are no declaration envelope
     :artifact-theorem-absent        the artifact holds no theorem of that name
     :artifact-statement-unreadable  the kernel cannot elaborate the statement
     :artifact-statement-mismatch    the stored theorem states something else
     :artifact-duplicate-declaration two declarations of the artifact have
                                     the same kernel Name (a theorem named
                                     like an inductive would ride in its
                                     block unchecked)
     :artifact-malformed-block       an inductive block's admission unit
                                     holds a declaration that is not a
                                     type, constructor or recursor
     :artifact-env-changed           every check passed, but the live Env
                                     changed between the check and the
                                     install; nothing was installed
     :artifact-name-not-canonical    a declaration of the artifact has a
                                     kernel Name its printed form does not
                                     read back to (a one-component dotted
                                     Name, a numeric or digit component):
                                     what keys it by that string would see
                                     another constant, or none
     :artifact-extra-declarations    the artifact declares something the
                                     kernel would take on trust: an axiom, a
                                     quotient primitive, or a decl that is
                                     not safe (unsafe or partial)
     :artifact-theorem-unverified    the kernel refuses a declaration of the
                                     artifact or does not re-check the proof
     :artifact-resource-exhausted    (a map) the check ran out of a resource and
                                     reached no verdict: :cause :resource :limit :raise
     :artifact-redeclares-resident   a declaration of the artifact has the
                                     name of a constant the environment
                                     already holds, with another record
                                     (kind, level params, type, value, or
                                     any record of an inductive block)
     :artifact-axiom-not-allowed     a declaration of the artifact, the
                                     theorem or any other it carries, rests
                                     on an axiom outside `allowed-axioms`

   Beside its theorem an artifact may carry what the kernel checks itself:
   definitions, inductive types with their constructors and recursors, and
   other theorems (a rules certificate defines the language its rules are
   stated over). Each is admitted by the kernel. A name the environment
   already holds is accepted only when the artifact's declaration is
   identical to the resident one; otherwise the theorem would be checked
   against the resident meaning, not the stored bytes. The axiom closure of
   EVERY carried declaration must stay inside `allowed-axioms`, because a
   TRUE verdict installs all of them.

   Nothing is installed unless the verdict is TRUE. Every check is decided
   on a copy of the live Env into which the kernel admitted the artifact
   (the theorem re-checks there); only then is that admitted copy swapped
   in for the live Env it was taken from (`install-admission!`, a
   compare-and-set). A refusal, whatever its reason, leaves the live Env
   exactly as it was, so no refused declaration is left for a later
   artifact to cite. hive-ansatz `import!` is not used: it adds by printed
   name before it verifies and never rolls back. A check that runs out of a
   resource answers `:artifact-resource-exhausted` (a map), never
   `:artifact-theorem-unverified`.

   The named theorem itself is always re-checked by the kernel from its own
   proof term, under a fresh probe Name, even when the environment already
   holds it and whatever its level params; a proof that reaches its own
   name is refused. TRUSTED BASE: every OTHER constant the environment
   already holds is trusted as it stands. A carried declaration identical
   to a resident one, and any resident constant the proof cites, is not
   re-checked: nothing may install unchecked constants into the kernel
   environment of this JVM, in particular hive-ansatz 0.1.6 `import!` of
   untrusted bytes.

   `kernel` is `{:fns :env :codec :store}`; `:fns` carries the hive-ansatz
   ports plus `:type-of` (a decl's type), `:statement-of` (params and prop
   to the type the kernel elaborates them to), and optionally `:axiom?` (the
   kernel would take a decl on trust) and `:axioms-of` (decls and the
   theorem name to `{:verified? :axioms :redeclared}`, checked without
   installing anything); absent, they are the live kernel's
   (`with-axiom-ports`). An injected `:axiom?` or `:axioms-of` port is
   TRUSTED: its answer is not re-checked against the kernel, so a port that
   answers `{:verified? true :axioms #{}}` passes any artifact. Its
   `:malformed`, when truthy, is answered as itself only when it is
   :artifact-duplicate-declaration or :artifact-malformed-block, and as
   :artifact-theorem-unverified otherwise. `:install!`
   (the admission a TRUE verdict was decided on to true when installed,
   false when the live Env changed since) and `:decl-key` (a decl's
   identity) may be injected the same way. Inject them only for a kernel
   double in tests. The
   statements are compared as kernel terms, so binder names count."
  [{:keys [fns env codec ^File store]} address theorem params prop]
  (let [{:keys [address-of file-of read-decls decl-name type-of statement-of
                axiom? axioms-of name-of install!]} fns
        axiom? (or axiom? trusted-unchecked?)
        ;; a declaration's identity: its kernel Name, never its printed form
        decl-key (or (:decl-key fns) #(.name %))
        install! (or install! #(install-admission! fns %))
        ;; without a port or the kernel's name reader this throws, and the
        ;; throw is answered :artifact-theorem-unverified: it fails closed
        canonical? (or (:canonical-name? fns) #(canonical-name? name-of %))
        axioms-of (or axioms-of (fn [decls named] ((kernel-axioms-of fns env) decls named)))
        file (io/file store (file-of address))
        named (str theorem)]
    (cond
      (not (.isFile file)) :artifact-missing
      (not= address (address-of (file-bytes file))) :artifact-hash-mismatch
      :else
      (let [decls (try (:decls (read-decls codec (.getPath file)))
                       (catch Throwable _ ::unreadable))]
        (if (not (sequential? decls))
          :artifact-unreadable
          (if-let [decl (first (filter #(= named (decl-name env %)) decls))]
            (let [stated (try (statement-of params prop)
                              (catch Throwable t (resource-failure t) ::unreadable))]
              (if (= ::unreadable stated)
                :artifact-statement-unreadable
                ;; the kernel may throw: a resource stop is named, else the
                ;; theorem is not re-verified
                (try
                  (cond
                    (not= stated (type-of decl)) :artifact-statement-mismatch
                    (not (apply distinct? ::none (map decl-key decls)))
                    :artifact-duplicate-declaration
                    (not-every? canonical? decls) :artifact-name-not-canonical
                    (some axiom? decls) :artifact-extra-declarations
                    :else
                    (let [{:keys [verified? axioms redeclared malformed] :as admission}
                          (axioms-of decls named)]
                      (cond
                        ;; only the reasons the kernel port names pass
                        ;; through; any other value is no verdict of its own
                        malformed (or (malformed-reasons malformed)
                                      :artifact-theorem-unverified)
                        (seq redeclared) :artifact-redeclares-resident
                        (not verified?) :artifact-theorem-unverified
                        (not-every? allowed-axioms axioms) :artifact-axiom-not-allowed
                        ;; the verdict is TRUE here; installing it decides nothing
                        (true? (install! admission)) true
                        :else :artifact-env-changed)))
                  (catch Throwable t (answer-of-throw t)))))
            :artifact-theorem-absent))))))

(defn- polled-limit
  "The number `limit`, which throws when read inside a stage whose bound has
   passed. omega compares its work count with its limit at every charge and
   looks at nothing else while it runs, so its limit is where it can be told
   to stop: an interrupt alone leaves it running to the end of its budget
   (measured on ansatz 0.2.748: 1.6 to 2.3 s against 0.1 to 0.3 s). The limit,
   its message and the count per omega call stay what they are."
  [limit]
  (proxy [Number] []
    (longValue [] (stage/check-cancelled!) (long limit))
    (intValue [] (int limit))
    (doubleValue [] (double limit))
    (floatValue [] (float limit))
    (toString [] (str limit))))

(defn- cancellable
  "`prove` with omega's work limit polled (`polled-limit`); `prove` itself on a
   kernel that has no such limit."
  [prove]
  (if-let [work-limit (resolve-port 'ansatz.tactic.omega.omega-m/*work-limit*)]
    (fn [& args]
      (with-bindings {work-limit (polled-limit @work-limit)}
        (apply prove args)))
    prove))

(defn ansatz-ports
  "The ports of `proof/ansatz-backend` bound to a live hive-ansatz and Ansatz
   kernel, storing artifacts content-addressed under `store`; nil when
   hive-ansatz or the kernel is not on the classpath. Without them NO
   artifact is checked at all (see `artifact-verdict` for what is checked
   with them): the prove task refuses and the `:ansatz` checker answers
   unavailable."
  [^File store]
  (when-let [fns (resolve-ports ansatz-symbols)]
    (let [env ((:live-env fns))
          {:keys [elab-signature parse-params kernel-env present?]} fns
          fns (assoc (with-axiom-ports fns env)
                     :type-of (fn [decl] (.type decl))
                     :statement-of (fn [params prop]
                                     ;; boots the kernel's stdlib when nothing has
                                     (present? env "Nat")
                                     (:type-ansatz (elab-signature (kernel-env)
                                                                   (parse-params params)
                                                                   prop))))
          kernel {:fns fns :env env :codec ((:cbor-codec fns)) :store store}]
      {:prover (cancellable (fn [theorem params prop tactics]
                              ((:prove! fns) env theorem params prop tactics)))
       :persist (fn [{:keys [theorem]}] (store-artifact! kernel theorem))
       :verify-artifact (fn [address theorem params prop]
                          (artifact-verdict kernel address theorem params prop))})))

(m/=> unavailable [:=> [:cat :string] :map])
(m/=> unavailable? [:=> [:cat :any] :boolean])
(m/=> resolve-ports [:=> [:cat [:map-of :keyword :qualified-symbol]] [:maybe :map]])
(m/=> hive-domain-coordinate [:=> [:cat] [:maybe [:map-of :keyword :string]]])
(m/=> version-of [:=> [:cat [:maybe :map]] :string])
(m/=> hive-domain-version [:=> [:cat] :string])
(m/=> tool-versions [:=> [:cat] [:map-of :keyword [:maybe :string]]])
(m/=> version-gaps [:=> [:cat :map] :map])
