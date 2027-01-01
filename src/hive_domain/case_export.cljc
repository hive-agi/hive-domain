(ns hive-domain.case-export
  "Exhaustive, deterministic export of a compiled machine as replayable cases.

   A service written in another language is tied to the model through data: for
   every `(reachable state, input)` pair the export carries either the next
   state or the NAMED refusal that stopped the step, and beside the cases the
   whole state type with `:valid?` true or false. A consumer replays the file
   and never re-derives a rule.

   REACHABILITY LAW. The exported states are exactly the closure of the
   initial state under `transition/step` over EVERY input of the input domain
   of EVERY transition (breadth first), so no case leads out of them;
   `:exhaustive? true` is answered only when that closure is complete within
   the exploration limit.

   Everything is sorted and hashed from the data, so the same machine always
   prints the same bytes: cases are ordered by transition id, then by the
   canonical text of the state and of the input, and a case id is a digest of
   the three, stable under any reordering of the declaration. The header's
   `:spec-hash` is the canonical SHA-256 of the machine declaration, so a
   consumer can pin the model it was generated from.

   REFUSALS. `transition/step` answers nil for every refused step, losing which
   conjunct refused. A guard is therefore stated as an ORDERED vector of named
   conjuncts, `[[conjunct-id expr] ...]` (`named-guard`), lowered here to the
   plain `[:and ...]` the interpreter reads plus the positional refusal vector
   the caller passes back under `:refusals`. Attribution replays the conjuncts
   in order and names the first false one, which is exactly the conjunct that
   made `:and` false. `unreachable-refusals` reports the names no exported case
   ever produces: a refusal nobody can reach is a rule nobody checks.

   Portable: no clock, no host crypto, no file system. The SHA-256 is written
   here over the canonical text so CLJ and CLJS answer the same digest."
  (:require [clojure.walk :as walk]
            [hive-domain.expr :as expr]
            [hive-domain.transition :as transition]
            [hive-domain.values :as values]
            [hive-domain.version :as version]
            [malli.core :as m]
            [hive-domain.declared :as declared]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def hive-domain-version
  "The version of this library the file was made with: `hive-domain.version/version`,
   read from the published jar's own pom.properties, so a patch the release run
   mints by itself (VERSION not bumped by hand) names itself in the header.
   From a source checkout it is \"RELEASE\". Never a hand-written number: the
   literal it replaces said 0.4.0 through v0.4.10."
  version/version)

(def format-id
  "Header `:format`, so a consumer refuses a file of another shape."
  "hive-domain/cases")

(def format-version
  "Header `:format-version`; bumped when the shape below changes incompatibly."
  1)

;; --- canonical text -------------------------------------------------------------
;; evidence/canonical-form is JVM-only, so the portable text is written here.
;; Maps and sets are ordered by the printed form of their keys and elements;
;; vectors keep their order.

(defn canonical-form
  "The canonical printed form of `value`, equal on every platform for equal
   data."
  [value]
  (binding [*print-length* nil *print-level* nil *print-meta* false
            *print-namespace-maps* false]
    (let [by-text #(compare (pr-str %1) (pr-str %2))]
      (pr-str (walk/postwalk
               (fn [x]
                 (cond
                   (map? x) (into (sorted-map-by by-text) x)
                   (set? x) (into (sorted-set-by by-text) x)
                   :else x))
               value)))))

;; --- SHA-256 ---------------------------------------------------------------------
;; FIPS 180-4 over the UTF-8 bytes of the text, in exact modular arithmetic: a
;; word is an integer in [0, 2^32) and every operation is reduced mod 2^32 with
;; `+` and `mod`, which a CLJS double holds exactly (no intermediate passes
;; 2^53). No host crypto, no bit-shift of a 32-bit word, so CLJ and CLJS answer
;; the same digest.

(def ^:private w 4294967296)

(defn- mod32 [x] (mod x w))

(defn- add32
  ([a b] (mod32 (+ a b)))
  ([a b c] (mod32 (+ a b c)))
  ([a b c d] (mod32 (+ a b c d))))

(def ^:private powers
  "The powers of two from 2^0 to 2^32."
  (vec (take 33 (iterate #(* 2 %) 1))))

(defn- rotr
  "The word `x` rotated right by `n`: its high part moved down, its low `n` bits
   moved up. Both parts and their sum stay below 2^32."
  [x n]
  (let [low (nth powers n)]
    (+ (quot x low) (* (mod x low) (nth powers (- 32 n))))))

(defn- char-code-at [s i]
  #?(:clj (int (.charAt ^String s i)) :cljs (.charCodeAt s i)))

(defn- utf8-bytes
  "The UTF-8 bytes of `s`, as integers."
  [s]
  (let [n (count s)]
    (loop [i 0 out (transient [])]
      (if (>= i n)
        (persistent! out)
        (let [c (char-code-at s i)]
          (cond
            (< c 0x80) (recur (inc i) (conj! out c))
            (< c 0x800) (recur (inc i) (-> out
                                           (conj! (+ 0xc0 (quot c 64)))
                                           (conj! (+ 0x80 (mod c 64)))))
            (and (<= 0xd800 c) (<= c 0xdbff) (< (inc i) n))
            (let [d (char-code-at s (inc i))
                  cp (+ 0x10000 (* (- c 0xd800) 1024) (- d 0xdc00))]
              (recur (+ i 2)
                     (-> out
                         (conj! (+ 0xf0 (quot cp 262144)))
                         (conj! (+ 0x80 (mod (quot cp 4096) 64)))
                         (conj! (+ 0x80 (mod (quot cp 64) 64)))
                         (conj! (+ 0x80 (mod cp 64))))))
            :else (recur (inc i)
                         (-> out
                             (conj! (+ 0xe0 (quot c 4096)))
                             (conj! (+ 0x80 (mod (quot c 64) 64)))
                             (conj! (+ 0x80 (mod c 64)))))))))))

(def ^:private round-constants
  [0x428a2f98 0x71374491 0xb5c0fbcf 0xe9b5dba5 0x3956c25b 0x59f111f1 0x923f82a4 0xab1c5ed5
   0xd807aa98 0x12835b01 0x243185be 0x550c7dc3 0x72be5d74 0x80deb1fe 0x9bdc06a7 0xc19bf174
   0xe49b69c1 0xefbe4786 0x0fc19dc6 0x240ca1cc 0x2de92c6f 0x4a7484aa 0x5cb0a9dc 0x76f988da
   0x983e5152 0xa831c66d 0xb00327c8 0xbf597fc7 0xc6e00bf3 0xd5a79147 0x06ca6351 0x14292967
   0x27b70a85 0x2e1b2138 0x4d2c6dfc 0x53380d13 0x650a7354 0x766a0abb 0x81c2c92e 0x92722c85
   0xa2bfe8a1 0xa81a664b 0xc24b8b70 0xc76c51a3 0xd192e819 0xd6990624 0xf40e3585 0x106aa070
   0x19a4c116 0x1e376c08 0x2748774c 0x34b0bcb5 0x391c0cb3 0x4ed8aa4a 0x5b9cca4f 0x682e6ff3
   0x748f82ee 0x78a5636f 0x84c87814 0x8cc70208 0x90befffa 0xa4506ceb 0xbef9a3f7 0xc67178f2])

(defn- pad
  "`bytes` with the 0x80 terminator, the zeros and the 64-bit big-endian bit
   length of the message."
  [bytes]
  (let [length (count bytes)
        zeros (mod (- 56 (mod (inc length) 64)) 64)]
    (into (conj bytes 0x80)
          (concat (repeat zeros 0)
                  (for [shift (range 56 -1 -8)]
                    (mod (quot (* 8 length) (reduce * (repeat shift 2))) 256))))))

(defn- block-words
  "The 64 words of one 64-byte `block`: 16 read big-endian, 48 expanded."
  [block]
  (loop [i 16 w (mapv (fn [j]
                        (reduce (fn [acc k] (+ (* acc 256) (nth block (+ j k))))
                                0 (range 4)))
                      (range 0 64 4))]
    (if (< i 64)
      (let [a (nth w (- i 15)) b (nth w (- i 7)) c (nth w (- i 2))]
        (recur (inc i)
               (conj w (add32 (bit-xor (rotr c 17) (rotr c 19) (quot c 1024))
                              b
                              (bit-xor (rotr a 7) (rotr a 18) (quot a 8))
                              (nth w (- i 16))))))
      w)))

(defn- compress [h w]
  (loop [i 0 a (nth h 0) b (nth h 1) c (nth h 2) d (nth h 3)
         e (nth h 4) f (nth h 5) g (nth h 6) hh (nth h 7)]
    (if (< i 64)
      (let [s1 (bit-xor (rotr e 6) (rotr e 11) (rotr e 25))
            ch (bit-xor (bit-and e f) (bit-and (mod32 (- 4294967295 e)) g))
            t1 (add32 (+ hh s1) ch (nth round-constants i) (nth w i))
            s0 (bit-xor (rotr a 2) (rotr a 13) (rotr a 22))
            maj (bit-xor (bit-and a b) (bit-xor (bit-and a c) (bit-and b c)))]
        (recur (inc i) (mod32 (add32 t1 s0 maj)) a b c (mod32 (add32 d t1)) e f g))
      [(add32 (nth h 0) a) (add32 (nth h 1) b) (add32 (nth h 2) c) (add32 (nth h 3) d)
       (add32 (nth h 4) e) (add32 (nth h 5) f) (add32 (nth h 6) g) (add32 (nth h 7) hh)])))

(def ^:private initial-h
  [0x6a09e667 0xbb67ae85 0x3c6ef372 0xa54ff53a 0x510e527f 0x9b05688c 0x1f83d9ab 0x5be0cd19])

(defn- hex8 [x]
  (let [s #?(:clj (Long/toHexString (long x)) :cljs (.toString x 16))]
    (str (apply str (repeat (- 8 (count s)) "0")) s)))

(defn sha256
  "`sha256:<hex>` over the UTF-8 bytes of `text`: the same digest on CLJ and
   CLJS, with no host crypto."
  [text]
  (let [padded (pad (utf8-bytes (str text)))]
    (str "sha256:"
         (apply str
                (map hex8
                     (reduce (fn [h start]
                               (compress h (block-words (subvec padded start (+ start 64)))))
                             initial-h
                             (range 0 (count padded) 64)))))))

;; --- named refusals ----------------------------------------------------------------

(defn named-guard
  "State a guard as ordered named conjuncts: `[[conjunct-id expr] ...]`.

   Answers `{:guard [:and expr ...] :refusals [conjunct-id ...] :refusal-of fn}`.
   The caller splits it: `:guard` goes into the transition declaration, the map
   `{transition-id refusals}` is passed to `export-cases` under `:refusals`, and
   `:refusal-of` answers the first false conjunct, so a hand-written caller
   attributes a refusal without reimplementing the order.

   Conjunct ids are unique qualified keywords. The order is load-bearing: the
   first false conjunct is the refusal, and `:and` stops there too."
  [named]
  (when-not (and (sequential? named)
                 (seq named)
                 (every? #(and (vector? %) (= 2 (count %)) (qualified-keyword? (first %))) named))
    (throw (ex-info "named-guard takes a non-empty [[conjunct-id expr] ...]"
                    {:error :hive-domain.case-export/malformed-named-guard
                     :value named})))
  (let [ids (mapv first named)]
    (when (not= (count ids) (count (distinct ids)))
      (throw (ex-info "conjunct ids repeat"
                      {:error :hive-domain.case-export/duplicate-refusal :ids ids})))
    {:guard (into [:and] (map second) named)
     :refusals ids
     :refusal-of (fn [state input]
                   (first (keep (fn [[id expression]]
                                  (when-not (expr/holds? expression {:state state :input input})
                                    id))
                                named)))}))

(defn conjuncts
  "The top-level conjuncts of `guard`: `[:and c1 c2]` is `[c1 c2]`, anything
   else is `[guard]`."
  [guard]
  (if (and (vector? guard) (= :and (first guard)))
    (vec (rest guard))
    [guard]))

(defn guard-conjuncts
  "The top-level conjuncts of the guard `transition` declares, none when it
   declares none."
  [transition]
  (if-let [[_ guard] (declared/guard transition)] (conjuncts guard) []))

(defn- check-refusals
  "Refuse a `refusals` table that does not line up one-to-one with the
   transition's guard conjuncts: an unaligned table names the wrong rule."
  [{:keys [id] :as transition} refusals]
  (when refusals
    (when-not (and (sequential? refusals) (every? qualified-keyword? refusals))
      (throw (ex-info (str "refusals of " id " are qualified keywords")
                      {:error :hive-domain.case-export/malformed-refusals
                       :transition id :refusals refusals})))
    (let [n (count (guard-conjuncts transition))]
      (when-not (= n (count refusals))
        (throw (ex-info (str "transition " id " has " n " guard conjunct(s) and "
                             (count refusals) " refusal(s)")
                        {:error :hive-domain.case-export/refusal-arity-mismatch
                         :transition id :conjuncts n :refusals refusals})))
      (when (not= (count refusals) (count (distinct refusals)))
        (throw (ex-info (str "refusals of " id " repeat")
                        {:error :hive-domain.case-export/duplicate-refusal
                         :transition id :refusals refusals})))))
  refusals)

(defn refusal-of
  "The refusal id of the first guard conjunct that does not hold for
   `state`/`input` (false, undecided or a fault), or nil when the guard holds.
   Nil too when no refusal table is given, or the transition declares no
   guard a refusal could name."
  [transition refusals state input]
  (when refusals
    (first (keep (fn [[id expression]]
                   (when-not (expr/holds? expression {:state state :input input})
                     id))
                 (map vector refusals (guard-conjuncts transition))))))

;; --- exploration ---------------------------------------------------------------------

(def exploration-limit
  "Most states one export explores: the same limit the finite state domain is
   already held under."
  values/enumeration-limit)

(defn- successors
  "Every distinct state one step of `machine` leads to from `state`: each
   transition applied to EACH input of its input domain (the reachability
   law), not only the first input that moves the state."
  [machine state]
  (into []
        (comp (mapcat (fn [declaration]
                        (keep #(transition/step declaration state %)
                              (:input-domain declaration))))
              (remove #{state})
              (distinct))
        (vals (:transitions machine))))

(defn- initial-of
  "The machine's initial state: the declaration's `:initial`, else what
   `hive-domain.stateful` lowers into `:hive-test.stateful`, else recife's
   draft. A compiled machine keeps it in the first of those places its compile
   path preserved, in the same order `hive-domain.stateful` reads them."
  [machine]
  (or (:initial machine)
      (get-in machine [:hive-test.stateful :initial])
      (get-in machine [:recife :model-spec-draft :init-state])))

(defn- explore
  "Reachable states of `machine` from its initial state, breadth first and at
   most `limit` of them."
  [machine limit]
  (let [initial (initial-of machine)]
    (when (nil? initial)
      (throw (ex-info "machine has no initial state"
                      {:error :hive-domain.case-export/missing-initial
                       :machine (:id machine)})))
    (loop [seen #{initial} order [initial] frontier [initial]]
      (let [fresh (into [] (comp (mapcat #(successors machine %)) (distinct) (remove seen))
                        frontier)]
        (cond
          (empty? fresh) {:states order :exhaustive? true}
          (> (+ (count order) (count fresh)) limit) {:states order :exhaustive? false}
          :else (recur (into seen fresh) (into order fresh) fresh))))))

;; --- spec hash ---------------------------------------------------------------------

(defn- machine-essence
  "What the spec hash covers: the declaration, not the compiled projections.
   Facet plans, handlers and runtime predicates are derived and would churn the
   digest with no change of the model."
  [machine refusals]
  (let [transitions (into (sorted-map)
                          (map (fn [[id declaration]]
                                 [id (-> (select-keys declaration
                                                      [:state :input :input-domain :state-domain
                                                       :guard :updates :fairness])
                                         (assoc :refusals (get refusals id)))]))
                          (:transitions machine))]
    (-> (select-keys machine [:id :state :initial :state-domain :terminal])
        (assoc :transitions transitions))))

(defn spec-hash
  "Canonical SHA-256 of the machine declaration: id, state type, initial, state
   domain, terminal and every transition with its guard, updates, input domain
   and refusals. Two exports of one machine carry one hash; changing a rule or a
   refusal name changes it."
  ([machine] (spec-hash machine nil))
  ([machine refusals] (sha256 (canonical-form (machine-essence machine refusals)))))

;; --- state validity -------------------------------------------------------------------

(defn- invariant-ids
  "The ids of the invariants the machine keeps: the declaration's, else the ones
   `hive-domain.stateful` lowered into `:hive-test.stateful`."
  [machine]
  (or (not-empty (:invariants machine))
      (get-in machine [:hive-test.stateful :invariants])))

(defn- invariant-asserts
  "What every invariant the machine keeps claims: a declared law its `:assert`
   under its `:when`, a compiled one the `:expression` compilation keeps of it
   (`hive-domain.declared/claim`)."
  [compiled machine]
  (into []
        (comp (keep #(declared/claim (get-in compiled [:laws %]))) (map :expression))
        (invariant-ids machine)))

(defn state-validity
  "Every value of the machine's state domain, sorted, with `:valid?` true when it
   keeps every machine invariant. A consumer rebuilds a state from a row and
   asks this table whether the row is one the model admits."
  [compiled machine-id]
  (let [machine (get-in compiled [:machines machine-id])
        asserts (invariant-asserts compiled machine)]
    (mapv (fn [state]
            {:state state
             :valid? (every? #(expr/holds? % {:state state}) asserts)})
          (sort-by canonical-form (:state-domain machine)))))

;; --- the export -------------------------------------------------------------------------

(defn- case-id [transition-id state input]
  (str (name transition-id) "-" (subs (sha256 (canonical-form [transition-id state input])) 7 19)))

(defn- step-outcome
  "`{:outcome :ok :next ...}` or `{:outcome :refused :refusal id}` for one pair."
  [transition refusals state input]
  (if-let [refusal (refusal-of transition refusals state input)]
    {:outcome :refused :refusal refusal}
    (if-let [next (transition/step transition state input)]
      {:outcome :ok :next next}
      {:outcome :refused :refusal nil})))

(defn- transition-cases
  [machine refusals transition-id states]
  (let [declaration (get-in machine [:transitions transition-id])
        table (check-refusals declaration (get refusals transition-id))]
    (for [state states
          input (sort-by canonical-form (:input-domain declaration))]
      (merge {:id (case-id transition-id state input)
              :transition transition-id
              :state state
              :input input}
             (step-outcome declaration table state input)))))

(defn export-cases
  "Export every `(reachable state, input)` pair of machine `machine-id` of the
   compiled `compiled` spec.

   `opts`:

   - `:refusals` — `{transition-id [refusal-id ...]}`, one id per top-level guard
     conjunct in order (see `named-guard`). A transition without an entry gets no
     attribution and its refused cases carry `:refusal nil`.
   - `:domain-id` — header `:domain-id`, the spec's own id by default.
   - `:domain-version` — header `:domain-version`, when the caller has one.
   - `:limit` — exploration limit, `exploration-limit` by default.

   Answers `{:header {:format :format-version :domain-id :domain-version
   :machine :spec-hash :hive-domain-version :count :exhaustive?} :cases [...]
   :state-validity [...]}`, sorted and byte-stable. `:count` counts cases, not
   states. When exploration hits `:limit` the header says `:exhaustive? false`:
   the export is a prefix, never silently complete."
  ([compiled machine-id] (export-cases compiled machine-id nil))
  ([compiled machine-id opts]
   (let [{:keys [refusals limit domain-id domain-version]} opts
         machine (get-in compiled [:machines machine-id])]
     (when-not machine
       (throw (ex-info (str "no machine " machine-id " in the compiled spec")
                       {:error :hive-domain.case-export/unknown-machine
                        :machine machine-id
                        :known (vec (sort (keys (:machines compiled))))})))
     (doseq [[transition-id table] refusals]
       (if-let [declaration (get-in machine [:transitions transition-id])]
         (check-refusals declaration table)
         (throw (ex-info (str "refusals name unknown transition " transition-id)
                         {:error :hive-domain.case-export/unknown-transition
                          :transition transition-id
                          :known (vec (sort (keys (:transitions machine))))}))))
     (let [{:keys [states exhaustive?]} (explore machine (or limit exploration-limit))
           ordered-states (vec (sort-by canonical-form states))
           ordered-transitions (vec (sort-by name (keys (:transitions machine))))
           cases (into [] (mapcat #(transition-cases machine refusals % ordered-states))
                       ordered-transitions)]
       {:header {:format format-id
                 :format-version format-version
                 :domain-id (or domain-id (get-in compiled [:domain :domain/id]))
                 :domain-version (or domain-version (get-in compiled [:domain :domain/version]))
                 :machine machine-id
                 :spec-hash (spec-hash machine refusals)
                 :hive-domain-version hive-domain-version
                 :count (count cases)
                 :exhaustive? exhaustive?}
        :cases cases
        :state-validity (state-validity compiled machine-id)}))))

(defn render
  "The canonical text of `export`: the whole file as one deterministic string."
  [export]
  (canonical-form export))

;; --- reachability of the refusals ----------------------------------------------------------

(defn refusal-report
  "Which refusals of `:refusals` some exported case can produce, and which
   cannot.

   `{:reachable [{:transition :refusal :case} ...] :unreachable [...]}`. A
   refusal is reachable when it is the first false conjunct of at least one
   exported case, which is exactly when the guard order can reach it; a refusal
   whose conjunct is shadowed by an earlier one is reported unreachable."
  ([compiled machine-id] (refusal-report compiled machine-id nil))
  ([compiled machine-id opts]
   (let [export (export-cases compiled machine-id opts)
         cases (:cases export)
         all (for [[transition-id table] (:refusals opts)
                   refusal table]
               {:transition transition-id :refusal refusal})
         named (into #{} (keep #(when (:refusal %) [(:transition %) (:refusal %)]) cases))]
     {:reachable (into []
                       (keep (fn [{:keys [transition refusal] :as entry}]
                               (when (contains? named [transition refusal])
                                 (assoc entry :case (some (fn [case]
                                                            (when (and (= transition (:transition case))
                                                                       (= refusal (:refusal case)))
                                                              (:id case)))
                                                          cases)))))
                       all)
      :unreachable (into [] (remove (fn [{:keys [transition refusal]}]
                                      (contains? named [transition refusal])))
                         all)})))

(defn unreachable-refusals
  "The `{:transition :refusal}` entries no exported case ever produces."
  ([compiled machine-id] (unreachable-refusals compiled machine-id nil))
  ([compiled machine-id opts] (:unreachable (refusal-report compiled machine-id opts))))

(m/=> named-guard [:=> [:cat [:sequential [:cat :qualified-keyword :any]]] :map])
(m/=> conjuncts [:=> [:cat :any] [:vector :any]])
(m/=> sha256 [:=> [:cat :any] :string])
(m/=> state-validity
      [:=> [:cat :map :qualified-keyword]
       [:vector [:map [:state :any] [:valid? :boolean]]]])
(m/=> export-cases [:function
                    [:=> [:cat :map :qualified-keyword] :map]
                    [:=> [:cat :map :qualified-keyword [:maybe :map]] :map]])
(m/=> render [:=> [:cat :map] :string])
(m/=> refusal-of [:=> [:cat [:map] [:maybe [:sequential :qualified-keyword]] :any :any]
                  [:maybe :qualified-keyword]])
(m/=> refusal-report [:function
                      [:=> [:cat :map :qualified-keyword] :map]
                      [:=> [:cat :map :qualified-keyword [:maybe :map]] :map]])
(m/=> unreachable-refusals
      [:function
       [:=> [:cat :map :qualified-keyword] [:vector :map]]
       [:=> [:cat :map :qualified-keyword [:maybe :map]] [:vector :map]]])
