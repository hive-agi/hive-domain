(ns hive-domain.emit.adt
  "Emit one hive-dsl.adt namespace of closed sums per DomainSpec.

   The product view stays what it was: a message is a closed Malli map and an
   enum is a Malli `:enum`. Beside it, this emitter reads the lossless wire
   facts under `:wire :proto` and turns the CLOSED shapes into hive-dsl sums:

     * an enum becomes a closed NULLARY ADT over its non-sentinel values. The
       zero sentinel is wire-only, so it is not a domain variant, and a numeric
       alias canonicalizes to the first declared spelling rather than becoming a
       second variant.
     * a REAL oneof becomes a closed ADT with one arm per field, in declaration
       order, each carrying a `{:value pred}` payload. The synthetic oneof
       behind a proto3 `optional` is never a sum.

   Messages stay products: a message with no real oneof yields no sum at all.

   Emission is DATA-DRIVEN: `domain->adt-forms` reads the domain and returns the
   `defadt` forms, and `wire->adt` / `adt->wire` convert values from the same
   plan. hive-domain never requires hive-dsl; only the EMITTED namespace does."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [hive-domain.fs :as fs]
            [hive-domain.module :as module]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private wire-preds
  "Wire scalar kind -> the simple predicate the arm's payload must satisfy.

   A oneof arm's value is the DOMAIN value of its field, not its ProtoJSON
   shape: a message arm is the nested product map, an enum arm is the domain
   enum keyword. Only simple predicate symbols are used, never Malli vectors —
   `defadt` validates a payload by calling the predicate."
  {:bool 'boolean?
   :string 'string?
   :bytes 'any?
   :enum 'keyword?
   :double 'number?
   :float 'number?
   :int32 'int?
   :int64 'int?
   :uint32 'int?
   :uint64 'int?
   :sint32 'int?
   :sint64 'int?
   :fixed32 'int?
   :fixed64 'int?
   :sfixed32 'int?
   :sfixed64 'int?})

(defn- pascal-case
  "PascalCase a dotted/kebabbed proto name: `a.b.Foo_Bar` -> `ABFooBar`.

   Splitting on `.`, `_` and `-` is what makes the derived symbol collision-safe
   across packages and nesting: `pkg.Foo.Bar` and `pkg.FooBar` both give
   `PkgFooBar`, which `plan` then refuses rather than emitting two types under
   one symbol."
  [value]
  (->> (str/split (str value) #"[._\-\s]+")
       (remove str/blank?)
       (map (fn [segment] (str (str/upper-case (subs segment 0 1))
                               (subs segment 1))))
       (apply str)))

(defn- cased?
  "True when the one-char string `c` changes under `fold`: a letter of the
   opposite case. Nil is never cased."
  [fold c]
  (boolean (and c (not= c (fold c)))))

(def ^:private upper? (partial cased? str/lower-case))
(def ^:private lower? (partial cased? str/upper-case))
(defn- digit? [c] (contains? #{"0" "1" "2" "3" "4" "5" "6" "7" "8" "9"} c))

(defn- word-start?
  "True when upper-case `c`, between `prev` and `next`, starts a new kebab word:
   it follows a lower-case letter or a digit, or it ends an acronym (an
   upper-case `prev` with a lower-case `next`). Never at the first position."
  [prev c next]
  (and (upper? c)
       (some? prev)
       (or (lower? prev) (digit? prev) (and (upper? prev) (lower? next)))))

(defn- kebab-case
  "CamelCase -> kebab-case, the rule `defadt` itself applies to a type name to
   derive `<kebab>`, `<kebab>?` and `-><kebab>`.

   Copied from `hive-dsl.adt/camel->kebab` (0.6.2) on purpose: the collision
   check has to compare the symbols `defadt` really defines, not a look-alike.
   A hyphen goes before an upper-case char that follows a lower-case letter or a
   digit, or that ends an acronym (upper-case, then lower-case), and never after
   a separator. `a-derived-name-collision-throws` pins the two together."
  [s]
  (let [cs (mapv str (str s))]
    (str/lower-case
     (apply str (map-indexed (fn [i c]
                               (if (word-start? (when (pos? i) (get cs (dec i)))
                                                c
                                                (get cs (inc i)))
                                 (str "-" c)
                                 c))
                             cs)))))

(defn- type-qualifier
  "The domain-qualified prefix variant keywords hang off.

   Derived from the type ID (`<package>/<kebab-name>`), so a keyword reads
   `:pkg.type/arm` — package, type and, for a oneof, group."
  [type-id]
  (str (namespace type-id) "." (name type-id)))

(defn- arm-variant
  "The fully qualified variant keyword for an arm."
  [qualifier arm]
  (keyword (str qualifier "/" (name arm))))

(defn- wire-only-zero-keys
  "The enum keys that are a WIRE-ONLY zero sentinel: a value numbered 0 whose
   source name ends in `_UNSPECIFIED`.

   `:sentinels` in #12 is EVERY value numbered 0, whatever its name. That is too
   wide for the sum view: a zero value with a real name (`CODE_OK = 0`) is a
   business value the product `:enum` keeps, so the ADT must keep it too, or the
   two views disagree and the value is silently lost. Only the `_UNSPECIFIED`
   spelling is wire-only; the source name is what tells the two apart, because
   the product `:values` drops the zero only for that spelling as well."
  [wire-proto]
  (into #{}
        (comp (filter (fn [[_ number]] (zero? number)))
              (map key)
              (filter (fn [k]
                        (let [n (name k)]
                          (or (= "unspecified" n)
                              (str/ends-with? n "-unspecified"))))))
        (:sentinels wire-proto)))

(defn- alias-keys
  "The enum keys that are numeric ALIASES of an earlier spelling.

   `:values` keeps EVERY spelling, one entry per declared name — it does NOT
   keep one keyword per number. An alias such as `:prepared` (which is `1`, like
   `:applied`) is therefore a second entry of number 1: the canonical (first
   declared) spelling is the domain variant, and the alias is wire metadata
   only, which is why `excluded-enum-keys` drops it.

   Reading this table the other way round — as if `:values` had already
   collapsed each number to one key — is what once made a business zero look
   like a redundant alias of its own sentinel; see `excluded-enum-keys`."
  [wire-proto]
  (into #{} (mapcat :keys) (vals (:aliases wire-proto))))

(defn- shadowed-zero-business-keys
  "The business spellings of number 0 that a wire-only zero sentinel shadows.

   A zero number declared with BOTH spellings

     SALERT_UNSPECIFIED = 0;
     SALERT_OK = 0;

   records `:ok` as a numeric ALIAS of `:unspecified`, so applying `alias-keys`
   over it unconditionally would drop `:ok` \u2014 while the product `:enum` keeps
   it, because it is not a sentinel by NAME. These are the keys the alias
   exclusion must NOT touch.

   Only an alias entry whose CANONICAL spelling is itself a wire-only sentinel
   qualifies, so the REVERSE declaration order (`SALERT_OK = 0` first) needs no
   exception at all: there the alias IS the sentinel and is excluded by name.
   The result therefore never depends on declaration order."
  [wire-proto sentinel-keys]
  (into #{}
        (comp (filter (fn [[_ {:keys [number]}]] (zero? number)))
              (mapcat (fn [[_ {:keys [keys]}]] keys)))
        (filter (fn [[canonical-key _]] (contains? sentinel-keys canonical-key))
                (:aliases wire-proto))))

(defn- excluded-enum-keys
  "The `:values` keys that are NOT domain variants of an enum.

   Two distinct exclusions, and conflating them loses a value silently:

     * a wire-only zero SENTINEL is not a domain value at all, so it is
       dropped \u2014 which is what leaves a lone `LONE_UNSPECIFIED = 0` enum with
       no variant, refused by `enum-plan` rather than emitted as an empty
       `defadt`;
     * an ALIAS spelling is wire metadata, so it is dropped in favour of the
       canonical spelling of its number.

   The alias exclusion applies to aliases of a non-zero number unconditionally,
   and to an alias of number 0 only when that alias is ITSELF a sentinel
   spelling. A business spelling of zero that a sentinel shadows survives
   (`shadowed-zero-business-keys`), in either declaration order, so the ADT
   variant set agrees with the product `:enum` for that shape instead of losing
   the value \u2014 the defect this function exists to prevent."
  [wire-proto]
  (let [sentinel-keys (wire-only-zero-keys wire-proto)
        kept (shadowed-zero-business-keys wire-proto sentinel-keys)]
    (into sentinel-keys (remove kept (alias-keys wire-proto)))))

(def ^:private wkt-preds
  "Fully qualified well-known type -> the simple predicate its DOMAIN value
   satisfies, matching `proto.type/well-known-types`' product view exactly.

   A well-known type is dropped from the descriptor index, so a oneof arm of one
   is not a nested product: a Timestamp is the protobuf string, a ListValue a
   vector, an Any any value. Treating every `:message` arm as `map?` would make
   the arm's predicate REJECT the very value the product view accepts."
  {"google.protobuf.Timestamp" 'string?
   "google.protobuf.Duration" 'string?
   "google.protobuf.Any" 'any?
   "google.protobuf.Struct" 'map?
   "google.protobuf.Value" 'any?
   "google.protobuf.ListValue" 'vector?
   "google.protobuf.BoolValue" 'boolean?
   "google.protobuf.BytesValue" 'any?
   "google.protobuf.DoubleValue" 'number?
   "google.protobuf.FloatValue" 'number?
   "google.protobuf.Int32Value" 'int?
   "google.protobuf.Int64Value" 'int?
   "google.protobuf.StringValue" 'string?
   "google.protobuf.UInt32Value" 'int?
   "google.protobuf.UInt64Value" 'int?})

(defn- payload-pred
  "The simple predicate a oneof arm's payload satisfies.

   A `:message` arm is keyed on the referenced type's `:type-name`: an indexed
   product resolves to a `:ref`, so the arm is the nested map (`map?`); a
   well-known type has no `:ref` and gets the predicate its product view implies
   (`wkt-preds`). An unrecognised kind or a well-known type outside the table
   names itself and fails generation, rather than silently degrading to `any?`."
  [field]
  (if (= :message (:kind field))
    (let [type-name (:type-name field)]
      (cond
        (:ref field) 'map?
        (nil? type-name)
        (throw (ex-info "Message oneof arm has no type name"
                        {:error :hive-domain.emit.adt/unsupported-arm-kind
                         :field (:key field)}))
        (contains? wkt-preds type-name) (get wkt-preds type-name)
        :else
        (throw (ex-info (str "Unsupported well-known type arm: " type-name)
                        {:error :hive-domain.emit.adt/unsupported-wkt
                         :field (:key field)
                         :type-name type-name}))))
    (or (get wire-preds (:kind field))
        (throw (ex-info (str "Unsupported oneof arm kind: " (pr-str (:kind field)))
                        {:error :hive-domain.emit.adt/unsupported-arm-kind
                         :field (:key field)
                         :kind (:kind field)})))))

(defn- enum-plan
  "Plan the closed nullary sum for one enum.

   The domain set is `(keys (:values w))` minus `excluded-enum-keys` — the
   wire-only zero sentinels and the alias spellings of a number — which is
   exactly what the product `:enum` keeps, so the two views agree. That set is
   deliberately NOT `(union (sentinels) (alias-keys))`: a business spelling of
   number 0 that a sentinel shadows is an alias of the sentinel yet a real
   domain value, so excluding every alias of number 0 would drop it from the ADT
   while the product `:enum` kept it. An enum whose values are ALL wire-only
   zero (e.g. a lone `LONE_UNSPECIFIED = 0`) therefore has no variant at all;
   that is refused here rather than emitted as a `defadt` with zero variants,
   which `defadt` rejects at expansion and which would leave a namespace that
   does not load."
  [type-id wire-proto]
  (let [excluded (excluded-enum-keys wire-proto)
        qualifier (type-qualifier type-id)
        name (pascal-case (:name wire-proto))
        variants (->> (:values wire-proto)
                      (remove (comp excluded key))
                      (map (fn [[arm number]]
                             {:arm arm
                              :number number
                              :variant (arm-variant qualifier arm)}))
                      (sort-by :number)
                      vec)]
    (when (empty? variants)
      (throw (ex-info (str "Enum " (:name wire-proto)
                           " has no non-sentinel value, so it yields an empty ADT")
                      {:error :hive-domain.emit.adt/empty-enum
                       :type-id type-id
                       :proto-name (:name wire-proto)
                       :values (:values wire-proto)
                       :sentinels (:sentinels wire-proto)})))
    {:kind :enum
     :type-id type-id
     :package (:package wire-proto)
     :proto-name (:name wire-proto)
     :name name
     :adt-symbol (symbol name)
     :type-kw (keyword name)
     :variants variants}))

(defn- oneof-plan
  "Plan the closed sum for one REAL oneof of a message."
  [type-id wire-proto group]
  (let [fields (:fields-by-number wire-proto)
        qualifier (str (type-qualifier type-id) "." (name group))
        name (pascal-case (str (:name wire-proto) "." (name group)))
        variants (mapv (fn [arm]
                         (let [[number field]
                               (first (filter #(= arm (:key (val %))) fields))]
                           {:arm arm
                            :number number
                            :field field
                            :pred (payload-pred field)
                            :variant (arm-variant qualifier arm)}))
                       (get-in wire-proto [:oneofs group]))]
    {:kind :oneof
     :type-id type-id
     :group group
     :package (:package wire-proto)
     :proto-name (:name wire-proto)
     :name name
     :adt-symbol (symbol name)
     :type-kw (keyword name)
     :variants variants}))

(defn- derived-symbols
  "Every symbol a plan's `defadt` defines in the emitted namespace.

   `defadt` defines more than the type var: from the PascalCase name it also
   derives `<kebab>`, `<kebab>?`, `-><kebab>` (with its OWN `camel->kebab`) and
   `<Name>Malli`. Two plans whose PascalCase names differ can still collide on
   one of these (`HTTPMode` and `HttpMode` both give `http-mode`), and the later
   `defadt` then silently overwrites the earlier constructor, predicate and
   coercer. Comparing this whole set is what makes the check catch that.

   The bare constructor `<kebab>` is the one defadt symbol NOT listed. It is
   harmless to omit: `<kebab>?` is `<kebab>` with a `?` appended, so the map
   from `<kebab>` to `<kebab>?` is injective and any bare-constructor collision
   is therefore already caught through `<kebab>?`. This is \"every symbol that
   can collide\", not literally every symbol defadt interns."
  [{:keys [name]}]
  (let [kname (kebab-case name)]
    [(symbol name)
     (symbol (str kname "?"))
     (symbol (str "->" kname))
     (symbol (str name "Malli"))]))

(defn plan
  "Every ADT a domain yields, deterministically ordered.

   One plan per enum and one per real oneof, ordered by type ID and then by
   group name. Throws on a derived-name collision rather than emitting two
   types under one symbol (which would collide in the hive-dsl registry).

   LIMITATION: the collision check is PER MODULE. It compares the symbols THIS
   domain yields; it cannot see a second, independently generated ADT namespace
   loaded into the same process. The registry keys `:type-kw` by the BARE
   PascalCase name, so two modules could in principle meet there. In practice
   pascal-case folds the package into the name (`PkgAlphaThing` vs
   `PkgBetaThing`), so a cross-module collision needs near-identical package
   paths, and hive-dsl itself throws when a different owner redeclares a type
   with a different variant set. Closing the gap would mean reading every
   module's rendered namespaces, which this emitter deliberately does not do."
  [domain _opts]
  (let [plans (into []
                    (mapcat
                     (fn [[type-id definition]]
                       (let [wire-proto (get-in definition [:wire :proto])]
                         (case (:kind wire-proto)
                           :enum [(enum-plan type-id wire-proto)]
                           :message (mapv #(oneof-plan type-id wire-proto %)
                                          (sort (keys (:oneofs wire-proto))))
                           []))))
                    (sort-by key (:types domain)))
        collisions (->> plans
                        (mapcat derived-symbols)
                        frequencies
                        (keep (fn [[sym c]] (when (> c 1) sym))))]
    (when (seq collisions)
      (throw (ex-info "Derived ADT symbols collide"
                      {:error :hive-domain.emit.adt/name-collision
                       :symbols (vec (sort collisions))})))
    plans))

(defn- variant-form
  "The `defadt` variant declaration for one arm.

   An enum arm is nullary, so its variant is a bare keyword. A oneof arm keeps
   its payload as a `{:value pred}` map — a `defadt` field predicate is a plain
   symbol, so a submessage arm declares `{:value map?}` and the registry checks
   the nested schema."
  [adt-plan variant]
  (if (= :enum (:kind adt-plan))
    (:variant variant)
    [(:variant variant) {:value (:pred variant)}]))

(defn- adt-form
  "The `defadt` form for one plan."
  [adt-plan]
  (list* 'adt/defadt
         (:adt-symbol adt-plan)
         (str "Closed ADT for " (:proto-name adt-plan)
              (when (= :oneof (:kind adt-plan))
                (str " oneof " (name (:group adt-plan))))
              ".")
         (mapv #(variant-form adt-plan %) (:variants adt-plan))))

(defn domain->adt-forms
  "Every `defadt` form a domain yields, in `plan` order."
  [domain opts]
  (mapv adt-form (plan domain opts)))

(defn render
  "Source text for the ADT namespace."
  [target-ns forms]
  (str ";; Generated by hive-domain.emit.adt. Do not edit.\n"
       ";; Re-run `clojure -M:domain adt`.\n"
       "\n"
       "(ns " target-ns "\n"
       "  \"Closed hive-dsl ADTs for every enum and every REAL oneof.\n"
       "\n"
       "   One `defadt` per enum (over its non-sentinel values) and per real\n"
       "   oneof (one arm per field). Messages stay products; the synthetic oneof\n"
       "   behind a proto3 `optional` is never a sum.\"\n"
       "  (:require [hive-dsl.adt :as adt]))\n"
       "\n"
       (str/join "\n\n" (map fs/code-str forms))
       "\n"))

(defn emit-ns-source
  "Source text of the ADT namespace for a domain.

   `:namespace` is REQUIRED. There is deliberately no default: the only rule
   that decides this name is `target-namespace`, which derives `<:namespace>.adt`
   from a module's config, and a fixed fallback here would be a second, silently
   different answer to the same question."
  [domain {:keys [namespace] :as opts}]
  (when-let [missing (when-not (symbol? namespace) :namespace)]
    (throw (ex-info (str "emit-ns-source requires a :namespace symbol, got "
                         (pr-str namespace))
                    {:error :hive-domain.emit.adt/no-namespace
                     :missing missing})))
  (render namespace (domain->adt-forms domain opts)))

(defn- variant-for
  "The plan variant matching an ARM keyword (the wire key), never a variant
   keyword: a variant keyword is the domain spelling, not a wire shape."
  [adt-plan k]
  (first (filter #(= k (:arm %)) (:variants adt-plan))))

(defn- plan-in-domain!
  "Refuse a plan that is not a type of `domain`.

   `wire->adt` and `adt->wire` take the domain for exactly this reason: a plan
   from ANOTHER domain describes a different value space, and decoding or
   encoding against it would silently produce nonsense instead of failing. The
   check is by `:type-id`, which is the domain's own key for the type."
  [domain adt-plan]
  (when-not (contains? (:types domain) (:type-id adt-plan))
    (throw (ex-info "ADT plan is not a type of this domain"
                    {:error :hive-domain.emit.adt/unknown-type
                     :type-id (:type-id adt-plan)
                     :domain-id (:domain/id domain)})))
  adt-plan)

(defn- decode-enum
  "The enum ADT value of a WIRE NUMBER, or nil for a number with no variant."
  [adt-plan input]
  (when-let [v (when (number? input)
                 (first (filter #(= input (:number %)) (:variants adt-plan))))]
    {:adt/type (:type-kw adt-plan) :adt/variant (:variant v)}))

(defn- single-arm
  "The one `[arm payload]` entry of a oneof wire map, or nil unless `input` is
   a map holding exactly one key and that key is an arm of the plan."
  [adt-plan input]
  (when (and (map? input) (= 1 (count input)))
    (let [arms (set (map :arm (:variants adt-plan)))
          [entry] (seq input)]
      (when (arms (key entry)) entry))))

(defn- decode-oneof
  "The oneof ADT value of a single-arm wire map, or nil."
  [adt-plan input]
  (when-let [[arm payload] (single-arm adt-plan input)]
    (when-let [v (variant-for adt-plan arm)]
      {:adt/type (:type-kw adt-plan) :adt/variant (:variant v) :value payload})))

(defn- unknown-plan-kind
  [adt-plan _input]
  (throw (IllegalArgumentException.
          (str "No matching clause: " (:kind adt-plan)))))

(def ^:private wire-decoders
  "Plan kind -> decoder of a wire value into an ADT value (nil when the wire
   value is not a domain value)."
  {:enum decode-enum
   :oneof decode-oneof})

(defn wire->adt
  "Decode a wire value into an ADT value, or nil when it is not a domain value.

   TOTAL over its input, so a malformed wire value is REJECTED rather than
   thrown from a decoder. For an enum the input is the WIRE NUMBER: a number
   with no non-sentinel value (the wire-only zero sentinel, or an unknown future
   number) decodes to nil rather than pretending to be a business variant, and a
   numeric alias canonicalizes to the canonical spelling of its number because
   `:aliases` names it there. For a oneof the input must be a MAP with EXACTLY
   ONE arm key from the group: two arms (or none, an unknown key, a qualified
   variant keyword, or any non-map) are refused rather than decoding by hash
   order, because the group requires exactly one.

   `domain` is checked against the plan's `:type-id`, so a plan from another
   domain is refused instead of decoding into a foreign value space."
  [domain adt-plan input]
  (plan-in-domain! domain adt-plan)
  ((get wire-decoders (:kind adt-plan) unknown-plan-kind) adt-plan input))

(defn adt->wire
  "Encode an ADT value back to its wire shape.

   An enum becomes its wire number; a oneof becomes the single-entry map
   `{arm-key payload}`. The lookup is by the VARIANT keyword the ADT value
   carries, which is the domain spelling, not the wire arm key.

   `domain` is checked against the plan's `:type-id`, so a plan from another
   domain is refused rather than encoded into a foreign wire shape."
  [domain adt-plan adt]
  (plan-in-domain! domain adt-plan)
  (when-let [v (first (filter #(= (:adt/variant adt) (:variant %))
                              (:variants adt-plan)))]
    (case (:kind adt-plan)
      :enum (:number v)
      :oneof {(:arm v) (:value adt)})))

(defn target-namespace
  "Namespace the sums are emitted to.

   `<:namespace>.adt` unless the module names one under `:adt :namespace`."
  [{:keys [config]}]
  (or (get-in config [:adt :namespace])
      (symbol (str (:namespace config) ".adt"))))

(defn emit!
  "Write `module`'s ADT namespace. Returns a summary.

   Reads the emitted DomainSpec as data, so no classpath is needed; the emitted
   namespace is the only thing that requires hive-dsl."
  [module]
  (let [spec (module/read-spec module)
        target-ns (target-namespace module)
        plans (plan spec {})
        file (io/file (module/output-dir module)
                      (str (fs/namespace-path target-ns) ".cljc"))]
    {:module (:name module)
     :namespace target-ns
     :sums (count plans)
     :output-file (fs/write-text! file (render target-ns (mapv adt-form plans)))}))
