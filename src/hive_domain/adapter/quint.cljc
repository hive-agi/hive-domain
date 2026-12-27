(ns hive-domain.adapter.quint
  "Quint as a projection of the neutral type algebra
   (`hive-domain.core.type`), into Quint *type* declarations.

   Pure functions returning text. One neutral type lowers to one `type <Name> =
   ...` declaration; a whole map of types lowers to one module, in dependency
   order, the refused kinds left out and listed in a header comment.

   The projection, one row per kind, every row accepted by `quint typecheck`
   (0.35.0) before it was relied on, and the accepted text kept as
   `test/fixtures/quint/type_rows.qnt`:

     int     `int`; bounds are not a type in Quint, so a type with both `:min`
             and `:max` also emits `pure val <Name>_values = (m).to(n)`
     bool    `bool`
     string  `str`; length and pattern are not expressible (see `dropped`)
     enum    a sum of one constructor per member, constructor names the type
             name then the upper camel case member, plus a `_values` set
     list    `List[T]`; an item count is not expressible (see `dropped`)
     map     `K -> V`; an entry count is not expressible (see `dropped`)
     record  `{ field: T, ... }`, field names in lower camel case
     optional field  `Option[T]`, with `type Option[a] = Some(a) | None`
             declared once per module that needs it
     sum     a sum of one constructor per variant, carrying that variant's
             type; the sum is a declared type of its own and the field holding
             it is that type, wrapped in `Option` when the sum is `:optional`
     ref     the Quint name of the referenced type
     float, bytes, any, opaque  refused

   Five facts the table had to be measured against, each a trap:

     - a lone constructor does not parse: a sum of one member leads with `|`;
     - a constructor name is a module-wide name, and two enums sharing a member
       collide, so a constructor is prefixed with its type's name;
     - `Set(...)` of constructors that carry payloads does not unify unless
       every payload has one type, so a set is emitted for enums only;
     - a negative bound needs parentheses;
     - Quint does not accept a sum, an enum or a bounded `_values` inline: in a
       field, a list element, a map key or value, or a variant, they are hoisted
       to a named declaration of their own and referred to by name.

   Everything a module defines is checked for a clash before any text is
   returned, because Quint silently accepts two record fields of one name and
   rejects a repeated type or constructor name much later, if at all.

   Refusal is by `ex-info`, never by approximation, and a type that refers to a
   refused or a recursive type is refused with the path that led there."
  (:require [clojure.string :as str]
            [hive-domain.core.type :as t]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def adapter
  "The tag of the `:adapter` this adapter names in its refusals."
  :quint)

(def option-name
  "The name of the option type, declared once per module that needs it."
  "Option")

(def option-declaration
  "The option type. Quint has no built-in option, and this is the shape the
   algebra's `:optional` lowers to."
  (str "type " option-name "[a] = Some(a) | None"))

;; --- names -------------------------------------------------------------------

(def ^:private separators
  "What a name is split on to make its parts. `_` is one, so a snake case key
   and a qualified keyword give the same camel case parts."
  #"[./_-]")

(def ^:private reserved
  "Every word the Quint 0.35.0 grammar (`Quint.g4`, read off the parser's
   `_LITERAL_NAMES` and its `reserved` rule) will not take as an identifier,
   plus the two boolean literals. Escaped with a trailing `_`, which is
   injective; the one name it can then collide with is found by the module's own
   collision check."
  #{"module" "const" "var" "assume" "val" "pure" "type" "def" "action" "run"
    "temporal" "nondet" "int" "str" "bool" "all" "any" "if" "else" "and" "or"
    "iff" "implies" "leadsTo" "match" "Set" "List" "import" "export" "from"
    "as" "invariant" "observation" "true" "false"})

(defn- escaped
  "`text`, with a trailing `_` when Quint reserves it."
  [text]
  (if (contains? reserved text) (str text "_") text))

(defn- camel
  "`parts` joined in upper camel case when `head-up?`, else in lower camel case."
  [parts head-up?]
  (let [parts (remove str/blank? parts)]
    (str (when-not head-up? (str/lower-case (first parts)))
         (str/join (map #(str (str/upper-case (subs % 0 1)) (subs % 1))
                        (if head-up? parts (rest parts)))))))

(defn- parts
  [text]
  (str/split text separators))

(defn type-name
  "The Quint type name of `id`, a qualified keyword: its parts in upper camel
   case. Distinct ids give distinct names, and `module-text` refuses a collision
   rather than merging two types."
  [id]
  (escaped (camel (parts (str (namespace id) "/" (name id))) true)))

(defn- field-name
  "The Quint field name of a field key: lower camel case."
  [key]
  (escaped (camel (parts (name key)) false)))

(defn- values-name
  [name]
  (str name "_values"))

(defn- constructor
  "The constructor for `member` of the type called `type-name`."
  [type-name member]
  (escaped (str type-name (camel (parts (name member)) true))))

(defn- sum-name
  "The type name of the `index`-th of `total` sums of `record-name`."
  [record-name index total]
  (str record-name "Variant" (when (< 1 total) (inc index))))

(defn- sum-constructor
  "The constructor for `variant` of the sum called `sum-name`."
  [sum-name variant]
  (escaped (str sum-name (camel (parts (name variant)) true))))

(defn- sum-field-name
  "The field a record holds a sum under: its variants joined, in lower camel
   case. A sum's variants are fields of the record, but the record carries the
   sum instead of them, so they never appear as fields of their own."
  [sum]
  (escaped (camel (mapcat #(parts (name %)) (:variants sum)) false)))

(defn- hoisted-name
  "The name of the declaration a nested type is hoisted to: `prefix`, the name
   of the declaration it was found in, then the position that led there."
  [prefix position]
  (escaped (str prefix (camel (parts (name position)) true))))

(defn- identifier
  "`text` as a Quint module identifier: the characters Quint accepts, and a
   leading letter."
  [text]
  (let [cleaned (escaped (str/replace text #"[^A-Za-z0-9_]" "_"))]
    (if (re-matches #"[A-Za-z_].*" cleaned) cleaned (str "_" cleaned))))

;; --- refusal -----------------------------------------------------------------

(defn- refuse
  [reason message path data]
  (throw (ex-info message (merge {:reason reason :adapter adapter
                                  :path (vec path)} data))))

(defn- cannot-lower
  "Throw the refusal of `kind` at `path`."
  [kind path]
  (refuse :cannot-lower (str "Quint cannot lower " (pr-str kind)) path
          {:kind kind}))

(defn- unknown-ref
  [id path]
  (refuse :unknown-ref (str "Quint has no declaration for " id) path {:ref id}))

;; --- dropped constraints -----------------------------------------------------

(declare dropped-at)

(defn- one-dropped
  [path constraint value]
  {:path (vec path) :constraint constraint :value value})

(defn- dropped-field
  [path field]
  (into (dropped-at (conj path :fields (:key field)) (:type field))
        (when-let [kept (:opaque field)]
          [(one-dropped (conj path :fields (:key field) :opaque)
                        :field-opaque kept)])))

(defn- size-dropped
  "The item count bounds of a list or a map, which a Quint `List` or map
   type cannot carry."
  [path type]
  (if (some #(contains? type %) [:min :max])
    [(one-dropped path :size (select-keys type [:min :max]))]
    []))

(defn- dropped-at
  [path type]
  (case (:kind type)
    :string (into []
                  (keep (fn [constraint]
                          (when (contains? type constraint)
                            (one-dropped path constraint (get type constraint)))))
                  [:min :max :pattern])
    :int (if (= 1 (count (filter #(contains? type %) [:min :max])))
           [(one-dropped path :bound (select-keys type [:min :max]))]
           [])
    :record (into (if (:closed type) [] [(one-dropped path :closed false)])
                  (mapcat #(dropped-field path %) (:fields type)))
    :list (into (size-dropped path type) (dropped-at (conj path :element) (:element type)))
    :map (-> (size-dropped path type)
             (into (dropped-at (conj path :key) (:key type)))
             (into (dropped-at (conj path :value) (:value type))))
    []))

(defn dropped
  "The constraints `type` carries that a Quint type cannot, each with the `:path`
   that leads to it, the `:constraint` it is and its `:value`.

   Dropped, not refused: the type still lowers, the constraint does not travel.
   A string length or pattern is one, so is a list or map item count
   (`:size`), and so is an integer bound with only one side, which a `_values` range cannot express. Also dropped: `:closed false`,
   since a Quint record is always exact, and a field's kept `:opaque` form,
   which is another adapter's.

   A two-sided integer bound is *not* dropped: it is carried, at any depth, as a
   hoisted type with its `_values`."
  [type]
  (dropped-at [] type))

;; --- lower -------------------------------------------------------------------

(defn- bounded
  "The rectangle a two-sided bound declares, over parenthesised bounds."
  [{:keys [min max]}]
  (str "(" min ").to(" max ")"))

(defn- hoistable?
  "True for a type Quint only accepts as a declaration of its own, so one that
   must be hoisted when it is not the top-level type of a declaration."
  [type]
  (case (:kind type)
    (:enum :sum) true
    :int (and (contains? type :min) (contains? type :max))
    false))

(defn- enum-body
  "The declaration and the `_values` of the enum called `name`."
  [name type]
  (let [members (map #(constructor name %) (:members type))]
    [(str "type " name " = " (when (= 1 (count members)) "| ")
          (str/join " | " members))
     (str "pure val " (values-name name) " = Set(" (str/join ", " members) ")")]))

(defn- int-body
  "The declaration and, with both bounds, the `_values` of the int called `name`."
  [name type]
  (cond-> [(str "type " name " = int")]
    (and (contains? type :min) (contains? type :max))
    (conj (str "pure val " (values-name name) " = " (bounded type)))))

(declare lower-at)

(defn- lower-child
  "The text of `child`, found at `position` under the declaration prefix
   `prefix`, addressed under `path`: hoisted to a declaration named after the
   whole prefix when Quint cannot take it inline, else lowered in place."
  [path prefix position state child]
  (if (hoistable? child)
    (let [name (hoisted-name prefix position)]
      (do (swap! state conj {:name name :type child :path path}) name))
    (lower-at path (hoisted-name prefix position) state child)))

(defn- lower-field
  [path prefix state {:keys [key type presence]}]
  (let [inner (lower-child (conj path :fields key) prefix key state type)]
    (str (field-name key) ": "
         (if (= :optional presence) (str option-name "[" inner "]") inner))))

(defn- lower-record
  [path prefix state type]
  (str "{ "
       (str/join ", " (map #(lower-field path prefix state %) (:fields type)))
       " }"))

(defn- lower-at
  "The Quint text of `type`, addressed under `path`, `prefix` naming what it
   hoists and `state` collecting the hoisted declarations."
  [path prefix state type]
  (case (:kind type)
    :int "int"
    :bool "bool"
    :string "str"
    :list (str "List["
               (lower-child (conj path :element) prefix :element state
                            (:element type))
               "]")
    :map (str (lower-child (conj path :key) prefix :key state (:key type))
              " -> "
              (lower-child (conj path :value) prefix :value state (:value type)))
    :record (lower-record path prefix state type)
    :enum (str/join " | " (map #(constructor "" %) (:members type)))
    :sum (str/join " | " (map #(constructor "" %) (:variants type)))
    :ref (type-name (:id type))
    (cannot-lower (:kind type) path)))

(defn lower-type
  "The Quint type text of the neutral type `type`.

   Throws :hive-domain.adapter.quint/not-a-type for a value that is not a
   neutral type, and :hive-domain.adapter.quint/cannot-lower, carrying
   `{:reason :cannot-lower :kind :path :adapter :quint}`, for a kind Quint
   cannot express.

   A sum, an enum and a two-sided bounded int are written here as inline text,
   which Quint accepts only as a whole declaration body; `declaration` is what
   places them."
  [type]
  (when-let [problem (t/explain type)]
    (throw (ex-info "Not a neutral type"
                    {:reason :not-a-type :adapter adapter :explain problem})))
  (lower-at [] "Value" (atom []) type))

;; --- declaration -------------------------------------------------------------

(defn- variant-type
  [sum variant]
  (:type (first (filter #(= variant (:key %)) (:fields-of sum)))))

(defn- sum-declaration
  "The declaration of the sum called `name`, each constructor carrying the type
   of the variant it names."
  [path name state sum]
  (str "type " name " = " (when (= 1 (count (:variants sum))) "| ")
       (str/join " | "
                 (map (fn [variant]
                        (str (sum-constructor name variant)
                             "(" (lower-child path name variant state
                                              (variant-type sum variant))
                             ")"))
                      (:variants sum)))))

(defn- gather-sums
  "The record `type` plus, per sum, the fields its variants name and the field
   the record holds the sum under."
  [type]
  (assoc type :sums-held
         (mapv (fn [sum]
                 (assoc sum
                        :field (sum-field-name sum)
                        :fields-of (filterv #(contains? (set (:variants sum))
                                                       (:key %))
                                            (:fields type))))
               (:sums type))))

(defn- lower-sum-field
  [name index total sum]
  (let [wrapped (sum-name name index total)]
    (str (sum-field-name sum) ": "
         (if (= :optional (:presence sum)) (str option-name "[" wrapped "]")
             wrapped))))

(defn- record-fields
  [path name state type]
  (let [sums (:sums-held type)
        at (into {}
                 (map-indexed (fn [index sum]
                                [(:key (first (:fields-of sum)))
                                 (lower-sum-field name index (count sums) sum)])
                              sums))
        held (into #{} (mapcat :variants sums))]
    (str/join ", "
              (keep (fn [field]
                      (if-let [sum-field (get at (:key field))]
                        sum-field
                        (when-not (contains? held (:key field))
                          (lower-field path name state field))))
                    (:fields type)))))

(defn- declaration-of
  "The declarations of one `{name type}` a type hoisted, each as a line: what it
   hoists in turn first, then its own."
  [{:keys [name type path]}]
  (let [state (atom [])]
    (into (mapcat declaration-of @state)
          (case (:kind type)
            :enum (enum-body name type)
            :int (int-body name type)
            [(str "type " name " = " (lower-at path name state type))]))))

(defn- declarations-at
  "The declarations of `type`, which is declared for `id`, addressed under
   `path`: its sums first, then whatever its fields hoist, then itself."
  [path type id]
  (let [name (type-name id)
        state (atom [])]
    (case (:kind type)
      :record (let [{:keys [sums sums-held]} (gather-sums type)
                    sums (mapv #(sum-declaration path (sum-name name
                                                                (.indexOf sums-held %)
                                                                (count sums))
                                                 state %)
                               sums-held)
                    fields (record-fields path name state
                                          (assoc type :sums-held sums-held))]
                (into (into (mapcat declaration-of @state) sums)
                      [(str "type " name " = { " fields " }")]))
      :enum (enum-body name type)
      :int (int-body name type)
      (let [text (str "type " name " = " (lower-at path name state type))]
        (into (mapcat declaration-of @state) [text])))))

(defn- lines*
  "Every declaration line in `x`, nested or flat, in order."
  [x]
  (cond (string? x) [x]
        (nil? x) []
        :else (mapcat lines* x)))

(defn declaration
  "The Quint declarations of the neutral type of `id`: `type <Name> = ...`, the
   `_values` definition a bounded integer or an enum carries, and anything the
   type hoists, each after what it needs.

   Throws as `lower-type` does."
  [id type]
  (when-let [problem (t/explain type)]
    (throw (ex-info "Not a neutral type"
                    {:reason :not-a-type :adapter adapter :explain problem})))
  (str/join "\n" (lines* (declarations-at [] type id))))

;; --- the reference graph -----------------------------------------------------

(declare refs-of)

(defn- refs-in
  [type]
  (case (:kind type)
    :record (into #{} (mapcat #(refs-of (:type %))) (:fields type))
    :list (refs-of (:element type))
    :map (into (refs-of (:key type)) (refs-of (:value type)))
    :ref #{(:id type)}
    #{}))

(defn- refs-of
  "The type ids `type` refers to."
  [type]
  (refs-in type))

(defn- dependency-order
  "`ids` ordered so that a type comes after the types it refers to, in id order
   among the types free at the same moment."
  [types ids]
  (let [deps (into {} (map (fn [id] [id (into #{} (filter (set ids))
                                              (refs-of (get types id)))]))
                   ids)]
    (loop [remaining (seq ids) done #{} order []]
      (if-not remaining
        (into order (remove done) ids)
        (let [ready (filter #(every? done (disj (get deps %) %)) remaining)]
          (if (seq ready)
            (recur (remove (set ready) remaining) (into done ready)
                   (into order ready))
            (recur nil done order)))))))

(defn- reaches-self?
  "True when `id` refers to itself through `refs`."
  [refs id]
  (letfn [(walk [seen n]
            (boolean (some true? (map (fn [m]
                                        (if (= m id) true
                                            (when-not (seen m)
                                              (walk (conj seen m) m))))
                                      (get refs n)))))]
    (walk #{id} id)))

(defn- cycles
  "`{id exception}` for every id on a reference cycle and every id that reaches
   one. Quint has no recursive type alias (QNT099), so neither can be declared."
  [types]
  (let [refs (into {} (map (fn [[id type]] [id (into #{} (filter types)
                                                     (refs-of type))]))
                   types)
        looped (into #{} (filter #(reaches-self? refs %)) (keys types))]
    (into {}
          (keep (fn [id]
                  (when (some (fn [n] (or (contains? looped n) (reaches-self? refs n)))
                              (conj (get refs id #{}) id))
                    [id (ex-info "Quint has no recursive type alias"
                                 {:reason :recursive :adapter adapter
                                  :cycle (vec (sort (conj looped id)))})])))
          (keys types))))

;; --- a module ----------------------------------------------------------------

(defn- direct-refusals
  "`{id exception}` for the ids `module-text` cannot declare: the kinds Quint
   cannot lower, an unknown `:ref`, and a reference cycle."
  [types]
  (let [direct (into {}
                     (keep (fn [[id type]]
                             (try (declaration id type) nil
                                  (catch clojure.lang.ExceptionInfo e
                                    (when (#{:cannot-lower :unknown-ref}
                                           (:reason (ex-data e)))
                                      [id e])))))
                     types)
        refs-out (into {} (keep (fn [[id type]]
                                  (let [gone (into #{} (remove types) (refs-of type))]
                                    (when (seq gone)
                                      (let [path (first (filter #(= % (first gone))
                                                                (refs-of type)))]
                                        [id (ex-info "Refers to an undeclared type"
                                                     {:reason :unknown-ref
                                                      :adapter adapter
                                                      :ref path})]))))
                                types))]
    (merge direct refs-out (cycles types))))

(defn- refusals
  "`{id exception}` for every id that cannot be declared: those of
   `direct-refusals`, then those referring to a refused type, round by round."
  [types]
  (let [direct (direct-refusals types)]
    (loop [refused direct]
      (let [more (into refused
                       (keep (fn [[id type]]
                               (when-not (contains? refused id)
                                 (let [gone (into #{} (filter refused) (refs-of type))]
                                   (when (seq gone)
                                     [id (ex-info "Refers to a refused type"
                                                  {:reason :depends-on-refused
                                                   :adapter adapter
                                                   :on (vec (sort gone))})])))))
                       types)]
        (if (= more refused) refused (recur more))))))

(defn- refusal-comment
  [id failure]
  (let [{:keys [kind path on ref cycle]} (ex-data failure)]
    (str "//   " id (when kind (str " -- " (name kind)))
         (when ref (str " " ref))
         (when (seq path) (str ", under " (str/join " " (map str path))))
         (when (seq cycle) (str ", on a cycle with " (str/join ", " cycle)))
         (when (seq on) (str ", which refers to refused " (str/join ", " on))))))

(def ^:private constructor-pattern
  "A constructor as it appears in a declaration: a capitalised name, alone or
   before its payload."
  #"([A-Z][A-Za-z0-9_]*)(?=\(| |$)")

(defn- name-owner
  "`{name #{id}}` for every name one type's declarations define: its types, its
   `_values` and, for a sum or an enum, its constructors."
  [id lines]
  (reduce (fn [owners line]
            (if-let [[_ kind name body] (re-find #"^(type|pure val) ([A-Za-z0-9_]+)(?: = (.*))?"
                                                 line)]
              (let [owners (update owners name (fnil conj #{}) id)]
                (if (and (= "type" kind) body (str/includes? body "|"))
                  (reduce (fn [owners [_ constructor]]
                            (update owners constructor (fnil conj #{}) id))
                          owners (re-seq constructor-pattern body))
                  owners))
              owners))
          {} lines))

(defn- merge-owners
  "The owner maps in `owners` merged, the ids of one name brought together."
  [owners]
  (reduce (fn [merged one]
            (reduce (fn [merged [name ids]]
                      (update merged name (fnil into #{}) ids))
                    merged one))
          {} owners))

(defn- collide!
  "Throw when any name the module defines is defined twice."
  [owners]
  (when-let [[name ids] (first (sort-by key (filter (fn [[_ ids]]
                                                      (< 1 (count ids)))
                                                    owners)))]
    (refuse :name-collision
            (str "Two declarations share the Quint name " name)
            [] {:name name :ids (vec (sort ids))})))

(defn- field-names
  "The Quint field names of `type` at its top level: the fields no sum holds,
   then one per sum."
  [type]
  (let [sums (:sums type)
        held (into #{} (mapcat :variants) sums)]
    (into (mapv #(field-name (:key %))
                (remove #(contains? held (:key %)) (:fields type)))
          (map sum-field-name sums))))

(defn- collide-fields!
  "Throw when two fields of `type` share a Quint field name: Quint accepts the
   duplicate and silently loses one."
  [id type]
  (when-let [[name n] (first (filter (fn [[_ n]] (< 1 n))
                                     (frequencies (field-names type))))]
    (refuse :field-name-collision
            (str "Two fields of " id " share the Quint name " name)
            [] {:name name :id id})))

(defn module-text
  "One Quint module called `module-name` declaring the neutral types of `types`,
   a map of id to neutral type.

   The declarations come in dependency order. A type Quint cannot lower is left
   out, and so is every type that refers to one and every type on a reference
   cycle, each listed in a comment at the top with the kind refused and the path
   that led there. `Option` is declared when a declaration uses it.

   Two ids that would give one Quint name, two fields of one Quint field name,
   and two declarations of any sort that would share a name are refused."
  [module-name types]
  (doseq [[id type] types] (collide-fields! id type))
  (let [refused (refusals types)
        kept (remove #(contains? refused %) (keys types))
        decls (into {} (map (fn [id] [id (lines* (declarations-at []
                                                               (get types id) id))]))
                    kept)
        order (dependency-order types kept)]
    (collide! (merge-owners (mapv (fn [id] (name-owner id (decls id))) kept)))
    (let [body (map decls order)]
      (str "// Generated from the neutral type algebra of hive-domain.\n"
           "// Do not edit: regenerate from the Proto source.\n"
           (when (seq refused)
             (str "//\n"
                  "// Left out, because a Quint type cannot carry them:\n"
                  (str/join "\n" (map (fn [[id failure]] (refusal-comment id failure))
                                      (sort-by (comp str key) refused)))
                  "\n"))
           "\n"
           "module " (identifier module-name) " {\n"
           (when (some #(str/includes? % (str option-name "[")) (apply concat (vals decls)))
             (str "  " option-declaration "\n\n"))
           (str/join "\n\n" (map #(str/join "\n" (map (fn [line] (str "  " line)) %))
                                 body))
           "\n}\n"))))
