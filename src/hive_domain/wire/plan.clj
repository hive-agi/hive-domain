(ns hive-domain.wire.plan
  "What of a DomainSpec crosses a wire as JSON, as checked data.

   A DomainSpec made from proto files holds each type twice: as a neutral type
   (what a value may be) and as `:wire :proto` facts (how proto names and
   numbers it). `plan` joins the two into the one description every codec reads:
   `hive-domain.wire.json`, the test vectors and the emitted codecs of other
   languages.

     {:messages   {id {:id :name :fields [field ..]}}
      :enums      {id {:id :name :members [{:key :json} ..]
                       :zero or :unspecified, the name of number 0}}
      :operations [{:id :service :method :path :input :output} ..]}

     field  {:key    the key of the spec
             :json   the key in JSON (the json name of the field)
             :name   the name in the proto file
             :type   a wire type
             :absent what a missing key means
             :zero   the JSON that fills a missing key in, for `:zero` and
                     `:empty`}

     wire type  {:kind :int :min :max}       a JSON number without a fraction
                {:kind :int-text :min :max}  the same as decimal text (64 bits)
                {:kind :float}               a finite JSON number
                {:kind :bool}
                {:kind :text}                `:min` and `:max` when bounded
                {:kind :timestamp}           RFC 3339 text in UTC
                {:kind :enum :id}
                {:kind :message :id}
                {:kind :list :element}       `:min` and `:max` when bounded
                {:kind :map :value}          keys are text; the same bounds

     absent :zero      a scalar, or an enum with a member for number 0, without
                       presence on the wire: absent is its zero
            :empty     a list or a map: absent is empty, in a value of the spec
                       as on the wire
            :left-out  an optional field: absent is absent
            :refused   any other field: the spec requires it, and nothing
                       stands for it

   Every integer has both bounds: the narrowest of the spec, the wire kind and
   the integers a double holds exactly, since JavaScript and Elm have no other
   number. The bounds of a text count UTF-16 code units, as Clojure does.

   A type without wire facts is not on the wire and is left out. What the wire
   form cannot say is refused by an exception whose data holds an `:error` of
   the `:wire` namespace: see `refusals`."
  (:require [hive-domain.adapter.malli :as malli]
            [hive-domain.core :as domain]
            [hive-domain.emit.protocols :as protocols]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def refusals
  "Reason -> what it names: what the spec holds that has no wire form, or, in the
   last two, what a caller of a plan or of its codec asked for in vain."
  {:wire/unsupported-type "a type no JSON form is defined for"
   :wire/unsupported-constraint "a constraint not every language can check alike"
   :wire/kind-mismatch "a type of the spec that is not the type on the wire"
   :wire/empty-bounds "bounds no value of the wire kind satisfies"
   :wire/open-record "a record that admits other keys"
   :wire/sum "a choice among fields"
   :wire/oneof "an arm of a oneof, of which the wire holds one at most"
   :wire/field-mismatch "a field only the spec or only the wire has"
   :wire/optional-without-presence "an optional field whose absence the wire cannot say"
   :wire/enum-alias "two enum names for one number"
   :wire/duplicate-member "two members of an enum with one key or one proto name"
   :wire/duplicate-field "two fields of a message with one key or one json name"
   :wire/no-json-name "a field without a json name"
   :wire/invalid-name "a proto name that no proto file can hold"
   :wire/duplicate-type "two messages or enums of one proto name"
   :wire/duplicate-path "two operations of one path"
   :wire/unknown-type "a reference to a type that is not on the wire"
   :wire/endless-type "a message that requires itself"
   :wire/streaming "an operation that streams"
   :wire/nothing-on-the-wire "no message with wire facts"
   :wire/unknown-operation "an operation asked for that the plan does not have"
   :wire/unknown-message "a message asked for that the plan does not have"})

(defn- refuse!
  [reason at]
  (throw (ex-info (str "No wire form: " (get refusals reason)) (assoc at :error reason))))

(defn- check-name!
  "Refuse `name` unless it is one identifier of proto, or, when `dotted?`, several
   joined by dots."
  [name dotted? at]
  (let [pattern (if dotted?
                  #"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*"
                  #"[A-Za-z_][A-Za-z0-9_]*")]
    (when-not (and (string? name) (re-matches pattern name))
      (refuse! :wire/invalid-name (assoc at :name name)))))

;; --- wire types --------------------------------------------------------------

(def ^:private exact
  "The largest integer up to which a double holds every one."
  9007199254740991)

(def ^:private int-kinds
  "Wire kind of an integer -> how JSON holds it and the bounds it has there."
  (let [signed-32 {:kind :int :min -2147483648 :max 2147483647}
        unsigned-32 {:kind :int :min 0 :max 4294967295}
        signed-64 {:kind :int-text :min (- exact) :max exact}
        unsigned-64 {:kind :int-text :min 0 :max exact}]
    {:int32 signed-32 :sint32 signed-32 :sfixed32 signed-32
     :uint32 unsigned-32 :fixed32 unsigned-32
     :int64 signed-64 :sint64 signed-64 :sfixed64 signed-64
     :uint64 unsigned-64 :fixed64 unsigned-64}))

(def ^:private timestamp "google.protobuf.Timestamp")

(defn- bounded-int
  "The wire type of an integer: the bounds of the spec within those of `kind`."
  [type kind at]
  (let [wire (or (get int-kinds kind) (refuse! :wire/kind-mismatch at))
        low (max (:min wire) (or (:min type) (:min wire)))
        high (min (:max wire) (or (:max type) (:max wire)))]
    (when (< high low) (refuse! :wire/empty-bounds at))
    (assoc wire :min low :max high)))

(defn- size-bounds
  "The `:min` and `:max` that `type` sets on the size of a text, list or map."
  [{:keys [min max] :as type} at]
  (when (and max (< max (or min 0))) (refuse! :wire/empty-bounds at))
  (into {} (filter (comp some? val)) (select-keys type [:min :max])))

(defn- text-type
  "The wire type of a string of the spec: text, or a timestamp when that is
   what the wire holds."
  [type {:keys [kind type-name]} at]
  (when (:pattern type) (refuse! :wire/unsupported-constraint at))
  (let [bounds (size-bounds type at)]
    (cond
      (= :string kind) (assoc bounds :kind :text)
      (not= timestamp type-name) (refuse! :wire/kind-mismatch at)
      (seq bounds) (refuse! :wire/unsupported-constraint at)
      :else {:kind :timestamp})))

(defn- named-type
  "The wire type of a reference: a message or an enum that is on the wire."
  [type {:keys [kind ref]} at]
  (when-not (and (contains? #{:message :enum} kind) (= ref (:id type)))
    (refuse! :wire/kind-mismatch at))
  {:kind kind :id ref})

(defn- same-kind
  "`{:kind kind}` when the wire holds `kind` as `wire-kind`."
  [kind wire-kind at]
  (when-not (= kind wire-kind) (refuse! :wire/kind-mismatch at))
  {:kind ({:double :float} kind kind)})

(defn- single-type
  "The wire type of one value of the neutral `type`, held as `facts` say."
  [type facts at]
  (case (:kind type)
    :int (bounded-int type (:kind facts) at)
    :float (same-kind :double (:kind facts) at)
    :bool (same-kind :bool (:kind facts) at)
    :string (text-type type facts at)
    :ref (named-type type facts at)
    (refuse! :wire/unsupported-type at)))

(defn- list-type
  [type facts at]
  (when-not (= [:repeated :list] [(:label facts) (:kind type)])
    (refuse! :wire/kind-mismatch at))
  (assoc (size-bounds type at)
         :kind :list
         :element (single-type (:element type) facts at)))

(defn- map-type
  [type facts at]
  (when-not (= :map (:kind type)) (refuse! :wire/kind-mismatch at))
  (when-not (and (= {:kind :string} (:key type))
                 (= :string (get-in facts [:map :key :kind])))
    (refuse! :wire/unsupported-type at))
  (assoc (size-bounds type at)
         :kind :map
         :value (single-type (:value type) (get-in facts [:map :value]) at)))

(defn- wire-type
  [type facts at]
  (cond
    (= :map (:kind facts)) (map-type type facts at)
    (or (= :repeated (:label facts)) (= :list (:kind type))) (list-type type facts at)
    :else (single-type type facts at)))

;; --- messages ----------------------------------------------------------------

(def ^:private zeros
  "Kind of a wire type -> its zero in JSON. A message and a timestamp have none;
   the zero of an enum is its member with number 0, if it has one."
  {:int 0 :int-text "0" :float 0 :bool false :text "" :list [] :map {}})

(defn- absence
  "`:absent`, what a missing key of the field means, and the `:zero` that fills
   it in, if one does."
  [zero presence spec-presence at]
  (let [optional? (= :optional spec-presence)]
    (cond
      (= :oneof presence) (refuse! :wire/oneof at)
      (= :repeated presence) {:absent :empty :zero zero}
      (and optional? (= :explicit presence)) {:absent :left-out}
      optional? (refuse! :wire/optional-without-presence at)
      (or (= :explicit presence) (nil? zero)) {:absent :refused}
      :else {:absent :zero :zero zero})))

(defn- field-plan
  [enums facts {:keys [key type presence]} at]
  (let [wire (wire-type type facts at)
        zero (get zeros (:kind wire) (get-in enums [(:id wire) :zero]))]
    (merge {:key key
            :json (:json-name facts)
            :name (:name facts)
            :type wire}
           (absence zero (:presence facts) presence at))))

(defn- check-names!
  "Refuse the `facts` of the fields of the message `id` when two of them share a
   key or a json name, or one has no json name or no name of proto."
  [id facts]
  (doseq [{:keys [key json-name name]} facts]
    (when-not (seq json-name) (refuse! :wire/no-json-name {:type id :field key}))
    (check-name! name false {:type id :field key}))
  (doseq [name-of [:key :json-name]
          [shared fields] (group-by name-of facts)]
    (when (next fields) (refuse! :wire/duplicate-field {:type id name-of shared}))))

(defn- message-plan
  "The plan of the message `id`: its fields in the order of their numbers."
  [enums id type {:keys [fields-by-number name]}]
  (let [declared (into {} (map (juxt :key identity)) (:fields type))
        facts (vals (sort-by key fields-by-number))]
    (when-not (= :record (:kind type)) (refuse! :wire/kind-mismatch {:type id}))
    (when-not (:closed type) (refuse! :wire/open-record {:type id}))
    (when (:sums type) (refuse! :wire/sum {:type id}))
    (when-not (= (set (keys declared)) (set (map :key facts)))
      (refuse! :wire/field-mismatch {:type id}))
    (check-name! name true {:type id})
    (check-names! id facts)
    {:id id
     :name name
     :fields (mapv #(field-plan enums % (get declared (:key %))
                                {:type id :field (:key %)})
                   facts)}))

;; --- enums -------------------------------------------------------------------

(defn- enum-plan
  "The plan of the enum `id`: the members the spec admits, by proto name. The
   name of number 0 is `:zero` when it is a member, else `:unspecified`."
  [id type {:keys [name values values-by-number aliases]}]
  (when-not (= :enum (:kind type)) (refuse! :wire/kind-mismatch {:type id}))
  (when (seq aliases) (refuse! :wire/enum-alias {:type id}))
  (check-name! name true {:type id})
  (run! #(check-name! % false {:type id}) (vals values-by-number))
  (let [members (mapv (fn [member]
                        {:key member
                         :json (or (get values-by-number (get values member))
                                   (refuse! :wire/field-mismatch {:type id :member member}))})
                      (:members type))
        zero (get values-by-number 0)]
    (when-not (and (apply distinct? nil (map :key members))
                   (apply distinct? nil (map :json members)))
      (refuse! :wire/duplicate-member {:type id}))
    (cond-> {:id id :name name :members members}
      zero (assoc (if (some #(= zero (:json %)) members) :zero :unspecified) zero))))

;; --- the whole plan ----------------------------------------------------------

(defn- named-types
  "The `{:kind :id}` of every message and enum that `message` holds."
  [message]
  (->> (:fields message)
       (map :type)
       (map #(or (:element %) (:value %) %))
       (filter :id)))

(defn- check-type-names!
  "Refuse two types of one proto name: a codec finds a type by it."
  [{:keys [messages enums]}]
  (doseq [[name types] (group-by :name (mapcat vals [messages enums]))]
    (when (next types)
      (refuse! :wire/duplicate-type {:name name :types (mapv :id types)}))))

(defn- check-references!
  [{:keys [messages enums]}]
  (doseq [message (vals messages)
          {:keys [kind id]} (named-types message)]
    (when-not (contains? (if (= :enum kind) enums messages) id)
      (refuse! :wire/unknown-type {:type (:id message) :unknown id}))))

(defn- required-messages
  "The ids of the messages that no value of `message` is without: in a field it
   requires, or in a list or a map that may not be empty."
  [message]
  (keep (fn [{:keys [absent type]}]
          (let [{:keys [kind id]} (or (:element type) (:value type) type)]
            (when (and (= :message kind)
                       (or (= :refused absent) (pos? (:min type 0))))
              id)))
        (:fields message)))

(defn- check-ends!
  "Refuse a message no finite value satisfies. Message ids whose required
   messages all have a value are settled first; what is never settled is
   endless."
  [{:keys [messages]}]
  (loop [open messages]
    (let [settled (into #{}
                        (keep (fn [[id message]]
                                (when-not (some open (required-messages message)) id)))
                        open)]
      (cond
        (empty? open) nil
        (empty? settled) (refuse! :wire/endless-type {:types (vec (sort (keys open)))})
        :else (recur (reduce dissoc open settled))))))

(defn- operation-plan
  [messages service {:keys [id method input output streaming?]}]
  (let [package (namespace id)
        service-name (str package (when (seq package) ".") (:service service))
        at {:operation id}]
    (when streaming? (refuse! :wire/streaming at))
    (check-name! service-name true at)
    (check-name! method false at)
    (doseq [[side type] [[:input input] [:output output]]]
      (when-not (contains? messages type)
        (refuse! :wire/unknown-type (assoc at side type))))
    {:id id
     :service service-name
     :method method
     :path (str "/" service-name "/" method)
     :input input
     :output output}))

(defn- check-paths!
  "`operations`, unless two of them have one path: a server finds one by it."
  [operations]
  (doseq [[path same] (group-by :path operations)]
    (when (next same)
      (refuse! :wire/duplicate-path {:path path :operations (mapv :id same)})))
  operations)

(defn- operation-plans
  [spec messages]
  (->> (for [service (protocols/collect-services spec)
             method (:methods service)]
         (operation-plan messages service method))
       (sort-by :id)
       vec
       check-paths!))

(defn plan
  "The wire plan of the DomainSpec `spec`; see the namespace. Throws an
   exception whose data has one of `refusals` as `:error` when the spec holds
   something the wire form cannot say."
  [spec]
  (let [spec (domain/validate! spec)
        types (malli/types-of spec)
        facts (into (sorted-map)
                    (keep (fn [id]
                            (when-let [proto (get-in spec [:types id :wire :proto])]
                              [id proto])))
                    (keys types))
        of-kind (fn [kind plan-of]
                  (into (sorted-map)
                        (keep (fn [[id proto]]
                                (when (= kind (:kind proto))
                                  [id (plan-of id (get types id) proto)])))
                        facts))
        enums (of-kind :enum enum-plan)
        messages (of-kind :message (partial message-plan enums))
        planned {:messages messages :enums enums}]
    (when (empty? messages)
      (refuse! :wire/nothing-on-the-wire {:domain (:domain/id spec)}))
    (check-type-names! planned)
    (check-references! planned)
    (check-ends! planned)
    (assoc planned :operations (operation-plans spec messages))))

(defn- reached
  "The ids of the messages and the enums that the messages `ids` hold, at any
   depth, themselves included."
  [messages ids]
  (loop [seen #{} open (set ids)]
    (if (empty? open)
      seen
      (let [seen (into seen open)]
        (recur seen
               (into #{}
                     (comp (keep messages) (mapcat named-types) (map :id) (remove seen))
                     open))))))

(defn only
  "`plan` with the operations `ids` alone, and with the messages and enums they
   reach: what a program needs that calls or answers no other operation. Throws
   `:wire/unknown-operation` for an id that is no operation of the plan, and
   `:wire/nothing-on-the-wire` when `ids` is empty."
  [{:keys [messages enums operations]} ids]
  (when (empty? ids) (refuse! :wire/nothing-on-the-wire {:operations []}))
  (let [known (into {} (map (juxt :id identity)) operations)
        kept (mapv (fn [id]
                     (or (get known id)
                         (throw (ex-info "No such operation on the wire"
                                         {:error :wire/unknown-operation :operation id}))))
                   (sort (distinct ids)))
        needed (reached messages (mapcat (juxt :input :output) kept))
        among (fn [types] (into (sorted-map) (filter (comp needed key)) types))]
    {:messages (among messages) :enums (among enums) :operations kept}))
