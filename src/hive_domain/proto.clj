(ns hive-domain.proto
  "Compile Proto3 descriptors into portable DomainSpec source and editor config."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [hive-domain.core :as domain]
            [hive-domain.fs :as fs]
            [hive-domain.proto.behaviour :as behaviour]
            [hive-domain.proto.oneof :as oneof]
            [hive-domain.proto.options :as options]
            [hive-domain.proto.refinement :as refinement]
            [hive-domain.check-machine :as check-machine]
            [hive-domain.schema :as schema]
            [hive-domain.adapter.malli :as malli]
            [hive-domain.core.type :as t]
            [hive-domain.proto.type :as ptype]
            [hive-domain.proto.validate :as validate]
            [hive-domain.emit.glue :as emit-glue])
  (:import [com.google.protobuf
            DescriptorProtos$DescriptorProto
            DescriptorProtos$EnumDescriptorProto
            DescriptorProtos$FieldDescriptorProto
            DescriptorProtos$FileDescriptorProto
            DescriptorProtos$FileDescriptorSet]
           [java.io File]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]
           [com.google.protobuf ByteString]
           [com.google.protobuf DescriptorProtos$FieldOptions]
           [com.google.protobuf DescriptorProtos$OneofDescriptorProto]
           [com.google.protobuf DescriptorProtos$DescriptorProto$ReservedRange]
           [com.google.protobuf DescriptorProtos$EnumDescriptorProto$EnumReservedRange]
           [com.google.protobuf DescriptorProtos$EnumValueDescriptorProto]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- kebab-case [value]
  (-> (str value)
      (str/replace #"([a-z0-9])([A-Z])" "$1-$2")
      (str/replace #"[_\s.]+" "-")
      str/lower-case))

(defn- screaming-snake [value]
  (-> (str value)
      (str/replace #"([a-z0-9])([A-Z])" "$1_$2")
      (str/replace #"[-\s.]+" "_")
      str/upper-case))

(defn- full-name [package names]
  (str "."
       (str/join "." (if (str/blank? package)
                       names
                       (cons package names)))))

(defn- type-id [package names]
  (keyword package (kebab-case (str/join "-" names))))

(defn- strict-assoc [m key value kind]
  (when (contains? m key)
    (throw (ex-info (str "Duplicate Proto " (name kind))
                    {:error :hive-domain.proto/duplicate
                     :kind kind
                     :key key})))
  (assoc m key value))

(declare message-nodes)

(defn- enum-node
  [file package parents ^DescriptorProtos$EnumDescriptorProto descriptor]
  (let [names (conj (vec parents) (.getName descriptor))]
    {:kind :enum
     :file (.getName ^DescriptorProtos$FileDescriptorProto file)
     :package package
     :names names
     :full-name (full-name package names)
     :id (type-id package names)
     :descriptor descriptor}))

(defn- message-node
  [file package parents ^DescriptorProtos$DescriptorProto descriptor]
  (let [names (conj (vec parents) (.getName descriptor))]
    {:kind :message
     :file (.getName ^DescriptorProtos$FileDescriptorProto file)
     :package package
     :names names
     :full-name (full-name package names)
     :id (type-id package names)
     :syntax (.getSyntax file)
     :map-entry? (.getMapEntry (.getOptions descriptor))
     :descriptor descriptor}))

(defn- message-nodes
  [file package parents ^DescriptorProtos$DescriptorProto descriptor]
  (let [node (message-node file package parents descriptor)
        names (:names node)]
    (concat
     [node]
     (map #(enum-node file package names %)
          (.getEnumTypeList descriptor))
     (mapcat #(message-nodes file package names %)
             (.getNestedTypeList descriptor)))))

(defn- file-nodes
  [^DescriptorProtos$FileDescriptorProto file]
  (let [package (.getPackage file)]
    (concat
     (map #(enum-node file package [] %) (.getEnumTypeList file))
     (mapcat #(message-nodes file package [] %) (.getMessageTypeList file)))))

(defn- descriptor-index [files]
  (reduce
   (fn [index node]
     (strict-assoc index (:full-name node) node :type-name))
   {}
   (mapcat file-nodes files)))


(def ^:private schema-option-number
  "Field number of hive.domain.v1.domain_schema in hive/domain/v1/options.proto."
  50001)

(def ^:private properties-option-number
  "Field number of hive.domain.v1.domain_properties."
  50002)

(defn- field-option-override
  "The override a field declares through custom options, or nil."
  [^DescriptorProtos$FieldDescriptorProto field]
  (let [options (.getOptions field)
        schema (options/unknown-utf8 options schema-option-number)
        properties (options/unknown-utf8 options properties-option-number)]
    (when (or schema properties)
      (cond-> {}
        schema (assoc :schema (edn/read-string schema))
        properties (assoc :properties (edn/read-string properties))))))

(defn- proto-overrides
  "Overrides declared on the contract itself, in the shape of the config ones."
  [index]
  (into {}
        (keep (fn [node]
                (when (and (= :message (:kind node)) (not (:map-entry? node)))
                  (let [fields
                        (into {}
                              (keep (fn [^DescriptorProtos$FieldDescriptorProto field]
                                      (when-let [declared (field-option-override field)]
                                        [(keyword (kebab-case (.getName field)))
                                         declared])))
                              (.getFieldList ^DescriptorProtos$DescriptorProto
                                             (:descriptor node)))]
                    (when (seq fields) [(:id node) fields])))))
        (vals index)))

(defn- merge-overrides
  "Fold the contract's own field overrides into `config`, which wins per field."
  [declared-fields config]
  (assoc config :fields (merge-with merge declared-fields (:fields config))))

;; --- lossless wire facts ----------------------------------------------------
;; The product view above (key -> field number) is what consumers validate
;; against. These tables keep the facts it necessarily drops, ADDITIVELY under
;; `:wire :proto`: the effective JSON name, the wire kind and referenced type,
;; the real oneof a field belongs to, and the reserved numbers and names.
;; Stable identities stay the fully qualified type name and the field number.

(defn- json-name
  "Effective JSON name: the explicit `json_name` option when declared, else
   the lowerCamelCase name Proto derives from the field name.

   Only the first character of each later segment is upper-cased; the rest
   keeps its case, so `user_ID` gives `userID` (as protoc does), not `userId`."
  [^DescriptorProtos$FieldDescriptorProto field]
  (let [declared (.getJsonName field)]
    (if (str/blank? declared)
      (let [[head & tail] (str/split (.getName field) #"_")
            upper-first (fn [segment]
                          (if (str/blank? segment)
                            segment
                            (str (str/upper-case (subs segment 0 1))
                                 (subs segment 1))))]
        (str head (apply str (map upper-first tail))))
      declared)))

(defn- proto-field-kind
  "The wire kind of a field: a scalar keyword, or :message / :enum / :map for
   a named reference. `index` resolves what the reference really is."
  [index ^DescriptorProtos$FieldDescriptorProto field]
  (let [kind (:kind (ptype/field-type field))]
    (if (and (= :message kind) (:map-entry? (get index (.getTypeName field))))
      :map
      kind)))


(defn- proto-field
  "One field's lossless wire facts, keyed by field number."
  [index ^DescriptorProtos$FieldDescriptorProto field group syntax]
  (let [kind (proto-field-kind index field)
        named? (contains? #{:message :enum} kind)
        ref-detail (fn [^DescriptorProtos$FieldDescriptorProto f]
                     (let [k (proto-field-kind index f)]
                       {:kind k
                        :type-name (when (contains? #{:message :enum} k)
                                     (subs (.getTypeName f) 1))
                        :ref (when (contains? #{:message :enum} k)
                               (:id (get index (.getTypeName f))))}))]
    (cond->
     {:name (.getName field)
      :json-name (json-name field)
      :key (keyword (kebab-case (.getName field)))
      :kind kind
      :type-name (when named? (subs (.getTypeName field) 1))
      :ref (when named? (:id (get index (.getTypeName field))))
      :label (case (str (.getLabel field))
               "LABEL_REPEATED" :repeated
               "LABEL_REQUIRED" :required
               "LABEL_OPTIONAL" :optional)
      :presence (validate/presence-of field group syntax)
      :group group}
      (= :map kind)
      (assoc :map
             (let [[key-field value-field]
                   (.getFieldList ^DescriptorProtos$DescriptorProto
                                  (:descriptor (get index (.getTypeName field))))]
               {:key (ref-detail key-field)
                :value (ref-detail value-field)})))))

(defn- oneof-fields
  "The fields belonging to the oneof at `oneof-index`, in declaration order."
  [^DescriptorProtos$DescriptorProto descriptor oneof-index]
  (filterv (fn [^DescriptorProtos$FieldDescriptorProto field]
             (and (.hasOneofIndex field)
                  (= oneof-index (.getOneofIndex field))))
           (.getFieldList descriptor)))

(defn- real-oneof?
  "True for a real oneof, false for the synthetic one that a proto3 `optional`
   field carries (a single member that is proto3_optional)."
  [^DescriptorProtos$DescriptorProto descriptor oneof-index]
  (let [members (oneof-fields descriptor oneof-index)]
    (not (and (= 1 (count members))
              (.getProto3Optional ^DescriptorProtos$FieldDescriptorProto
                                  (first members))))))

(defn- oneof-name
  [^DescriptorProtos$DescriptorProto descriptor oneof-index]
  (.getName ^DescriptorProtos$OneofDescriptorProto
            (nth (.getOneofDeclList descriptor) oneof-index)))

(defn- oneof-key
  [^DescriptorProtos$DescriptorProto descriptor oneof-index]
  (keyword (kebab-case (oneof-name descriptor oneof-index))))

(defn- wire-oneofs
  "`{group-key [arm-keys in DECLARATION order]}` for the descriptor's REAL
   oneofs, beside `:oneof-names` `{group-key source-name}`.

   Arms are in declaration order; the two orders coincide in this fixture,
   which declares its arms consecutively. `:fields-by-number` is the
   authoritative number-ordered view. The synthetic oneof behind each proto3
   `optional` is excluded, so a real group is never confused with a single
   optional field."
  [^DescriptorProtos$DescriptorProto descriptor]
  (reduce
   (fn [acc oneof-index]
     (if (real-oneof? descriptor oneof-index)
       (strict-assoc acc
                     (oneof-key descriptor oneof-index)
                     (mapv #(keyword (kebab-case (.getName ^DescriptorProtos$FieldDescriptorProto %)))
                           (oneof-fields descriptor oneof-index))
                     :oneof-key)
       acc))
   (sorted-map)
   (range (count (.getOneofDeclList descriptor)))))

(defn- wire-oneof-names
  "`{group-key source-name}` for the descriptor's REAL oneofs, so a key that
   kebab-casing changed (or that collides) can still be traced to its source."
  [^DescriptorProtos$DescriptorProto descriptor]
  (into (sorted-map)
        (keep-indexed
         (fn [oneof-index _oneof]
           (when (real-oneof? descriptor oneof-index)
             [(oneof-key descriptor oneof-index)
              (oneof-name descriptor oneof-index)])))
        (.getOneofDeclList descriptor)))

(defn- wire-field-index
  "Field number -> {:name :json-name :key :kind :type-name :ref :label :presence
   :group} for every field of a message. `:type-name` is the fully qualified
   Proto type name for a message or enum field (nil for a scalar), recorded even
   when the type is not in `index` (a well-known type); `:ref` is the domain id
   only when the type IS indexed. `:group` names the real oneof the field is an
   arm of, or nil. `syntax` is the file's syntax, deciding presence."
  [index ^DescriptorProtos$DescriptorProto descriptor syntax]
  (let [group-of (fn [^DescriptorProtos$FieldDescriptorProto field]
                   (when (.hasOneofIndex field)
                     (let [oneof-index (.getOneofIndex field)]
                       (when (real-oneof? descriptor oneof-index)
                         (oneof-key descriptor oneof-index)))))]
    (into (sorted-map)
          (map (fn [field]
                 [(.getNumber ^DescriptorProtos$FieldDescriptorProto field)
                  (proto-field index field (group-of field) syntax)]))
          (.getFieldList descriptor))))

(defn- reserved-numbers
  "The set of SINGLE reserved numbers, i.e. the `ranges` entries whose `:start`
   and `:end` are equal (each `{:start :end}` carries an INCLUSIVE end).

   A range spanning more than one number is NEVER expanded here: `reserved 1000
   to max;` covers ~537M numbers on a message (and `reserved 100 to max;` ~2.1B
   on an enum), so materializing that set is what made `transpile!` hang. A wide
   range stays in `:reserved-ranges`, which `hive-domain.core/wire-errors` tests
   field-number membership against directly."
  [ranges]
  (into #{}
        (comp (filter (fn [{:keys [start end]}] (= start end)))
              (map :start))
        ranges))

(defn- message-reserved-ranges
  "One `{:start :end}` per reserved range declared on a message, in declaration
   order, with an INCLUSIVE end. `DescriptorProto.ReservedRange.end` is
   EXCLUSIVE (`reserved 2` is `{:start 2 :end 3}`), so the end is decremented to
   the shared convention a single number is `{:start n :end n}`.

   A wide range is kept WHOLE (`reserved 1000 to max;` is `{:start 1000 :end
   536870911}`) and is never expanded; only a single number reaches `:reserved`."
  [^DescriptorProtos$DescriptorProto descriptor]
  (mapv (fn [^DescriptorProtos$DescriptorProto$ReservedRange range]
          {:start (.getStart range) :end (dec (.getEnd range))})
        (.getReservedRangeList descriptor)))

(defn- enum-reserved-ranges
  "One `{:start :end}` per reserved range declared on an enum, in declaration
   order, with an INCLUSIVE end (`EnumDescriptorProto.EnumReservedRange.end` is
   already inclusive).

   A wide range is kept WHOLE (`reserved 100 to max;` is `{:start 100 :end
   2147483647}`) and is never expanded; only a single number reaches `:reserved`."
  [^DescriptorProtos$EnumDescriptorProto descriptor]
  (mapv (fn [^DescriptorProtos$EnumDescriptorProto$EnumReservedRange range]
          {:start (.getStart range) :end (.getEnd range)})
        (.getReservedRangeList descriptor)))

(defn- enum-aliases
  "For each enum number with more than one spelling, the canonical (first
   declared) name and the other wire names that resolve to the same number."
  [all]
  (into (sorted-map)
        (keep (fn [[_ values]]
                (when (> (count values) 1)
                  (let [[canonical & others] values]
                    [(:key canonical)
                     {:number (:number canonical)
                      :canonical (:name canonical)
                      :aliases (mapv :name others)
                      :keys (mapv :key others)}]))))
        (group-by :number all)))

(defn- message-type
  [index overrides policy node]
  (let [descriptor ^DescriptorProtos$DescriptorProto (:descriptor node)
        fields (sort-by #(.getNumber ^DescriptorProtos$FieldDescriptorProto %)
                        (.getFieldList descriptor))
        field-key (fn [^DescriptorProtos$FieldDescriptorProto field]
                    (keyword (kebab-case (.getName field))))
        oneofs (wire-oneofs descriptor)
        oneof-names (wire-oneof-names descriptor)
        reserved-ranges (message-reserved-ranges descriptor)
        reserved-numbers (reserved-numbers reserved-ranges)
        reserved-names (vec (.getReservedNameList descriptor))]
    (validate/no-message-rules! descriptor (:id node)
                                #(oneof-key descriptor %))
    {:schema
     (malli/lower (ptype/message-type index overrides policy (:id node)
                                      (map (juxt field-key identity) fields)
                                      oneofs (:syntax node)))
     :wire
     {:proto
      (array-map
       :kind :message
       :file (:file node)
       :package (:package node)
       :name (subs (:full-name node) 1)
       :fields (into (sorted-map)
                     (map (fn [^DescriptorProtos$FieldDescriptorProto field]
                            [(field-key field) (.getNumber field)]))
                     fields)
       :fields-by-number (wire-field-index index descriptor (:syntax node))
       :oneofs oneofs
       :oneof-names oneof-names
       :reserved reserved-numbers
       :reserved-ranges reserved-ranges
       :reserved-names reserved-names)}}))

(defn- enum-key
  [enum-name value-name]
  (let [prefix (str (screaming-snake enum-name) "_")
        local (if (str/starts-with? value-name prefix)
                (subs value-name (count prefix))
                value-name)]
    (keyword (kebab-case local))))

(defn- selected-enum-values
  [node]
  (let [descriptor ^DescriptorProtos$EnumDescriptorProto (:descriptor node)
        enum-name (.getName descriptor)
        all-values
        (mapv (fn [value]
                {:key (enum-key enum-name (.getName value))
                 :number (.getNumber value)
                 :name (.getName value)})
              (.getValueList descriptor))
        domain-values
        (filterv (fn [{:keys [number name]}]
                   (not (and (zero? number)
                             (str/ends-with? name "_UNSPECIFIED"))))
                 all-values)]
    {:all all-values
     :domain (if (seq domain-values) domain-values all-values)}))

(defn- enum-type
  [node]
  (let [{:keys [all domain]} (selected-enum-values node)
        descriptor ^DescriptorProtos$EnumDescriptorProto (:descriptor node)
        reserved-ranges (enum-reserved-ranges descriptor)
        reserved-numbers (reserved-numbers reserved-ranges)]
    {:schema (malli/lower (t/enum (map :key domain)))
     :wire
     {:proto
      (array-map
       :kind :enum
       :file (:file node)
       :package (:package node)
       :name (subs (:full-name node) 1)
       :values (into (sorted-map)
                     (map (juxt :key :number))
                     domain)
       :sentinels (into (sorted-map)
                        (comp (filter #(zero? (:number %)))
                              (map (juxt :key :number)))
                        all)
       :values-by-number (reduce
                          (fn [m ^DescriptorProtos$EnumValueDescriptorProto value]
                            (let [number (.getNumber value)]
                              (if (contains? m number)
                                m
                                (assoc m number (.getName value)))))
                          (sorted-map)
                          (.getValueList descriptor))
       :aliases (enum-aliases all)
       :reserved reserved-numbers
       :reserved-ranges reserved-ranges
       :reserved-names (vec (.getReservedNameList descriptor)))}}))

(defn- domain-types
  [index overrides policy]
  (reduce
   (fn [types node]
     (if (:map-entry? node)
       types
       (strict-assoc
        types
        (:id node)
        (case (:kind node)
          :message (message-type index overrides policy node)
          :enum (enum-type node))
        :type-id)))
   (sorted-map)
   (sort-by :full-name (vals index))))

(defn- message-field-keys
  "Every message type id in `index`, mapped to the set of its field keys."
  [index]
  (into {}
        (comp (filter #(and (= :message (:kind %)) (not (:map-entry? %))))
              (map (fn [node]
                     [(:id node)
                      (into #{}
                            (map (fn [^DescriptorProtos$FieldDescriptorProto field]
                                   (keyword (kebab-case (.getName field)))))
                            (.getFieldList ^DescriptorProtos$DescriptorProto
                                           (:descriptor node)))])))
        (vals index)))

(defn- validate-overrides!
  "Throw when an override names a type or field the protos do not define."
  [index overrides]
  (let [available (message-field-keys index)
        unknown (into []
                      (mapcat (fn [[type-id fields]]
                                (if-let [known (get available type-id)]
                                  (keep (fn [field-key]
                                          (when-not (contains? known field-key)
                                            {:kind :unknown-field
                                             :type type-id
                                             :field field-key}))
                                        (keys fields))
                                  [{:kind :unknown-type :type type-id}])))
                      (:fields overrides))]
    (when (seq unknown)
      (throw (ex-info "Override targets a type or field the protos do not define"
                      {:error :hive-domain.proto/unknown-override
                       :unknown unknown})))))

(defn- rpc-operation
  [index package service method]
  (when (or (.getClientStreaming method) (.getServerStreaming method))
    (throw (ex-info "Streaming Proto RPCs are not supported"
                    {:error :hive-domain.proto/streaming-rpc
                     :service (.getName service)
                     :method (.getName method)})))
  (let [input (get index (.getInputType method))
        output (get index (.getOutputType method))]
    (when-not (and input output)
      (throw (ex-info "RPC input or output type is outside the DomainSpec"
                      {:error :hive-domain.proto/rpc-type
                       :service (.getName service)
                       :method (.getName method)
                       :input (.getInputType method)
                       :output (.getOutputType method)})))
    [(keyword package (kebab-case (.getName method)))
     {:input (:id input)
      :output (:id output)
      :doc (str "Proto RPC " (.getName service) "/" (.getName method) ".")}]))

(defn- transition-rpc?
  "True for an RPC that declares behaviour options: it is a machine transition,
   not an operation."
  [method]
  (behaviour/transition-method? (options/method-options method)))

(defn- domain-operations
  [files index]
  (reduce
   (fn [operations [operation-id operation]]
     (strict-assoc operations operation-id operation :operation-id))
   (sorted-map)
   (for [^DescriptorProtos$FileDescriptorProto file files
         service (.getServiceList file)
         method (.getMethodList service)
         :when (not (transition-rpc? method))]
     (rpc-operation index (.getPackage file) service method))))

(defn- method-facts
  "One RPC's identity, its input and output type ids and its raw options."
  [index package method]
  (let [method ^com.google.protobuf.DescriptorProtos$MethodDescriptorProto method]
    (merge (options/method-options method)
           {:method (.getName method)
            :streaming? (or (.getClientStreaming method) (.getServerStreaming method))
            :id (keyword package (kebab-case (.getName method)))
            :input (:id (get index (.getInputType method)))
            :output (:id (get index (.getOutputType method)))})))

(defn- service-facts
  "One service's identity, its machine state type id and its raw options."
  [index package file service]
  (let [service ^com.google.protobuf.DescriptorProtos$ServiceDescriptorProto service
        declared (options/service-options service)]
    (merge declared
           {:service (.getName service)
            :id (keyword package (kebab-case (.getName service)))
            :state-id (some->> (:state declared) (str ".") (get index) :id)
            :file (.getName ^DescriptorProtos$FileDescriptorProto file)
            :methods (mapv #(method-facts index package %) (.getMethodList service))})))

(defn- domain-services
  "Collect: the facts of every service the files declare."
  [files index]
  (vec (for [^DescriptorProtos$FileDescriptorProto file files
             service (.getServiceList file)]
         (service-facts index (.getPackage file) file service))))

(defn- domain-files
  "The descriptor set's own files, the vendored support files removed, by name.

   Two families are support rather than domain: `google/protobuf/` (the
   well-known types, which are referenced, never generated) and `buf/validate/`
   (the protovalidate rule messages, whose fields are read as options and whose
   own messages would otherwise become types of every spec that imports them)."
  [^DescriptorProtos$FileDescriptorSet descriptor-set]
  (let [support? (fn [^DescriptorProtos$FileDescriptorProto file]
                   (let [name (.getName file)]
                     (or (str/starts-with? name "google/protobuf/")
                         (str/starts-with? name "buf/validate/"))))]
    (->> (.getFileList descriptor-set)
         (remove support?)
         (sort-by #(.getName ^DescriptorProtos$FileDescriptorProto %))
         vec)))

(defn- vocabulary-file?
  "True for a `hive/domain/v1/` file: the option and refinement vocabulary a
   spec imports. Its messages are never domain types, services or operations,
   but the file stays in `:proto/files` and `:proto/packages`, so the metadata
   (and the declaration hash) of a spec that imports it does not drift."
  [^DescriptorProtos$FileDescriptorProto file]
  (str/starts-with? (.getName file) "hive/domain/v1/"))

(defn- deprecated-schema-fields
  "`Message.field` (the full Proto name, no leading dot) of every field of a
   domain message in `index` that carries `hive.domain.v1.domain_schema`,
   sorted."
  [index]
  (sort (for [node (vals index)
              :when (and (= :message (:kind node)) (not (:map-entry? node)))
              ^DescriptorProtos$FieldDescriptorProto field
              (.getFieldList ^DescriptorProtos$DescriptorProto (:descriptor node))
              :when (.hasField (.getUnknownFields (.getOptions field))
                               (int schema-option-number))]
          (str (subs (:full-name node) 1) "." (.getName field)))))

(defn deprecation-line
  "The one line that reports `domain_schema` on `fields` (see
   `deprecated-schema-fields`), or nil when there are none."
  [fields]
  (when (seq fields)
    (str "hive-domain.proto: DEPRECATED option hive.domain.v1.domain_schema on "
         (str/join ", " fields)
         ". Write the constraint as a buf.validate rule in the .proto, or as an"
         " :overrides entry in domain-gen.edn for what only Clojure can say;"
         " a later version refuses domain_schema.")))

(defn- report-deprecations!
  "`facts` unchanged, once the `domain_schema` deprecation is printed to
   stderr: ONE line per generation run, naming every field that uses it, and
   nothing when no field does. Generated output is not touched."
  [{:keys [index] :as facts}]
  (when-let [line (deprecation-line (deprecated-schema-fields index))]
    (binding [*out* *err*] (println line)))
  facts)

(defn- with-enum-members
  "`index` with every enum node carrying `:members`, `[{:key :number}]` of the
   members its neutral enum holds (see `selected-enum-values`): what a
   `buf.validate` enum rule narrows."
  [index]
  (update-vals index
               (fn [node]
                 (if (= :enum (:kind node))
                   (assoc node :members (mapv #(select-keys % [:key :number])
                                              (:domain (selected-enum-values node))))
                   node))))

(defn- collect-facts
  "Collect: the files, the type index, the effective overrides and the oneof
   policy of one transpile, as one value. `:provenance` is every domain file,
   vocabulary included, for the metadata; `:files` leaves the vocabulary out."
  [descriptor-set {:keys [overrides oneof-policy]}]
  (let [provenance (domain-files descriptor-set)
        files (filterv (complement vocabulary-file?) provenance)
        index (with-enum-members (descriptor-index files))]
    {:files files
     :provenance provenance
     :index index
     :services (domain-services files index)
     :overrides (merge-overrides (proto-overrides index) overrides)
     :policy (oneof/normalize oneof-policy)}))

(defn- checked-overrides
  "`facts` once its overrides name only types and fields the protos define."
  [{:keys [index overrides] :as facts}]
  (validate-overrides! index overrides)
  facts)

(defn- type-oneofs
  "`{type-id oneofs}` of every type that records real oneofs."
  [types]
  (into {}
        (keep (fn [[type-id definition]]
                (when-let [oneofs (get-in definition [:wire :proto :oneofs])]
                  [type-id oneofs])))
        types))

(defn- promote-types
  "Promote: `facts` with the domain `:types` its descriptors define."
  [{:keys [index overrides policy] :as facts}]
  (let [types (domain-types index overrides policy)]
    (oneof/validate! policy (type-oneofs types))
    (assoc facts :types types)))

(defn- transition-method-fact?
  "True for a service method fact whose RPC declared behaviour options, so it
   was consumed by `behaviour` as a machine transition, not an operation."
  [method]
  (behaviour/transition-method? method))

(defn- protocol-method-facts
  "One RPC as the protocols emitter reads it: its identity, its input and output
   type ids and whether it streams."
  [method]
  (select-keys method [:method :id :input :output :streaming?]))

(defn- protocol-service-facts
  "One service's non-transition RPCs, or nil when it declares none.

   A transition RPC is skipped because `behaviour` already consumed it as a
   machine transition; a service whose every RPC is a transition therefore
   yields nothing. The package is read from the service id, whose namespace is
   the proto package."
  [service]
  (let [methods (->> (:methods service)
                     (remove transition-method-fact?)
                     (sort-by :id)
                     (mapv protocol-method-facts))]
    (when (seq methods)
      {:service (:service service)
       :package (namespace (:id service))
       :id (:id service)
       :methods methods})))

(defn- proto-metadata
  "Where the spec came from: the proto files, the packages, and the services.

   `:proto/services` preserves the services ADDITIVELY, beside the closed
   product view the `DomainSpec` already holds: one entry per service that
   declares at least one non-transition RPC, sorted by service id, with its
   methods sorted by method id. The protocols emitter reads it directly, so a
   service's identity survives even though the product view flattens every RPC
   into `:operations`. `:metadata` is open in the schema, so this needs no
   change to the closed `DomainSpec`."
  [files services]
  (let [kept (->> services
                  (keep protocol-service-facts)
                  (sort-by :id)
                  vec)]
    (cond-> {:source :protobuf
             :proto/files (mapv #(.getName ^DescriptorProtos$FileDescriptorProto %) files)
             :proto/packages (->> files
                                  (map #(.getPackage ^DescriptorProtos$FileDescriptorProto %))
                                  distinct
                                  sort
                                  vec)}
      (seq kept) (assoc :proto/services kept))))

(defn- promote-behaviour
  "Promote: `facts` with the machines, laws and named types its services'
   behaviour options declare (see `hive-domain.proto.behaviour`)."
  [{:keys [services] :as facts}]
  (assoc facts :behaviour (behaviour/behaviour services)))

(defn- projected
  "`definition` with its `:schema`, a Malli form a `domain_type` option wrote,
   raised and lowered again. It is the same form (the adapter's first law),
   and now the projection of a neutral type like every other type's."
  [definition]
  (update definition :schema (comp malli/lower malli/raise)))

(defn- with-named-types
  "`types` with the behaviour's named types, refusing a duplicate id."
  [types named]
  (reduce-kv #(strict-assoc %1 %2 (projected %3) :type-id) types named))

(defn- transition-outputs
  "Behaviour consumes transition RPCs, so :proto/services omits their response
   types. Keep these refs in the spec hash only for modules opting into glue."
  [services]
  (into (sorted-map)
        (for [{:keys [id methods]} (filter behaviour/machine-service? services)]
          [id (into (sorted-map) (comp (filter transition-method-fact?)
                                       (map (juxt :id :output))) methods)])))

(defn- compose-spec
  "Compose: the DomainSpec value `facts` and `options` describe."
  [{:keys [files provenance index types behaviour services refinements]}
   {:keys [domain-id domain-version] :as options}]
  {:domain/id (or domain-id :hive-domain.proto/generated)
   :domain/version (or domain-version "0.0.0-generated")
   :types (with-named-types types (:types behaviour))
   :operations (domain-operations files index)
   :laws (:laws behaviour)
   :machines (:machines behaviour)
   :metadata (cond-> (proto-metadata provenance services)
               (contains? options :glue) (assoc :proto/transition-outputs (transition-outputs services))
               (seq refinements) (assoc :proto/refinements refinements))})

(defn- unresolved-machine
  "A machine as the static checks see it before its domains are resolved:
   an :invariant-states marker dropped, an omitted input domain stood in for
   by a placeholder the static checks never read."
  [machine]
  (cond-> (update machine :transitions update-vals
                  #(update % :input-domain (fn [domain] (or domain [::unresolved]))))
    (= :invariant-states (:state-domain machine)) (dissoc :state-domain)))

(def ^:private static-checks
  "The check-machine entries that enumerate nothing and read no domain."
  (filterv #(= :static (:stage %)) check-machine/checks))

(defn- statically-checked!
  "`spec` once its structure and its machines' expressions are sound: the
   domain resolution that follows evaluates laws over enumerated states, so
   a law reading a field its type lacks is refused here, by name. The
   `:invariant-states` marker stands in for a domain not resolved yet."
  [spec]
  (let [unresolved (domain/normalize (update spec :machines update-vals unresolved-machine))
        ;; A structural error is reported by the full validation after
        ;; resolution; only typing refusals are decided here.
        typing (when (schema/valid? unresolved)
                 (domain/machine-errors unresolved static-checks))]
    (when (seq typing)
      (domain/refuse! typing))
    spec))

(declare resolve-proto-file canonical-file)

(defn- promote-refinements
  "Promote the typed contract and companion protobuf-JSON tree, if declared."
  [{:keys [services] :as facts} descriptor-set options]
  (assoc facts :refinements
         (refinement/refinements
          (.getFileList ^DescriptorProtos$FileDescriptorSet descriptor-set)
          services
          (fn [file]
            (resolve-proto-file
             (mapv #(canonical-file (io/file (or (:project-dir options) ".")) %)
                   (:proto-paths options)) file)))))

(defn descriptor->domain-unchecked
  "Lower a FileDescriptorSet into a normalized, resolved DomainSpec with no
   machine check: the lowering half of `descriptor->domain`. For a proto whose
   machine `hive-domain.core/check` refuses, such as a twin, a mutant or a
   counterexample fixture; the static typing refusals still apply, because
   `hive-domain.proto.behaviour/resolve-domains` evaluates laws.

   `:oneof-policy` (see `hive-domain.proto.oneof`) opts the REAL oneof groups
   into an at-most-one or exactly-one schema; omitted, a oneof stays flattened
   into optional keys, exactly as before.

   A service carrying behaviour options (`hive/domain/v1/options.proto`)
   becomes a machine whose transitions are its annotated RPCs; those RPCs are
   not operations. An option the Expr fragment cannot express throws
   :hive-domain.proto/inexpressible naming the service and method."
  [descriptor-set options]
  (-> (collect-facts descriptor-set options)
      report-deprecations!
      checked-overrides
      promote-types
      promote-behaviour
      (promote-refinements descriptor-set options)
      (compose-spec options)
      statically-checked!
      behaviour/resolve-domains))

(defn descriptor->domain
  "Lower a FileDescriptorSet into a normalized DomainSpec value: `descriptor->domain-unchecked`,
   then `hive-domain.core/validate!`.

   `:oneof-policy` (see `hive-domain.proto.oneof`) opts the REAL oneof groups
   into an at-most-one or exactly-one schema; omitted, a oneof stays flattened
   into optional keys, exactly as before.

   A service carrying behaviour options (`hive/domain/v1/options.proto`)
   becomes a machine whose transitions are its annotated RPCs; those RPCs are
   not operations. An option the Expr fragment cannot express throws
   :hive-domain.proto/inexpressible naming the service and method."
  [descriptor-set options]
  (-> (descriptor->domain-unchecked descriptor-set options)
      domain/validate!))

(defn- canonical-file
  ^File [^File project path]
  (.getCanonicalFile
   (let [file (io/file path)]
     (if (.isAbsolute file) file (io/file project path)))))

(defn- resolve-proto-file
  ^File [proto-roots file]
  (let [candidate (io/file file)]
    (if (.isAbsolute candidate)
      (.getCanonicalFile candidate)
      (or (some (fn [^File root]
                  (let [resolved (.getCanonicalFile (io/file root file))]
                    (when (.isFile resolved) resolved)))
                proto-roots)
          (.getCanonicalFile (io/file ^File (first proto-roots) file))))))

(defn- process-output
  [^Process process]
  (with-open [reader (io/reader (.getInputStream process))]
    (slurp reader)))

(defn- protoc-warning?
  "True when `line` of protoc's output is a warning, in either of its forms."
  [line]
  (or (str/includes? line ": warning: ")
      (str/starts-with? line "[libprotobuf WARNING ")))

(defn- protoc-failure
  "The message for a protoc that failed with `output`: its first line that is
   not a warning, else its first line."
  [output]
  (let [lines (remove str/blank? (str/split-lines output))
        line (or (first (remove protoc-warning? lines))
                 (first lines))]
    (cond-> "protoc failed" line (str ": " (str/trim line)))))

(defn- protoc-descriptor!
  [config]
  (let [project (canonical-file (io/file ".") (or (:project-dir config) "."))
        roots (mapv #(canonical-file project %) (:proto-paths config))
        files (if (seq roots)
                (mapv #(resolve-proto-file roots %) (:files config))
                [])
        descriptor-path
        (when (and (seq roots) (seq files))
          (Files/createTempFile "hive-domain" ".desc"
                                (make-array FileAttribute 0)))
        command (into [(or (:protoc config) "protoc")
                       "--experimental_allow_proto3_optional"
                       "--include_imports"
                       "--include_source_info"
                       (str "--descriptor_set_out=" descriptor-path)]
                      (concat
                       (map #(str "--proto_path=" (.getAbsolutePath ^File %))
                            roots)
                       (map #(.getAbsolutePath ^File %) files)))]
    (when (empty? roots)
      (throw (ex-info "At least one :proto-paths entry is required"
                      {:error :hive-domain.proto/no-proto-path})))
    (when (empty? files)
      (throw (ex-info "At least one :files entry is required"
                      {:error :hive-domain.proto/no-files})))
    (try
      (let [builder (doto (ProcessBuilder. ^java.util.List command)
                      (.directory project)
                      (.redirectErrorStream true))
            process (.start builder)
            output (process-output process)
            exit (.waitFor process)]
        (when-not (zero? exit)
          (throw (ex-info (protoc-failure output)
                          {:error :hive-domain.proto/protoc
                           :exit exit
                           :command command
                           :output output})))
        (with-open [input (io/input-stream (.toFile descriptor-path))]
          (DescriptorProtos$FileDescriptorSet/parseFrom input)))
      (finally
        (Files/deleteIfExists descriptor-path)))))

(defn- relative-output-root
  [^File project ^File output-dir]
  (let [project-path (.toPath (.getCanonicalFile project))
        output-path (.toPath (.getCanonicalFile output-dir))]
    (str (.normalize (.relativize project-path output-path)))))

(defn- generated-kondo-config [namespace]
  {:lint-as {'typed.clojure/defalias 'clojure.core/def}
   :config-in-ns
   {namespace
    {:linters {:missing-docstring {:level :off}}}}})

(defn- sync-tooling!
  [^File project ^File output-dir namespace {:keys [kondo-export]}]
  (let [generated (generated-kondo-config namespace)
        kondo-file (io/file project ".clj-kondo" "config.edn")
        kondo (fs/deep-merge (fs/read-edn-file kondo-file) generated)
        lsp-file (io/file project ".lsp" "config.edn")
        lsp (-> (fs/read-edn-file lsp-file)
                (update :source-paths (fnil conj #{})
                        (relative-output-root project output-dir))
                (update :project-specs
                        #(or %
                             [{:project-path "deps.edn"
                               :classpath-cmd ["clojure" "-Spath"]}])))
        export-file
        (when kondo-export
          (io/file project
                   (or (:resources-dir kondo-export) "resources")
                   "clj-kondo.exports"
                   (:group kondo-export)
                   (:artifact kondo-export)
                   "config.edn"))]
    (fs/write-edn! kondo-file kondo)
    (fs/write-edn! lsp-file lsp)
    (when export-file (fs/write-edn! export-file generated))
    {:kondo-config (.getCanonicalPath kondo-file)
     :lsp-config (.getCanonicalPath lsp-file)
     :kondo-export (some-> export-file .getCanonicalPath)}))

(defn- render-source
  [namespace spec spdx-license]
  (str ";; Generated by hive-domain.proto. Do not edit.\n"
       (when spdx-license
         (str ";; SPDX-License-Identifier: " spdx-license "\n"))
       "\n"
       "(ns " namespace ")\n\n"
       "(def spec\n"
       (fs/indent-form (fs/pprint-str spec))
       ")\n"))

(defn- render-module
  "Source text of a module. The printer settings are fixed only for a module with
   a `:glue` table: the text of the others must not change."
  [namespace spec {:keys [glue spdx-license] :as config}]
  (if-not (contains? config :glue)
    (render-source namespace spec spdx-license)
    (binding [*print-length* nil *print-level* nil *print-meta* false
              *print-namespace-maps* false]
      (str (render-source namespace spec spdx-license)
           (emit-glue/source spec glue)))))

(defn transpile!
  "Run protoc, emit one deterministic CLJC DomainSpec namespace, and sync tooling.
   Optional :glue checks the binding table and adds the manifest plus JVM
   preview and driver constructors."
  [config]
  (let [project (canonical-file (io/file ".") (or (:project-dir config) "."))
        namespace (or (:namespace config)
                      (throw (ex-info ":namespace is required"
                                      {:error :hive-domain.proto/no-namespace})))
        output-dir (canonical-file project (or (:output-dir config)
                                               "src-generated"))
        output-file (io/file output-dir
                             (str (fs/namespace-path namespace) ".cljc"))
        descriptor (protoc-descriptor! (assoc config
                                              :project-dir
                                              (.getAbsolutePath project)))
        spec (descriptor->domain descriptor config)
        output-path (fs/write-text! output-file (render-module namespace spec config))
        tooling (when-not (false? (:tooling? config))
                  (sync-tooling! project output-dir namespace config))]
    (merge {:domain spec
            :namespace namespace
            :output-file output-path}
           (when-let [broken (:hive-domain/broken-invariants (meta spec))]
             {:broken-invariants broken})
           tooling)))

(defn -main
  [& [config-file]]
  (when-not config-file
    (throw (ex-info "Usage: clojure -M -m hive-domain.proto <config.edn>"
                    {:error :hive-domain.proto/usage})))
  (let [config (edn/read-string (slurp config-file))
        result (transpile! config)]
    (prn (select-keys result
                      [:namespace :output-file :kondo-config
                       :lsp-config :kondo-export]))))
