(ns hive-domain.emit.wire.python.names
  "What a generated Python module calls the parts of a wire plan: the one place
   its text and its gate take a name from.

   A class is the upper camel case of the name part of an id, an attribute or a
   method the lower snake case, a member of an enum the upper snake case. A name
   that Python or the text itself needs gets an underscore at its end, as PEP 8
   has it: a field `from` is `from_`. Two parts that come to one name are
   refused."
  (:require [clojure.string :as str]
            [hive-domain.emit.web.names :as names]
            [hive-domain.emit.web.port :as port]
            [hive-domain.emit.web.python.spelling :as spelling]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def runtime-exports
  "The names every module exports, beside those of its plan."
  ["Code" "Failure" "Message" "Problem" "Transport"
   "check" "decode" "encode" "from_json" "to_json"])

(def reserved
  "`:classes`: the names in upper camel case that Python has or the text reads.
   `:attributes`: the keywords, and the builtins an annotation or a default reads:
   in a class such a name is the attribute."
  {:classes (into #{"False" "None" "True"
                    "Any" "Callable" "Enum" "Iterable" "Literal" "Mapping" "Protocol"
                    "TypeVar" "NotImplemented" "OverflowError" "RecursionError" "ValueError"}
                  runtime-exports)
   :attributes (into spelling/keywords
                     ["bool" "dict" "float" "int" "str" "tuple"])})

(defn- free
  "`text`, or with an underscore when it is one of the names `kind` reserves."
  [kind text]
  (cond-> text
    (contains? (get reserved kind) text) (str "_")))

(defn- class-name [x]
  (free :classes (names/pascal x)))

(defn- attribute-name [x]
  (free :attributes (spelling/snake x)))

(defn- distinct!
  "`parts`, when no two have one name under `named`."
  [parts named at]
  (when-let [twins (seq (names/collisions (map named parts)))]
    (port/refuse! :python/contracts :python/name-collision (assoc at :names (vec twins))))
  parts)

(defn- enum-names
  [{:keys [id name members]}]
  {:name name
   :class (class-name id)
   :members (distinct! (mapv (fn [{:keys [key json]}]
                               {:json json
                                :member (spelling/constant key)
                                :value (names/keyword-text key)})
                             members)
                       :member {:enum id})})

(defn- message-names
  [{:keys [id name fields]}]
  {:name name
   :class (class-name id)
   :fields (distinct! (mapv #(assoc (select-keys % [:json :type :absent :zero])
                                    :attribute (attribute-name (:key %)))
                            fields)
                      :attribute {:message id})})

(defn- service-names
  [classes messages [service operations]]
  (let [class (class-name (last (str/split-lines (str/replace service "." "\n"))))]
    {:name service
     :class class
     :client (str class "Client")
     :server (str class "Server")
     :operations (distinct! (mapv (fn [{:keys [id path input output]}]
                                    {:path path
                                     :method (attribute-name id)
                                     :input (get classes input)
                                     :input-name (:name (get messages input))
                                     :output (get classes output)
                                     :output-name (:name (get messages output))})
                                  operations)
                            :method {:service service})}))

(defn class-names
  "Every class that `named` declares, in the order of the text."
  [{:keys [enums messages services]}]
  (concat (map :class enums)
          (map :class messages)
          (mapcat (juxt :class :client :server) services)))

(defn named
  "The wire plan `plan` in Python names:

     {:classes  {id class}
      :enums    [{:name :class :members [{:json :member :value} ..]} ..]
      :messages [{:name :class :fields [{:json :attribute :type :absent :zero} ..]} ..]
      :services [{:name :class :client :server
                  :operations [{:path :method :input :input-name
                                :output :output-name} ..]} ..]}

   Throws the refusal `:python/name-collision` when two parts have one name."
  [{:keys [enums messages operations]}]
  (let [classes (into {} (map (juxt identity class-name)) (mapcat keys [enums messages]))
        all {:classes classes
             :enums (mapv enum-names (vals enums))
             :messages (mapv message-names (vals messages))
             :services (mapv (partial service-names classes messages)
                             (sort-by key (group-by :service operations)))}]
    (distinct! (class-names all) identity {:module :classes})
    all))
