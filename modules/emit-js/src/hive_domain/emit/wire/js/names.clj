(ns hive-domain.emit.wire.js.names
  "What a generated contracts module calls the parts of a wire plan: the one place
   its text and its gate take a name from.

   A type is the upper camel case of the name part of an id. A field or a method is
   the lower camel case, and a member of an enum is the text of its keyword, as in
   the modules of `hive-domain.emit.web.js`. A name that JavaScript or the text
   itself needs gets an underscore at its end. Two parts that come to one name are
   refused."
  (:require [clojure.string :as str]
            [hive-domain.emit.web.names :as names]
            [hive-domain.emit.web.port :as port]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def runtime-values
  "The functions every module exports."
  ["check" "decode" "encode" "fromJson" "toJson"])

(def reserved
  "`:types`: the names in upper camel case that the text declares, or reads from
   JavaScript. `:methods`: an object with a method `then` is taken for a promise
   by `await`. A field may have any name."
  {:types #{"Called" "Checked" "Code" "Failure" "Problem" "Reason" "Transport" "Type"
            "Array" "Infinity" "JSON" "Map" "Number" "Object" "Promise" "ReadonlyMap"
            "Record" "Set" "String" "Symbol" "SyntaxError" "TypeError"}
   :methods #{"then"}})

(defn- free
  "`text`, or with an underscore when it is one of the names `kind` reserves."
  [kind text]
  (cond-> text
    (contains? (get reserved kind) text) (str "_")))

(defn- type-name [x]
  (free :types (names/pascal x)))

(defn- distinct!
  "`parts`, when no two have one name under `named`."
  [parts named at]
  (when-let [twins (seq (names/collisions (map named parts)))]
    (port/refuse! :js/contracts :js/name-collision (assoc at :names (vec twins))))
  parts)

(defn- enum-names [{:keys [id name members]}]
  {:name name
   :type (type-name id)
   :members (mapv (fn [{:keys [key json]}] {:json json :value (names/keyword-text key)})
                  members)})

(defn- message-names [{:keys [id name fields]}]
  {:name name
   :type (type-name id)
   :fields (distinct! (mapv (fn [field]
                              {:json (:json field)
                               :field (names/camel (:key field))
                               :wire (:type field)
                               :absent (:absent field)
                               :zero (:zero field)})
                            fields)
                      :field {:message id})})

(defn- service-names [types [service operations]]
  (let [base (last (str/split service #"\."))
        type (type-name base)]
    {:name service
     :type type
     :client (names/camel base "client")
     :operations (distinct! (mapv (fn [{:keys [id path input output]}]
                                    {:path path
                                     :method (free :methods (names/camel id))
                                     :input (get types input)
                                     :output (get types output)
                                     :input-id input
                                     :output-id output})
                                  operations)
                            :method {:service service})}))

(defn named
  "The wire plan `plan` in the names of a module:

     {:types    {id type}
      :enums    [{:name :type :members [{:json :value} ..]} ..]
      :messages [{:name :type :fields [{:json :field :wire :absent :zero} ..]} ..]
      :services [{:name :type :client
                  :operations [{:path :method :input :input-id
                                :output :output-id} ..]} ..]}

   `:wire` is the wire type of the field. Throws the refusal `:js/name-collision`
   when two parts have one name."
  [{:keys [enums messages operations]}]
  (let [types (into {} (map (juxt identity type-name)) (mapcat keys [enums messages]))
        services (mapv (partial service-names types)
                       (sort-by key (group-by :service operations)))
        all {:types types
             :enums (mapv enum-names (vals enums))
             :messages (mapv message-names (vals messages))
             :services services}]
    (distinct! (mapcat all [:enums :messages :services]) :type {:module :types})
    all))

(defn exported-values
  "The names the module of `named` exports as values, sorted."
  [{:keys [messages services]}]
  (vec (sort (concat runtime-values (map :type messages) (map :client services)))))
