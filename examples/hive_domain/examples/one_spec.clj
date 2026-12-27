(ns hive-domain.examples.one-spec
  "One spec, three contracts: JSON Schema, OpenAPI and Proto.

   hive-domain writes the JSON Schema of every type. It has NO writer for
   OpenAPI and none for `.proto` files. Because a spec is plain data, both are
   short functions, and they are written here: `openapi` and `proto`. Take them
   as a start for your own; `proto` knows integers with bounds and nothing else.

   The other direction is part of the library: it reads `.proto` files and
   makes a spec from them. The test of this example writes the `.proto` text to
   a file, lets hive-domain read it, and compares the shapes.

   Run it from the root of the repository:

     clojure -M:dev -m hive-domain.examples.one-spec"
  (:require [clojure.string :as str]
            [clojure.walk :as walk]
            [hive-domain.core :as domain]
            [hive-domain.examples.first-domain :as first-domain]
            [jsonista.core :as json]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def spec
  "The domain of `first-domain`, with a Proto name and field numbers for each
   type. `check` refuses a number that is used twice."
  (-> first-domain/spec
      (update :types update-vals (fn [schema] {:schema schema}))
      (assoc-in [:types :tickets/request :wire]
                {:proto {:name "SellRequest" :fields {:free 1 :wanted 2}}})
      (assoc-in [:types :tickets/answer :wire]
                {:proto {:name "SellAnswer" :fields {:free 1 :sold 2}}})))

(defn json-schema
  "The JSON Schema of type `type-id`, as hive-domain writes it."
  [compiled type-id]
  (get-in compiled [:types type-id :malli :json-schema]))

;; ---------------------------------------------------------------------------
;; OpenAPI: written here, not by the library

(defn- schema-name [type-id]
  (str (namespace type-id) "." (name type-id)))

(defn- component
  "`schema` with its references pointing at the components of the document."
  [schema]
  (walk/postwalk #(if (string? %)
                    (str/replace % "#/definitions/" "#/components/schemas/")
                    %)
                 (dissoc schema :definitions)))

(defn- json-body [type-id]
  {"application/json"
   {:schema {:$ref (str "#/components/schemas/" (schema-name type-id))}}})

(defn openapi
  "An OpenAPI 3.1 document with one POST path per operation of `compiled`."
  [compiled]
  {:openapi "3.1.0"
   :info {:title (schema-name (get-in compiled [:domain :domain/id]))
          :version (get-in compiled [:domain :domain/version])}
   :paths
   (into (sorted-map)
         (for [[id {:keys [input output]}] (:operations compiled)]
           [(str "/" (namespace id) "/" (name id))
            {:post {:operationId (name id)
                    :requestBody {:required true :content (json-body input)}
                    :responses {"200" {:description "OK"
                                       :content (json-body output)}}}}]))
   :components
   {:schemas (into (sorted-map)
                   (for [id (keys (:types compiled))]
                     [(schema-name id) (component (json-schema compiled id))]))}})

;; ---------------------------------------------------------------------------
;; Proto: written here, not by the library

(defn- proto-field
  "One field line. The bounds become protovalidate rules."
  [numbers [field [kind {:keys [min max]}]]]
  (when-not (= :int kind)
    (throw (ex-info "This example only writes integer fields" {:field field :kind kind})))
  (str "  int64 " (name field) " = " (get numbers field)
       " [(buf.validate.field).int64 = {gte: " min ", lte: " max "}];\n"))

(defn- proto-message
  [{:keys [schema wire]}]
  (let [{message :name :keys [fields]} (:proto wire)
        entries (drop 2 schema)]
    (str "message " message " {\n"
         (str/join (map (partial proto-field fields) entries))
         "}\n")))

(defn proto
  "The text of a proto3 file with the types and operations of `compiled`."
  [{:keys [domain operations]}]
  (let [message #(get-in domain [:types % :wire :proto :name])]
    (str "syntax = \"proto3\";\n"
         "package " (schema-name (:domain/id domain)) ";\n"
         "import \"buf/validate/validate.proto\";\n\n"
         (str/join "\n" (map (comp proto-message val) (sort-by key (:types domain))))
         "\nservice Tickets {\n"
         (str/join (for [[id {:keys [input output]}] (sort-by key operations)]
                     (str "  rpc " (str/capitalize (name id))
                          "(" (message input) ") returns (" (message output) ");\n")))
         "}\n")))

(defn- pretty [value]
  (json/write-value-as-string value (json/object-mapper {:pretty true})))

(defn -main
  "Print the three contracts."
  [& _]
  (let [compiled (domain/compile-domain spec)]
    (println "--- JSON Schema of :tickets/answer")
    (println (pretty (json-schema compiled :tickets/answer)))
    (println "--- OpenAPI")
    (println (pretty (openapi compiled)))
    (println "--- Proto")
    (print (proto compiled))
    (flush)))
