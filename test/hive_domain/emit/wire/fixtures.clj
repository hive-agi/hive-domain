(ns hive-domain.emit.wire.fixtures
  "Wire plans for the tests of the contract emitters, beside the one of
   `hive-domain.wire.fixture`, and a directory for what they write."
  (:require [clojure.java.io :as io])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn with-temp-dir
  "Call `f` with a new directory, and delete it."
  [f]
  (let [dir (.toFile (Files/createTempDirectory "hive-domain-emit-wire-test"
                                                (make-array FileAttribute 0)))]
    (try (f dir)
         (finally (run! #(io/delete-file % true) (reverse (file-seq dir)))))))

(defn field
  "A field `key` of the wire `type`, absent as `absence` `{:absent :zero}` says."
  [key type absence]
  (merge {:key key :json (name key) :name (name key) :type type} absence))

(defn message
  "The entry of a message `id` with `fields` in the messages of a plan."
  [id & fields]
  [id {:id id :name (str "odd.v1." (name id)) :fields (vec fields)}])

(def ^:private words
  "Names that a language may keep for itself, as fields."
  ["from" "class" "self" "int" "str" "float" "tuple" "field" "message" "value" "type"
   "constructor" "prototype" "hasOwnProperty" "default" "function" "if" "case" "of" "let"
   "module" "port" "json" "name" "data" "None" "true" "null"])

(def odd-plan
  "A plan of what the fixture proto has none of: names that languages keep for
   themselves, a message that holds itself, sizes of lists, maps and text, and
   operations named like parts of a client."
  (let [text {:kind :text}
        zero-text {:absent :zero :zero ""}
        node {:kind :message :id :odd.v1/problem}
        failure {:kind :enum :id :odd.v1/failure}
        operation (fn [service method input output]
                    {:id (keyword "odd.v1" method)
                     :service (str "odd.v1." service)
                     :method method
                     :path (str "/odd.v1." service "/" method)
                     :input input
                     :output output})]
    {:messages
     (into (sorted-map)
           [(apply message :odd.v1/words
                   (map #(field (keyword %) text zero-text) words))
            (message :odd.v1/problem
                     (field :next node {:absent :left-out})
                     (field :children {:kind :list :element node :max 2} {:absent :empty :zero []})
                     (field :why failure {:absent :zero :zero "FAILURE_NONE"}))
            (message :odd.v1/sizes
                     (field :list {:kind :list :element {:kind :int :min 1 :max 9} :min 1 :max 3}
                            {:absent :empty :zero []})
                     (field :map {:kind :map :value text :min 1 :max 2}
                            {:absent :empty :zero {}})
                     (field :long {:kind :list :element {:kind :bool} :min 2}
                            {:absent :empty :zero []})
                     (field :text {:kind :text :max 4} zero-text)
                     (field :word {:kind :text :min 2} zero-text)
                     (field :negative {:kind :int :min -9 :max -1} {:absent :zero :zero 0}))
            (message :odd.v1/message)])
     :enums
     (sorted-map :odd.v1/failure
                 {:id :odd.v1/failure
                  :name "odd.v1.Failure"
                  :zero "FAILURE_NONE"
                  :members [{:key :none :json "FAILURE_NONE"}
                            {:key :true :json "FAILURE_TRUE"}
                            {:key :value :json "FAILURE_VALUE"}
                            {:key :constructor :json "FAILURE_CONSTRUCTOR"}
                            {:key :2-of-3 :json "FAILURE_2_OF_3"}]})
     :operations
     [(operation "First" "answer" :odd.v1/problem :odd.v1/message)
      (operation "First" "import" :odd.v1/message :odd.v1/words)
      (operation "First" "send" :odd.v1/words :odd.v1/problem)
      (operation "Problem-Service" "then" :odd.v1/sizes :odd.v1/sizes)]}))

(def deep-plan
  "A plan of one message that may hold itself, with a list and a map the writer
   writes empty: a text of the last level is read and not written back."
  {:messages (into (sorted-map)
                   [(message :odd.v1/deep
                             (field :next {:kind :message :id :odd.v1/deep} {:absent :left-out})
                             (field :tags {:kind :list :element {:kind :text}}
                                    {:absent :empty :zero []})
                             (field :flags {:kind :map :value {:kind :bool}}
                                    {:absent :empty :zero {}}))])
   :enums (sorted-map)
   :operations []})

(def least-plan
  "A plan with one empty message and nothing else."
  {:messages (into (sorted-map) [(message :odd.v1/nothing)]) :enums (sorted-map) :operations []})
