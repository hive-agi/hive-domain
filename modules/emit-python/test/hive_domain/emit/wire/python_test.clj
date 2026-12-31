(ns hive-domain.emit.wire.python-test
  "The Python contracts emitter without Python: its golden text, the names it
   gives, what it refuses, and that nothing is written without a gate. What the
   text answers is in `hive-domain.emit.wire.python-live-test`."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [are deftest is testing]]
            [hive-domain.emit.web.host :as host]
            [hive-domain.emit.wire.fixtures :as fixtures]
            [hive-domain.emit.wire.python :as python]
            [hive-domain.emit.wire.python.names :as python-names]
            [hive-domain.wire.connect :as connect]
            [hive-domain.wire.fixture :as fixture]
            [hive-domain.wire.plan :as plan]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(deftest the-text-is-the-golden-one
  (let [render #(python/render @fixture/wire-plan {:module 'hive_domain.golden.wire.python.codec})
        {:keys [status emitter files]} (render)
        path "hive_domain/golden/wire/python/codec.py"]
    (is (= [:rendered :python/contracts] [status emitter]))
    (is (= [path] (keys files)))
    (is (= (slurp (io/resource path)) (get files path)))
    (is (= files (:files (render))))))

(deftest a-part-of-a-plan-is-a-smaller-module
  (let [part (plan/only @fixture/wire-plan [:hive.domain.test.v1/count-offers])
        text (first (vals (:files (python/render part {:module 'demo.part}))))]
    (is (str/includes? text "class CodecNumbers(Message):"))
    (is (str/includes? text "def count_offers(self, "))
    (doseq [absent ["CodecOffer(" "CodecPhase" "put_offer"]]
      (is (not (str/includes? text absent))))))

;; --- names -------------------------------------------------------------------

(deftest a-name-python-needs-gets-an-underscore
  (let [{:keys [classes enums messages services]} (python-names/named fixtures/odd-plan)
        attributes (into {}
                         (map (juxt :json :attribute))
                         (:fields (first (filter #(= "Words" (:class %)) messages))))]
    (is (= {:odd.v1/failure "Failure_" :odd.v1/message "Message_" :odd.v1/problem "Problem_"
            :odd.v1/sizes "Sizes" :odd.v1/words "Words"}
           classes))
    (is (= {"from" "from_" "class" "class_" "int" "int_" "str" "str_" "float" "float_"
            "tuple" "tuple_" "self" "self" "type" "type" "field" "field" "None" "none"}
           (select-keys attributes ["from" "class" "int" "str" "float" "tuple" "self" "type"
                                    "field" "None"])))
    (is (= ["NONE" "TRUE" "VALUE" "CONSTRUCTOR" "X2_OF_3"]
           (map :member (:members (first enums)))))
    (is (= [["First" "FirstClient" "FirstServer" ["answer" "import_" "send"]]
            ["ProblemService" "ProblemServiceClient" "ProblemServiceServer" ["then"]]]
           (map (juxt :class :client :server #(mapv :method (:operations %))) services)))))

(defn- one-message
  "A plan of the one message `id` with a text under each of `keys`."
  [id & keys]
  {:messages (into {} [(apply fixtures/message id
                              (map #(fixtures/field % {:kind :text} {:absent :zero :zero ""}) keys))])
   :enums {}
   :operations []})

(defn- one-enum [id & members]
  {:messages (into {} [(fixtures/message :odd.v1/nothing)])
   :enums {id {:id id :name "odd.v1.E" :members (mapv (fn [k] {:key k :json (name k)}) members)}}
   :operations []})

(deftest two-parts-of-one-name-are-refused
  (are [answer plan]
       (= (merge {:status :unsupported :emitter :python/contracts :reason :python/name-collision}
                 answer)
          (python/render plan {:module 'demo.odd}))
    {:message :odd.v1/a :names ["last_read"]} (one-message :odd.v1/a :last-read :b :last_read)
    {:enum :odd.v1/e :names ["LASTREAD"]} (one-enum :odd.v1/e :lastread :lastRead)
    {:module :classes :names ["Offer"]} (update (one-message :odd.v1/offer) :messages
                                                merge (:messages (one-message :other.v1/offer)))
    {:module :classes :names ["FirstClient"]} (update fixtures/odd-plan :messages
                                                      merge (:messages (one-message :odd.v1/first-client)))
    {:service "odd.v1.First" :names ["send"]} (update fixtures/odd-plan :operations conj
                                                      (assoc (nth (:operations fixtures/odd-plan) 2)
                                                             :id :other.v1/send))))

(deftest a-module-without-a-package-is-refused
  (doseq [module [nil "demo.codec" 'codec 'demo/codec 'demo..codec 'demo.Codec 'demo.import]]
    (testing (pr-str module)
      (is (= {:status :unsupported :emitter :python/contracts :reason :python/invalid-module
              :module module}
             (python/render @fixture/wire-plan {:module module}))))))

;; --- the gate, without an answer ---------------------------------------------

(deftest nothing-is-written-without-a-python
  (fixtures/with-temp-dir
    (fn [dir]
      (binding [host/*programs* {"python3" (str (io/file dir "python3"))}]
        (is (= {:status :unsupported :emitter :python/contracts :reason :python/gate-unavailable
                :program "python3"}
               (python/emit! fixtures/least-plan {:module 'demo.least} dir)))
        (is (= [] (vec (.list dir))))))))

(deftest every-code-has-a-status-and-every-inferred-code-is-one
  (is (= 16 (count connect/codes) (count (into {} connect/codes))))
  (is (every? (into {} connect/codes) (vals connect/inferred))))
