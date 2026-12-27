(ns hive-domain.emit.web.python-test
  "The Python core emitter without Python: its golden text, what it refuses, and
   that its gate answers when there is no Python or a hung one. What the text
   answers is in `hive-domain.emit.web.python-live-test`."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [are deftest is testing]]
            [hive-domain.emit.go-fixtures :as go-fixtures]
            [hive-domain.emit.web.fixtures :as fixtures]
            [hive-domain.emit.web.python :as python]
            [hive-domain.emit.web.host :as host]
            [hive-domain.emit.web :as web]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- with-temp-dir [f]
  (let [dir (.toFile (java.nio.file.Files/createTempDirectory
                      "hive-domain-python-test"
                      (make-array java.nio.file.attribute.FileAttribute 0)))]
    (try (f dir)
         (finally (run! #(io/delete-file % true) (reverse (file-seq dir)))))))

(defn- counter-options [module]
  {:module module :refusals go-fixtures/counter-refusals})

;; --- text --------------------------------------------------------------------

(deftest the-text-is-the-golden-one
  (are [compiled machine-id refusals module]
       (let [render #(python/render compiled machine-id {:module module :refusals refusals})
             {:keys [status emitter files]} (render)
             path (str (str/replace (name module) "." "/") ".py")]
         (is (= [:rendered :python/core] [status emitter]))
         (is (= [path] (keys files)))
         (is (= (slurp (io/resource path)) (get files path)))
         (is (= files (:files (render)))))
    (go-fixtures/counter) :counter/m go-fixtures/counter-refusals
    'hive_domain.golden.web.python.counter
    (fixtures/lowered (fixtures/horizon-spec)) :horizon/follower go-fixtures/horizon-refusals
    'hive_domain.golden.web.python.horizon))

(deftest the-keyword-and-the-namespace-answer-the-same
  (is (identical? python/emitter (web/emitter :python)))
  (is (= (python/render (go-fixtures/counter) :counter/m (counter-options 'demo.counter))
         (web/render :python (go-fixtures/counter) :counter/m (counter-options 'demo.counter)))))

;; --- the gate, without an answer ---------------------------------------------

(deftest a-missing-python-is-a-refusal
  (with-temp-dir
    (fn [dir]
      (doseq [missing [(io/file dir "python3") dir]]
        (binding [host/*programs* {"python3" (str missing)}]
          (is (= {:status :unsupported :reason :python/gate-unavailable
                  :emitter :python/core :program "python3"}
                 (python/emit! (go-fixtures/counter) :counter/m (counter-options 'demo.counter) dir)))
          (is (= [] (vec (.list dir)))))))))

(deftest a-hung-python-is-answered-within-the-timeout
  (with-temp-dir
    (fn [dir]
      (let [hung (io/file dir "python3")]
        (spit hung "#!/bin/sh\nexec sleep 15\n")
        (.setExecutable hung true)
        (binding [host/*programs* {"python3" (str hung)} host/*timeout-ms* 500]
          (is (= {:status :unsupported :reason :python/gate-timeout :timeout-ms 500}
                 (select-keys (python/emit! (go-fixtures/counter) :counter/m
                                            (counter-options 'demo.counter) dir)
                              [:status :reason :timeout-ms :written])))
          (is (= ["python3"] (vec (.list dir)))))))))

;; --- refusals ----------------------------------------------------------------

(defn- counter-renamed [id]
  (fixtures/lowered
   (update-in (go-fixtures/counter-spec) [:machines :counter/m :transitions]
              #(-> % (assoc id (assoc (:counter/close %) :id id)) (dissoc :counter/close)))))

(deftest a-name-the-module-uses-is-refused
  (doseq [word ["step" "lambda" "type" "isinstance" "dataclass"]]
    (testing word
      (is (= {:status :unsupported :reason :web/reserved-name :space :values :names [word]}
             (select-keys (python/render (counter-renamed (keyword "counter" word)) :counter/m
                                         {:module 'demo.counter})
                          [:status :reason :space :names :files]))))))

(defn- one-field-spec
  "A machine whose state type `state-type` holds the one field `field`, a member
   of an enum of `members`."
  [state-type field members]
  {:domain/id :one/v1
   :domain/version "0.1.0"
   :types {:one/kind (into [:enum] members)
           :one/nothing [:map {:closed true}]
           state-type [:map {:closed true} [field :one/kind]]}
   :laws {}
   :machines
   {:one/m {:state state-type
            :initial {field (first members)}
            :transitions
            {:one/stay {:id :one/stay :state state-type :input :one/nothing :input-domain [{}]
                        :guard true :updates {}}}}}})

(deftest a-type-or-a-field-python-cannot-declare-is-refused
  (are [reason space taken state-type field]
       (= [reason space [taken]]
          ((juxt :reason :space :names)
           (python/render (fixtures/lowered (one-field-spec state-type field [:a :b]))
                          :one/m {:module 'demo.one})))
    :web/reserved-name :types "None" :one/none :kind
    :web/reserved-name :types "Ok" :one/ok :kind
    :web/reserved-name :types "INITIAL" :one/INITIAL :kind
    :web/reserved-name :fields "is" :one/state :is
    :web/reserved-name :fields "toWire" :one/state :to-wire
    :web/reserved-name :fields "str" :one/state :str))

(deftest members-that-upper-case-makes-one-are-refused
  (is (= {:reason :python/member-collision :enum "Kind" :names ["LASTREAD"]}
         (select-keys (python/render
                       (fixtures/lowered (one-field-spec :one/state :kind [:lastread :lastRead]))
                       :one/m {:module 'demo.one})
                      [:reason :enum :names :files]))))

(deftest a-request-outside-the-slice-is-refused-as-data
  (are [reason machine-id options]
       (let [answer (python/render (go-fixtures/counter) machine-id options)]
         (and (= [:unsupported reason] ((juxt :status :reason) answer))
              (not (contains? answer :files))))
    :python/invalid-module :counter/m {}
    :python/invalid-module :counter/m {:module "demo.counter"}
    :python/invalid-module :counter/m {:module 'counter}
    :python/invalid-module :counter/m {:module 'demo/counter}
    :python/invalid-module :counter/m {:module 'demo..counter}
    :python/invalid-module :counter/m {:module 'demo.counter.}
    :python/invalid-module :counter/m {:module 'demo.my-counter}
    :python/invalid-module :counter/m {:module 'demo.Counter}
    :python/invalid-module :counter/m {:module 'demo.import}
    :python/export-not-exhaustive :counter/m {:module 'demo.counter :limit 1}
    :web/unknown-machine :counter/nope {:module 'demo.counter}
    :web/refusal-arity-mismatch :counter/m {:module 'demo.counter
                                            :refusals {:counter/bump [:a/b]}}))
