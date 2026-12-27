(ns hive-domain.emit.web.elm-test
  "The Elm core emitter without Elm: its golden text, what it refuses, and that its
   gate answers when a program is missing or hangs. What the text answers is in
   `hive-domain.emit.web.elm-live-test`."
  (:require [clojure.java.io :as io]
            [clojure.test :refer [are deftest is testing]]
            [hive-domain.emit.go-fixtures :as go-fixtures]
            [hive-domain.emit.web.elm :as elm]
            [hive-domain.emit.web.host :as host]
            [hive-domain.emit.web.fixtures :as fixtures]
            [clojure.string :as str]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- with-temp-dir [f]
  (let [dir (.toFile (java.nio.file.Files/createTempDirectory
                      "hive-domain-elm-test"
                      (make-array java.nio.file.attribute.FileAttribute 0)))]
    (try (f dir)
         (finally (run! #(io/delete-file % true) (reverse (file-seq dir)))))))

(defn- emit-counter! [dir]
  (elm/emit! (go-fixtures/counter) :counter/m
             {:module 'Demo.Counter :refusals go-fixtures/counter-refusals} dir))

;; --- text --------------------------------------------------------------------

(deftest the-text-is-the-golden-one
  (are [compiled machine-id refusals module]
       (let [render #(elm/render compiled machine-id {:module module :refusals refusals})
             {:keys [status emitter files]} (render)
             path (str module ".elm")]
         (is (= [:rendered :elm/core] [status emitter]))
         (is (= [path] (keys files)))
         (is (= (slurp (io/resource (str "hive_domain/golden/web/elm/" path))) (get files path)))
         (is (= files (:files (render)))))
    (go-fixtures/counter) :counter/m go-fixtures/counter-refusals 'Counter
    (fixtures/lowered (fixtures/horizon-spec)) :horizon/follower go-fixtures/horizon-refusals
    'Horizon))

(deftest a-module-of-several-names-is-a-file-in-directories
  (is (= ["Demo/Site/Counter.elm"]
         (keys (:files (elm/render (go-fixtures/counter) :counter/m {:module 'Demo.Site.Counter}))))))

;; --- the gate, without an answer ---------------------------------------------

(defn- program
  "An executable called `program-name` in `dir` that runs the shell `line`."
  [dir program-name line]
  (let [file (io/file dir program-name)]
    (spit file (str "#!/bin/sh\n" line "\n"))
    (.setExecutable file true)
    (str file)))

(deftest a-missing-program-is-a-refusal
  (with-temp-dir
    (fn [dir]
      (let [works (program dir "works" "echo 0.19.1")
            out (io/file dir "out")]
        (doseq [[missing elm-path node-path] [["elm" (str dir "/none") works]
                                              ["elm" (str dir) works]
                                              ["node" works (str dir "/none")]]]
          (binding [host/*programs* {"elm" elm-path "node" node-path}]
            (is (= {:status :unsupported :reason :elm/gate-unavailable :program missing}
                   (select-keys (emit-counter! out) [:status :reason :program :written])))
            (is (not (.exists out)))))))))

(deftest an-elm-that-states-no-version-is-a-refusal
  (with-temp-dir
    (fn [dir]
      (binding [host/*programs* {"elm" (program dir "elm" "echo broken >&2; exit 1")
                                 "node" (program dir "node" "exit 0")}]
        (is (= {:reason :elm/gate-unavailable :program "elm" :lines ["broken"]}
               (select-keys (emit-counter! dir) [:reason :program :lines :written])))))))

(deftest a-hung-program-is-answered-within-the-timeout
  (with-temp-dir
    (fn [dir]
      (let [hung (program dir "hung" "exec sleep 60")
            version (program dir "elm" "echo 0.19.1")
            out (io/file dir "out")]
        (doseq [[late elm-path] [["elm" hung] ["node" version]]]
          (binding [host/*programs* {"elm" elm-path "node" hung} host/*timeout-ms* 3000]
            (is (= {:status :unsupported :reason :elm/gate-timeout :program late :timeout-ms 3000}
                   (select-keys (emit-counter! out)
                                [:status :reason :program :timeout-ms :written])))
            (is (not (.exists out)))))))))

;; --- refusals ----------------------------------------------------------------

(defn- counter-renamed [id]
  (fixtures/lowered
   (update-in (go-fixtures/counter-spec) [:machines :counter/m :transitions]
              #(-> % (assoc id (assoc (:counter/close %) :id id)) (dissoc :counter/close)))))

(deftest a-name-the-module-uses-is-refused
  (doseq [word ["main" "step" "state" "input" "type" "port" "not" "max" "min" "negate" "floor" "never"]]
    (testing word
      (is (= {:status :unsupported :reason :web/reserved-name :space :values :names [word]}
             (select-keys (elm/render (counter-renamed (keyword "counter" word)) :counter/m
                                      {:module 'Counter})
                          [:status :reason :space :names :files])))))
  (is (= ["toFloat"] (:names (elm/render (counter-renamed :counter/to-float) :counter/m
                                         {:module 'Counter})))))

(deftest a-name-the-text-adds-is-refused-when-the-machine-has-it
  (are [id twin]
       (= {:reason :elm/name-collision :space :values :names [twin]}
          (select-keys (elm/render (counter-renamed id) :counter/m {:module 'Counter})
                       [:reason :space :names :files]))
    :counter/state-fields "stateFields"
    :counter/status-to-string "statusToString"
    :counter/status-from-string "statusFromString"
    :counter/refusal-to-string "refusalToString"))

(defn- one-field-spec
  "A machine whose state type `state-type` holds the one field `field`."
  [state-type field]
  {:domain/id :one/v1
   :domain/version "0.1.0"
   :types {:one/kind [:enum :a :b]
           :one/none [:map {:closed true}]
           state-type [:map {:closed true} [field :one/kind]]}
   :laws {}
   :machines
   {:one/m {:state state-type
            :initial {field :a}
            :transitions
            {:one/stay {:id :one/stay :state state-type :input :one/none :input-domain [{}]
                        :guard true :updates {}}}}}})

(deftest a-type-or-a-field-elm-cannot-declare-is-refused
  (are [reason space taken state-type field]
       (= [reason space [taken]]
          ((juxt :reason :space :names)
           (elm/render (fixtures/lowered (one-field-spec state-type field)) :one/m {:module 'One})))
    :web/reserved-name :types "Nothing" :one/nothing :kind
    :web/reserved-name :types "Problem" :one/problem :kind
    :web/reserved-name :types "Transition" :one/transition :kind
    :web/reserved-name :types "Never" :one/never :kind
    :elm/name-collision :types "TransitionStay" :one/transition-stay :kind
    :elm/name-collision :types "NoneFields" :one/none-fields :kind
    :web/reserved-name :fields "of" :one/state :of
    :web/reserved-name :fields "type" :one/state :type))

(deftest a-module-called-like-one-every-application-has-is-refused
  (doseq [module '[Basics List Platform.Cmd Json.Decode Html Html.Attributes Browser]]
    (testing module
      (is (= {:status :unsupported :reason :elm/module-taken :module module}
             (select-keys (elm/render (go-fixtures/counter) :counter/m {:module module})
                          [:status :reason :module :files])))))
  (is (= :rendered (:status (elm/render (go-fixtures/counter) :counter/m {:module 'Demo.List})))))

(deftest a-machine-without-a-transition-is-refused
  (is (= {:status :unsupported :reason :elm/no-transitions :machine :one/m}
         (select-keys (elm/render (fixtures/lowered
                                   (assoc-in (one-field-spec :one/state :kind)
                                             [:machines :one/m :transitions] {}))
                                  :one/m {:module 'One})
                      [:status :reason :machine :files]))))

(defn- text-of [compiled machine-id]
  (first (vals (:files (elm/render compiled machine-id {:module 'Core})))))

(deftest a-function-names-only-what-it-reads
  (let [counter (text-of (go-fixtures/counter) :counter/m)
        one (text-of (fixtures/lowered (one-field-spec :one/state :kind)) :one/m)]
    (is (str/includes? counter "\ncloseRefusal _ (State state) =\n"))
    (is (str/includes? counter "\nclose input_ ((State state) as state_) =\n"))
    (is (str/includes? one "\nstayRefusal _ _ =\n    Nothing\n"))
    (testing "a step that changes nothing answers the state it was given"
      (is (re-find #"(?s)\nstay input_ state_ =\n.*Nothing ->\n            Ok state_\n" one)))))

(deftest the-limits-of-an-integer-are-stated-at-its-field
  (is (str/includes? (text-of (go-fixtures/counter) :counter/m)
                     (str "{-| The fields of a counter/state.\n\n  - `count` is from 0 to 2\n-}\n"
                          "type alias StateFields =")))
  (is (str/includes? (text-of (fixtures/lowered (one-field-spec :one/state :kind)) :one/m)
                     "{-| The fields of a one/state.\n-}\ntype alias StateFields =")))

(deftest a-request-outside-the-slice-is-refused-as-data
  (are [reason machine-id options]
       (let [answer (elm/render (go-fixtures/counter) machine-id options)]
         (and (= [:unsupported reason] ((juxt :status :reason) answer))
              (not (contains? answer :files))))
    :elm/invalid-module :counter/m {}
    :elm/invalid-module :counter/m {:module "Counter"}
    :elm/invalid-module :counter/m {:module 'counter}
    :elm/invalid-module :counter/m {:module 'Demo/Counter}
    :elm/invalid-module :counter/m {:module 'Demo..Counter}
    :elm/invalid-module :counter/m {:module 'Demo.Counter.}
    :elm/invalid-module :counter/m {:module 'Demo.My-Counter}
    :elm/invalid-module :counter/m {:module 'ReplayGate_}
    :elm/export-not-exhaustive :counter/m {:module 'Counter :limit 1}
    :web/unknown-machine :counter/nope {:module 'Counter}
    :web/refusal-arity-mismatch :counter/m {:module 'Counter :refusals {:counter/bump [:a/b]}}))
