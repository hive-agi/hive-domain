(ns hive-domain.emit.wire.js-test
  "The JavaScript contracts emitter without a host: its golden texts, the names it
   gives, what it refuses, and that nothing is written without a gate. What the
   text answers is in `hive-domain.emit.wire.js-live-test`."
  (:require [clojure.java.io :as io]
            [clojure.set :as set]
            [clojure.string :as str]
            [clojure.test :refer [are deftest is testing]]
            [hive-domain.emit.web.host :as host]
            [hive-domain.emit.wire.fixtures :as fixtures]
            [hive-domain.emit.wire.js :as js]
            [hive-domain.emit.wire.js.form :as form]
            [hive-domain.emit.wire.js.names :as js-names]
            [hive-domain.wire.fixture :as fixture]
            [hive-domain.wire.plan :as plan]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- text-of [plan form]
  (first (vals (:files (js/render plan {:module "demo/contracts" :form form})))))

(deftest the-texts-are-the-golden-ones
  (doseq [[form path] {:js "hive_domain/golden/wire/js/codec.js"
                       :ts "hive_domain/golden/wire/js/codec.ts"}]
    (testing path
      (let [render #(js/render @fixture/wire-plan
                               {:module "hive_domain/golden/wire/js/codec" :form form})
            {:keys [status emitter files]} (render)]
        (is (= [:rendered :js/contracts] [status emitter]))
        (is (= [path] (keys files)))
        (is (= (slurp (io/resource path)) (get files path)))
        (is (= files (:files (render))))))))

(deftest a-part-of-a-plan-is-a-smaller-module
  (let [text (text-of (plan/only @fixture/wire-plan [:hive.domain.test.v1/count-offers]) :ts)]
    (is (str/includes? text "export const CodecNumbers: Type<CodecNumbers>"))
    (is (str/includes? text "countOffers: (request) =>"))
    (doseq [absent ["CodecOffer " "CodecPhase" "putOffer"]]
      (is (not (str/includes? text absent))))))

(deftest a-plan-without-operations-carries-no-client
  (is (not (str/includes? (text-of fixtures/least-plan :js) "Transport"))))

;; --- the two forms -----------------------------------------------------------

(def ^:private javascript
  "/**
 * Text.
 *
 * @private
 * @template T
 * @typedef {{
 *   readonly a: T,
 * }} Pair_
 */

/**
 * @template T
 * @param {T} a
 * @param {(b: T) => { c: T }} convert
 * @returns {Pair_<T>}
 */
export async function f(a, convert) {
  return /** @type {Pair_<T>} */ (a);
}

/**
 * Kept.
 */
const x = 1;

/**
 * @type {readonly number[]}
 */
const y = [];
")

(def ^:private typescript
  "/**
 * Text.
 */
type Pair_<T> = {
  readonly a: T,
};

export async function f<T>(a: T, convert: (b: T) => { c: T }): Pair_<T> {
  return (a as Pair_<T>);
}

/**
 * Kept.
 */
const x = 1;

const y: readonly number[] = [];
")

(deftest the-types-move-from-the-comments-into-the-code
  (is (= typescript (form/typescript javascript))))

(deftest no-tag-is-left-in-the-typescript
  (doseq [plan [@fixture/wire-plan fixtures/odd-plan fixtures/least-plan]]
    (is (nil? (re-find #"@(?:param|returns|type|typedef|template|private)\b.*"
                       (text-of plan :ts))))))

;; --- names -------------------------------------------------------------------

(deftest a-name-the-text-needs-gets-an-underscore
  (let [{:keys [types enums messages services] :as named} (js-names/named fixtures/odd-plan)
        fields (into {} (map (juxt :json :field))
                     (:fields (first (filter #(= "Words" (:type %)) messages))))]
    (is (= {:odd.v1/failure "Failure_" :odd.v1/message "Message" :odd.v1/problem "Problem_"
            :odd.v1/sizes "Sizes" :odd.v1/words "Words"}
           types))
    (is (= {"class" "class" "constructor" "constructor" "None" "none"}
           (select-keys fields ["class" "constructor" "None"])))
    (is (= ["none" "true" "value" "constructor" "2-of-3"]
           (map :value (:members (first enums)))))
    (is (= [["First" "firstClient" ["answer" "import" "send"]]
            ["ProblemService" "problemServiceClient" ["then_"]]]
           (map (juxt :type :client #(mapv :method (:operations %))) services)))
    (is (= ["Message" "Problem_" "Sizes" "Words" "check" "decode" "encode" "firstClient"
            "fromJson" "problemServiceClient" "toJson"]
           (js-names/exported-values named)))))

(defn- code-only
  "`text` without its comments and its texts."
  [text]
  (str/replace text #"(?s)/\*.*?\*/|//[^\n]*|\"(?:[^\"\\]|\\.)*\"|`[^`]*`" " "))

(deftest every-name-the-text-takes-from-elsewhere-is-reserved
  (let [plan @fixture/wire-plan
        of-the-plan (set (mapcat #(map :type (% (js-names/named plan)))
                                 [:enums :messages :services]))
        read (set (re-seq #"(?<![\w.])[A-Z]\w*" (code-only (text-of plan :ts))))
        type-parameter? #(= 1 (count %))
        own? #(str/ends-with? % "_")]
    (is (set/subset? #{"Object" "Promise" "Problem"} read))
    (is (= #{} (set/difference (set (remove (some-fn type-parameter? own?) read))
                               of-the-plan
                               (:types js-names/reserved))))))

(defn- one-message
  "A plan of the one message `id` with a text under each of `keys`."
  [id & keys]
  {:messages (into {} [(apply fixtures/message id
                              (map #(fixtures/field % {:kind :text} {:absent :zero :zero ""}) keys))])
   :enums {}
   :operations []})

(deftest two-parts-of-one-name-are-refused
  (are [answer plan]
       (= (merge {:status :unsupported :emitter :js/contracts :reason :js/name-collision}
                 answer)
          (js/render plan {:module "odd" :form :ts}))
    {:message :odd.v1/a :names ["lastRead"]} (one-message :odd.v1/a :last-read :b :last_read)
    {:module :types :names ["Offer"]} (update (one-message :odd.v1/offer) :messages
                                              merge (:messages (one-message :other.v1/offer)))
    {:module :types :names ["First"]} (update fixtures/odd-plan :messages
                                              merge (:messages (one-message :odd.v1/first)))
    {:service "odd.v1.First" :names ["send"]} (update fixtures/odd-plan :operations conj
                                                      (assoc (nth (:operations fixtures/odd-plan) 2)
                                                             :id :other.v1/send))))

(deftest options-that-name-no-file-are-refused
  (doseq [module [nil 'demo "" "/demo" "demo/" "a//b" "../demo" "demo.js" "a b"]]
    (testing (pr-str module)
      (is (= {:status :unsupported :emitter :js/contracts :reason :js/invalid-module
              :module module}
             (js/render fixtures/least-plan {:module module :form :js})))))
  (is (= {:status :unsupported :emitter :js/contracts :reason :js/unknown-form
          :form :mjs :known [:js :ts]}
         (js/render fixtures/least-plan {:module "demo" :form :mjs}))))

;; --- the gate, without an answer ---------------------------------------------

(deftest nothing-is-written-without-a-node
  (fixtures/with-temp-dir
    (fn [dir]
      (binding [host/*programs* {"node" (str (io/file dir "node"))}]
        (doseq [form [:js :ts]]
          (is (= {:status :unsupported :emitter :js/contracts :reason :js/gate-unavailable
                  :program "node"}
                 (js/emit! fixtures/least-plan {:module "least" :form form} dir)))))
      (is (= [] (vec (.list dir)))))))
