(ns hive-domain.wire.json-test
  "The reference codec against the DomainSpec itself: what it reads is a value
   of the spec, and what it writes of a value it reads back. The rules of the
   JSON form are held by the cases of `hive-domain.wire.vectors-test`."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.contract :as contract]
            [hive-domain.wire.fixture :as fixture]
            [hive-domain.wire.json :as json]
            [hive-domain.wire.text :as text]
            [hive-domain.wire.vectors :as vectors]
            [hive-dsl.result :as r]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private decode (delay (text/decoder @fixture/wire-plan)))
(def ^:private write (delay (json/writer @fixture/wire-plan)))
(def ^:private read-json (delay (json/reader @fixture/wire-plan)))

(def ^:private offer :hive.domain.test.v1/codec-offer)
(def ^:private money :hive.domain.test.v1/codec-money)
(def ^:private numbers :hive.domain.test.v1/codec-numbers)

(def ^:private an-offer
  {:offer-id "o-1"
   :price {:minor-units 45900 :currency-code "BRL"}
   :phase :live-now
   :side :left
   :paid true
   :rank 0
   :placed-at "2026-12-22T23:20:00Z"
   :tags []
   :lines [{:minor-units 1 :currency-code "BRL"}]
   :history [:draft :live-now]
   :weights [0.5]
   :counts [7]
   :features {"margin" 0.25}
   :labels {}
   :flags {"hot" true}
   :by-shop {}
   :phase-by-shop {"a" :draft}
   :display-name ""
   :seen-at []})

(def ^:private an-offer-as-json
  {"offerId" "o-1"
   "price" {"minorUnits" "45900" "currencyCode" "BRL"}
   "phase" "CODEC_PHASE_LIVE_NOW"
   "side" "CODEC_SIDE_LEFT"
   "paid" true
   "rank" 0
   "placedAt" "2026-12-22T23:20:00Z"
   "tags" []
   "lines" [{"minorUnits" "1" "currencyCode" "BRL"}]
   "history" ["CODEC_PHASE_DRAFT" "CODEC_PHASE_LIVE_NOW"]
   "weights" [0.5]
   "counts" ["7"]
   "features" {"margin" 0.25}
   "labels" {}
   "flags" {"hot" true}
   "byShop" {}
   "phaseByShop" {"a" "CODEC_PHASE_DRAFT"}
   "customLabel" ""
   "seenAt" []})

(deftest a-value-is-written-under-the-names-of-the-wire
  (is (= {:ok an-offer-as-json} (@write offer an-offer)))
  (is (= {:ok an-offer} (@read-json offer an-offer-as-json))))

(deftest a-list-the-value-leaves-out-is-written-empty
  (is (= {:ok an-offer-as-json}
         (@write offer (dissoc an-offer :tags :labels :by-shop :seen-at)))))

(deftest what-is-read-is-a-value-of-the-spec
  (let [problem (contract/validator @fixture/spec)
        ids (into {} (map (juxt :name :id)) (vals (:messages @fixture/wire-plan)))
        read-cases (filter #(get % "json") (vectors/cases @fixture/wire-plan))]
    (is (seq read-cases))
    (doseq [{:strs [type text note]} read-cases]
      (is (nil? (problem (get ids type) (:ok (@decode (get ids type) text)))) note))))

(defn- walked
  "`x`, a value of the wire type `type`, with `(leaf kind part)` for each part
   that holds no other, and with the lists and maps a message leaves out when
   `fill?`."
  [{:keys [leaf fill?] :as how} {:keys [kind id] :as type} x]
  (case kind
    :message (reduce (fn [message {:keys [key type absent zero]}]
                       (cond
                         (contains? message key) (update message key #(walked how type %))
                         (and fill? (= :empty absent)) (assoc message key zero)
                         :else message))
                     x
                     (get-in @fixture/wire-plan [:messages id :fields]))
    :list (mapv #(walked how (:element type) %) x)
    :map (update-vals x #(walked how (:value type) %))
    (leaf kind x)))

(defn- a-timestamp
  "The text of an instant that the text `x` picks: the spec takes any text for a
   timestamp, and the wire does not."
  [x]
  (str (java.time.Instant/ofEpochSecond (mod (hash x) 4000000000))))

(deftest every-generated-value-comes-back
  (testing "a float of the spec may be an integer; it comes back as a double"
    (let [generate (contract/generator @fixture/spec {:size 30})
          decode @decode
          encode (text/encoder @fixture/wire-plan)
          ids (keys (:messages @fixture/wire-plan))
          given (fn [kind x] (cond-> x (= :timestamp kind) a-timestamp))
          read-back (fn [kind x] (cond-> x (= :float kind) double))]
      (is (= 4 (count ids)))
      (doseq [id ids, index (range 100)]
        (let [type {:kind :message :id id}
              value (walked {:leaf given} type (generate id index))]
          (is (= {:ok (walked {:leaf read-back :fill? true} type value)}
                 (r/bind (encode id value) #(decode id %)))
              (pr-str value)))))))

(def ^:private values-out-of-the-spec
  "What a program may hand the writer -> the path and the reason it is refused
   for. The path has the keys of the value."
  {[money {:minor-units 1}] [[:currency-code] :missing]
   [money {:currency-code "BRL"}] [[:minor-units] :missing]
   [money {:minor-units 1 :currency-code "BR"}] [[:currency-code] :too-short]
   [money {:minor-units 1.0 :currency-code "BRL"}] [[:minor-units] :not-an-integer]
   [money {:minor-units "1" :currency-code "BRL"}] [[:minor-units] :not-a-number]
   [money {:minor-units 9007199254740992 :currency-code "BRL"}] [[:minor-units] :too-large]
   [money {:minor-units 1 :currency-code "BRL" :note ""}] [[:note] :unknown-field]
   [money {"minorUnits" "1" "currencyCode" "BRL"}] [["currencyCode"] :unknown-field]
   [money nil] [[] :not-an-object]
   [offer (assoc an-offer :phase "CODEC_PHASE_DRAFT")] [[:phase] :unknown-name]
   [offer (assoc an-offer :phase :unspecified)] [[:phase] :unknown-name]
   [offer (assoc an-offer :note nil)] [[:note] :not-a-string]
   [offer (assoc an-offer :weights [0.5 ##NaN])] [[:weights 1] :not-finite]
   [offer (assoc an-offer :features {"a" ##Inf})] [[:features "a"] :not-finite]
   [offer (assoc an-offer :features {:a 1.0})] [[:features :a] :not-a-string]
   [offer (assoc an-offer :lines {})] [[:lines] :not-an-array]
   [offer (assoc an-offer :placed-at "2026-12-22")] [[:placed-at] :not-a-timestamp]})

(deftest a-value-out-of-the-spec-is-not-written
  (doseq [[[id value] [path reason]] values-out-of-the-spec]
    (is (= {:error :wire/refused :path path :reason reason}
           (select-keys (@write id value) [:error :path :reason :ok]))
        (pr-str value))))

(def ^:private small-plan
  "One message with a text of 2 at most, a map of 1 at most, a timestamp, an
   enum and a 64 bit integer."
  (let [field (fn [key type]
                {:key key :json (name key) :name (name key) :type type :absent :left-out})]
    {:messages {:t.v1/m {:id :t.v1/m
                         :name "t.v1.M"
                         :fields [(field :a {:kind :text :max 2})
                                  (field :b {:kind :map :max 1 :value {:kind :bool}})
                                  (field :c {:kind :timestamp})
                                  (field :d {:kind :enum :id :t.v1/e})
                                  (field :e {:kind :int-text :min 0 :max 9})]}}
     :enums {:t.v1/e {:id :t.v1/e :name "t.v1.E" :members [{:key :x :json "X"}]}}
     :operations []}))

(def ^:private broken-text
  "Texts that are no Unicode: a surrogate without its other half."
  ["\ud800" "\udc00" "a\ud83d" "\udcb0\ud83d" "\ud83d\ud83d\udcb0"])

(deftest a-text-is-unicode
  (let [read-small (json/reader small-plan)
        write-small (json/writer small-plan)
        decode-small (text/decoder small-plan)
        problem (juxt :path :reason)]
    (doseq [broken broken-text]
      (testing (pr-str (map int broken))
        (testing "a text: after its kind, before its size"
          (is (= [["a"] :not-unicode] (problem (read-small :t.v1/m {"a" broken}))))
          (is (= [[:a] :not-unicode] (problem (write-small :t.v1/m {:a broken}))))
          (is (= [["a"] :not-unicode] (problem (read-small :t.v1/m {"a" (str "long" broken)})))))
        (testing "every other text"
          (doseq [field ["c" "d" "e"]]
            (is (= [[field] :not-unicode] (problem (read-small :t.v1/m {field broken})))))
          (is (= [[:c] :not-unicode] (problem (write-small :t.v1/m {:c broken})))))
        (testing "a key of a map: the path is the map's own, the size comes first"
          (is (= [["b"] :not-unicode] (problem (read-small :t.v1/m {"b" {broken 1}}))))
          (is (= [[:b] :not-unicode] (problem (write-small :t.v1/m {:b {broken 1}}))))
          (is (= [["b"] :too-long] (problem (read-small :t.v1/m {"b" {broken true "k" true}})))))
        (testing "the name of an unknown field is an unknown field"
          (is (= [[broken] :unknown-field] (problem (read-small :t.v1/m {broken 1})))))))
    (testing "as JSON text, where an escape makes one"
      (is (= [["a"] :not-unicode] (problem (decode-small :t.v1/m "{\"a\":\"\\ud800\"}"))))
      (is (= {:ok {:a "\ud83d\udcb0"}}
             (decode-small :t.v1/m "{\"a\":\"\\ud83d\\udcb0\"}"))))
    (testing "whole pairs are text"
      (is (= {:ok {:a "\ud83d\udcb0"}} (read-small :t.v1/m {"a" "\ud83d\udcb0"}))))))

(def ^:private texts-with-half-a-pair-in-a-name
  "JSON text for the small plan with an escaped surrogate in a name -> what the
   decoder answers: the value, or the path and the reason."
  {;; an unknown field is unknown whatever its name holds
   "{\"\\ud800\":1}" [["\ud800"] :unknown-field]
   "{\"\\uD800\":1}" [["\ud800"] :unknown-field]
   "{\"\\uDbFf\":1}" [["\udbff"] :unknown-field]
   "{\"\\udc00\":1}" [["\udc00"] :unknown-field]
   ;; a key of a map is no text, at the path of the map
   "{\"b\":{\"\\ud800\":true}}" [["b"] :not-unicode]
   "{\"b\":{\"\\udcb0\\ud83d\":true}}" [["b"] :not-unicode]
   ;; two backslashes are one character, and what follows them is no escape
   "{\"\\ud800\":1,\"\\\\ud800\":1}" [["\\ud800"] :unknown-field]
   "{\"\\\\\\ud800\":1}" [["\\\ud800"] :unknown-field]
   ;; a whole pair beside a half stays a pair
   "{\"a\":\"\\ud83d\\udcb0\",\"b\":{\"\\ud800\":true}}" [["b"] :not-unicode]
   "{\"\\udc00\":1,\"\\ud83d\\udcb0\":1}" [["\ud83d\udcb0"] :unknown-field]})

(deftest half-a-pair-in-a-name-is-refused-by-the-rules
  (let [decode-small (partial (text/decoder small-plan) :t.v1/m)]
    (doseq [[text answer] texts-with-half-a-pair-in-a-name]
      (is (= answer ((juxt :path :reason) (decode-small text))) text))))

(deftest a-broken-text-with-half-a-pair-is-no-json
  (let [decode-small (partial (text/decoder small-plan) :t.v1/m)]
    (doseq [text ["{\"\\ud800\":1,}" "{\"\\ud800\":1" "{\"\\ud800\":1,\"\\ud8" "{\"\\ud8"
                  "{\"\\ud800\":1,\"\\" "{\"\\ud800\":1,\"\\ud8zz\":1}" "\\ud800"]]
      (is (= [[] :not-json] ((juxt :path :reason) (decode-small text))) text))))

(deftest an-escaped-half-beside-its-raw-other-half-is-the-pair
  (let [decode-small (partial (text/decoder small-plan) :t.v1/m)]
    (doseq [pair ["\\ud83d\udcb0" "\ud83d\\udcb0"]]
      (is (= {:ok {:a "\ud83d\udcb0"}} (decode-small (str "{\"a\":\"" pair "\"}"))))
      (is (= {:ok {:b {"\ud83d\udcb0" true}}}
             (decode-small (str "{\"b\":{\"" pair "\":true}}")))))))

(deftest a-text-too-deep-is-read-once
  (let [looked-again (atom 0)]
    (with-redefs-fn {#'text/lone-surrogates-as-chars (fn [_text] (swap! looked-again inc) nil)}
      #(is (= {:path [] :reason :too-deep}
              (select-keys (text/parse (str "{\"b\":" (apply str (repeat 101 "["))
                                            "\"\\ud800\""))
                           [:path :reason :ok]))))
    (is (= 0 @looked-again))))

(def ^:private node-plan
  "One message that may hold itself, in a field and in a list."
  (let [self {:kind :message :id :t.v1/node}]
    {:messages {:t.v1/node {:id :t.v1/node
                            :name "t.v1.Node"
                            :fields [{:key :next :json "next" :name "next" :type self
                                      :absent :left-out}
                                     {:key :all :json "all" :name "all"
                                      :type {:kind :list :element self}
                                      :absent :left-out}]}}
     :enums {}
     :operations []}))

(defn- nested
  "`n` objects, each but the last holding the next under `key`."
  [n key]
  (nth (iterate (fn [inner] {key inner}) {}) (dec n)))

(defn- brackets
  "The JSON text of an object that holds `n` lists, each in the other, under
   `key`."
  [n key]
  (str "{\"" key "\":" (apply str (repeat n "[")) (apply str (repeat n "]")) "}"))

(deftest a-value-nests-a-hundred-deep
  (let [read-node (json/reader node-plan)
        write-node (json/writer node-plan)
        decode-node (text/decoder node-plan)
        encode-node (text/encoder node-plan)
        too-deep {:error :wire/refused :path [] :reason :too-deep}
        answer #(select-keys % [:error :path :reason])]
    (testing "a hundred is read and written"
      (is (= {:ok (nested 100 :next)} (read-node :t.v1/node (nested 100 "next"))))
      (is (= {:ok (nested 100 "next")} (write-node :t.v1/node (nested 100 :next))))
      (is (= {:ok (nested 100 :next)}
             (r/bind (encode-node :t.v1/node (nested 100 :next))
                     #(decode-node :t.v1/node %)))))
    (testing "one more is refused, however much more it is"
      (doseq [n [101 1000 100000]]
        (is (= too-deep (answer (read-node :t.v1/node (nested n "next")))))
        (is (= too-deep (answer (write-node :t.v1/node (nested n :next)))))
        (is (= too-deep (answer (encode-node :t.v1/node (nested n :next)))))))
    (testing "a list counts as an object does"
      (is (= ["unknown"] (:path (decode-node :t.v1/node (brackets 99 "unknown")))))
      (is (= too-deep (answer (decode-node :t.v1/node (brackets 100 "unknown"))))))
    (testing "it is found before any field, also in a text no parser follows"
      (doseq [n [101 1000 100000]]
        (is (= too-deep (answer (decode-node :t.v1/node (brackets n "unknown"))))))
      (is (= too-deep (answer (write-node :t.v1/node {:unknown (nested 100 :next)})))))))

(deftest the-writer-counts-the-levels-of-what-it-writes
  (let [plan (update-in node-plan [:messages :t.v1/node :fields 1]
                        assoc :absent :empty :zero [])
        decode-node (partial (text/decoder plan) :t.v1/node)
        encode-node (partial (text/encoder plan) :t.v1/node)
        problem (juxt :path :reason)]
    (testing "a list that is left out is written, and is a level"
      (is (= [[] :too-deep] (problem (encode-node (nested 100 :next)))))
      (is (= true (r/ok? (r/bind (encode-node (nested 99 :next)) decode-node)))))
    (testing "so a text of a hundred levels may be read and not written back"
      (let [read-it (decode-node (str (apply str (repeat 99 "{\"next\":")) "{}"
                                      (apply str (repeat 99 "}"))))]
        (is (r/ok? read-it))
        (is (= [[] :too-deep] (problem (r/bind read-it encode-node))))))))

(def ^:private long-plan
  "One message with an integer, a float, a text and a map, none of them needed."
  {:messages {:t.v1/m {:id :t.v1/m
                       :name "t.v1.M"
                       :fields (vec (for [[key type] {:int {:kind :int :min 0 :max 9}
                                                      :float {:kind :float}
                                                      :text {:kind :text}
                                                      :map {:kind :map :value {:kind :bool}}}]
                                      {:key key :json (name key) :name (name key) :type type
                                       :absent :left-out}))}}
   :enums {}
   :operations []})

(defn- within-time
  "What `f` answers, or `:too-slow`: a cost that grows with the square of a
   million digits is minutes."
  [f]
  (let [answer (future (f))
        given (deref answer 20000 :too-slow)]
    (future-cancel answer)
    given))

(deftest a-length-is-no-reason-to-refuse
  (let [decode-long (partial (text/decoder long-plan) :t.v1/m)
        encode-long (partial (text/encoder long-plan) :t.v1/m)
        ones (fn [n] (apply str (repeat n "1")))]
    (testing "a number is what the nearest double says, however many digits it has"
      (doseq [n [400 401 1001 1000000]]
        (testing n
          (is (= {:ok {:float 0.1111111111111111}}
                 (within-time #(decode-long (str "{\"float\":0." (ones n) "}")))))
          (is (= [["int"] :not-an-integer]
                 (within-time #((juxt :path :reason) (decode-long (str "{\"int\":" (ones n) "}"))))))
          (is (= [["float"] :not-finite]
                 (within-time #((juxt :path :reason)
                                (decode-long (str "{\"float\":-" (ones n) "}"))))))))
      (testing "an integer of 309 digits is one a double can hold"
        (is (= [["int"] :too-large] ((juxt :path :reason) (decode-long (str "{\"int\":" (ones 309) "}")))))
        (is (= {:ok {:float (parse-double (ones 309))}}
               (decode-long (str "{\"float\":" (ones 309) "}"))))))
    (testing "a long key and a long text are read as they were written"
      (doseq [value [{:map {(apply str (repeat 50001 "k")) true}}
                     {:text (apply str (repeat 20000001 "t"))}]]
        (is (= true (= {:ok value} (r/bind (encode-long value) decode-long))))))))

(deftest a-nil-key-is-refused
  (let [problem (juxt :path :reason)
        write-small (json/writer small-plan)]
    (is (= [[nil] :unknown-field] (problem (write-small :t.v1/m {:a "1" nil 5}))))
    (is (= [[nil] :unknown-field] (problem (write-small :t.v1/m {:a "1" nil 5 :zzz 1}))))
    (is (= [[:b nil] :not-a-string] (problem (write-small :t.v1/m {:b {nil true}}))))
    (testing "of several keys that are no text, the least as it is printed"
      (let [write-long (json/writer long-plan)
            odd [nil :a :z 'b 7 1.5 [1]]]
        (doseq [keys-in-order [odd (reverse odd) (sort-by hash odd)]]
          (is (= [[:map 1.5] :not-a-string]
                 (problem (write-long :t.v1/m {:map (apply array-map
                                                           (interleave keys-in-order
                                                                       (repeat true)))})))))))))

(deftest the-last-of-two-equal-keys-counts
  (let [decode-long (partial (text/decoder long-plan) :t.v1/m)]
    (is (= {:ok {:text "2"}} (decode-long "{\"text\":\"1\",\"text\":\"2\"}")))
    (is (= {:ok {:text "2"}} (decode-long "{\"text\":1,\"text\":\"2\"}")))
    (is (= {:ok {:map {"a" false}}} (decode-long "{\"map\":{\"a\":true,\"a\":false}}")))))

(deftest a-zero-has-no-sign
  (let [encode-long (partial (text/encoder long-plan) :t.v1/m)
        decode-long (partial (text/decoder long-plan) :t.v1/m)
        unsigned? (fn [zero] (= 0 (Double/doubleToRawLongBits (double zero))))]
    (is (= {:ok "{\"float\":0.0}"} (encode-long {:float -0.0})))
    (doseq [zero ["-0" "-0.0" "-0e5" "-1e-400"]]
      (is (unsigned? (get-in (decode-long (str "{\"float\":" zero "}")) [:ok :float])) zero))))

(deftest an-unknown-message-is-a-mistake-of-the-caller
  (doseq [convert [@write @read-json], id [:hive.domain.test.v1/codec-phase :no/such]]
    (is (= :wire/unknown-message
           (try (convert id {})
                (catch clojure.lang.ExceptionInfo thrown (:error (ex-data thrown))))))))

(deftest a-text-is-exactly-one-json-value
  (testing "the reader's answer for what is no JSON has no path"
    (is (= {:error :wire/refused :path [] :reason :not-json}
           (select-keys (@decode money "{} {}") [:error :path :reason :ok]))))
  (testing "space around the value is part of the JSON"
    (is (= {:ok {:minor-units 0 :currency-code "BRL"}}
           (@decode money " {\"currencyCode\": \"BRL\"}\n")))))
