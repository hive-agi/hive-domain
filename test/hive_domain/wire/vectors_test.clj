(ns hive-domain.wire.vectors-test
  "The reference codec answers every case, and the cases can fail: a codec with
   one rule broken answers some of them wrong."
  (:require [clojure.set :as set]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.wire.fixture :as fixture]
            [hive-domain.wire.json :as json]
            [hive-domain.wire.text :as text]
            [hive-domain.wire.vectors :as vectors]
            [hive-dsl.result :as r]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private cases
  (delay (vectors/cases @fixture/wire-plan)))

(defn- wrong
  "The cases answered wrong by the reference codec of the plan `plan`. A codec
   that throws answers wrong."
  [plan]
  (let [answer (vectors/reference plan)]
    (vectors/wrong @cases
                   (fn [message text]
                     (try (answer message text)
                          (catch Exception thrown {"thrown" (ex-message thrown)}))))))

(deftest the-reference-codec-answers-every-case
  (is (< 700 (count @cases)))
  (is (= [] (wrong @fixture/wire-plan))))

(deftest every-reason-has-a-case
  (is (= (into #{"not-json"} (map name) json/reasons)
         (into #{} (keep #(get-in % ["problem" "reason"])) @cases))))

(deftest every-member-and-bound-is-read
  (let [read-texts (into #{} (comp (filter #(get % "json")) (map #(get % "text"))) @cases)
        holds? (fn [part] (some #(str/includes? % part) read-texts))]
    (doseq [part ["CODEC_PHASE_DRAFT" "CODEC_PHASE_LIVE_NOW" "CODEC_SIDE_LEFT" "CODEC_SIDE_RIGHT"
                  "\"percent\":0" "\"percent\":100" "\"atLeastOne\":\"1\""
                  "\"anyInt64\":\"-9007199254740991\"" "\"anyUint64\":\"9007199254740991\""
                  "\"anyFixed32\":4294967295"]]
      (is (holds? part) part))))

(deftest a-message-that-holds-itself-has-its-cases
  (let [self {:kind :message :id :t.v1/node}
        field (fn [key type absence]
                (merge {:key key :json (name key) :name (name key) :type type} absence))
        plan {:messages {:t.v1/node
                         {:id :t.v1/node
                          :name "t.v1.Node"
                          :fields [(field :next self {:absent :left-out})
                                   (field :children {:kind :list :element self}
                                          {:absent :empty :zero []})
                                   (field :label {:kind :text} {:absent :zero :zero ""})]}}
              :enums {}
              :operations []}
        cases (vectors/cases plan)]
    (is (= [] (vectors/wrong cases (vectors/reference plan))))
    (testing "and a problem below itself, in a field and in a list"
      (is (set/subset? #{["next" "label"] ["children" 1 "label"]}
                       (into #{} (keep #(get-in % ["problem" "path"])) cases))))))

(defn- plan-of
  "The plan of one message, `[key type]` or `[key type facts]` for each field,
   and of the enum `:t.v1/e` with the names `members`."
  [fields & members]
  {:messages {:t.v1/m {:id :t.v1/m
                       :name "t.v1.M"
                       :fields (mapv (fn [[key type facts]]
                                       (merge {:key key :json (name key) :name (name key)
                                               :type type :absent :left-out}
                                              facts))
                                     fields)}}
   :enums {:t.v1/e {:id :t.v1/e
                    :name "t.v1.E"
                    :members (mapv (fn [json] {:key (keyword json) :json json})
                                   members)}}
   :operations []})

(def ^:private awkward-plans
  "What an ordinary spec may hold -> a plan that holds it."
  (let [text {:kind :text}
        an-enum {:kind :enum :id :t.v1/e}
        listed (fn [element bounds] (merge {:kind :list :element element} bounds))
        mapped (fn [value bounds] (merge {:kind :map :value value} bounds))]
    (merge
     (into {}
           (for [[of-name element] {"text" text "float" {:kind :float} "boolean" {:kind :bool}
                                    "one text" {:kind :text :min 1 :max 1}
                                    "one integer" {:kind :int :min 5 :max 5}}
                 bounds [{} {:min 3} {:min 1} {:max 0} {:max 1} {:min 1 :max 1} {:min 9 :max 9}]
                 [kind container] {"list" listed "map" mapped}]
             [(str "a " kind " of " of-name " " bounds)
              (plan-of [[:a (container element bounds)]])]))
     {"no field at all" (plan-of [])
      "fields named as the unknown ones were" (plan-of [[:zz text] [:yy text]])
      "a field named zz in a message below"
      (assoc-in (plan-of [[:a {:kind :message :id :t.v1/n}]]) [:messages :t.v1/n]
                {:id :t.v1/n :name "t.v1.N"
                 :fields [{:key :zz :json "zz" :name "zz" :type text :absent :refused}]})
      "fields named as what an object inherits"
      (plan-of [[:constructor text] [:toString text] [:__proto__ text]])
      "members in lower case" (plan-of [[:a an-enum]] "draft" "live")
      "members named as other tries are" (plan-of [[:a an-enum]] "" "toString" "constructor"
                                                  "__proto__" "DRAFT" "draft" "draft ")
      "two fields that swap their names"
      (plan-of [[:foo text {:json "bar"}] [:bar text {:json "foo"}]])
      "a text of nothing" (plan-of [[:a {:kind :text :max 0}]])
      "an integer of one value" (plan-of [[:a {:kind :int-text :min 7 :max 7}]])
      "integers below zero" (plan-of [[:a {:kind :int :min -9 :max -3}]])})))

(deftest the-reference-codec-answers-the-cases-of-awkward-plans
  (doseq [[what plan] awkward-plans]
    (testing what
      (is (= [] (map #(select-keys % ["note" "text" "problem" "json" "answer"])
                     (vectors/wrong (vectors/cases plan) (vectors/reference plan))))))))

;; --- broken codecs -----------------------------------------------------------

(defn- refused [reason]
  (r/err :wire/refused {:path [] :reason reason}))

(def ^:private broken-rules
  "What a careless codec does -> the reference codec's private var it replaces,
   and with what."
  {"any text of an integer"
   [#'json/integer-text? (fn [text] (some? (parse-long text)))]

   "any digit of Unicode"
   [#'json/digits (fn [character] (Character/isDigit (char character)))]

   "no bounds"
   [#'json/within (fn [_type n] (r/ok n))]

   "bounds left out"
   [#'json/within (fn [{:keys [min max]} n]
                    (cond (<= n min) (refused :too-small)
                          (<= max n) (refused :too-large)
                          :else (r/ok n)))]

   "a fraction rounded"
   [#'json/whole (fn [x] (when (< (abs (double x)) 1.0e300) (Math/round (double x))))]

   "text counted in code points"
   [#'json/sized (fn [{:keys [min max]} x]
                   (let [size (if (string? x) (.codePointCount ^String x 0 (count x)) (count x))]
                     (cond (and min (< size min)) (refused :too-short)
                           (and max (< max size)) (refused :too-long)
                           :else (r/ok x))))]

   "half a surrogate pair let through"
   [#'json/unicode? (constantly true)]

   "a level too few"
   [#'json/max-depth (dec json/max-depth)]

   "a text too deep for no JSON"
   [#'text/too-deep (refused :not-json)]

   "31 days in every month"
   [#'json/days-in-month (constantly 31)]

   "a leap year every fourth"
   [#'json/days-in-month (fn [year month]
                           (if (= 2 month)
                             (if (zero? (mod year 4)) 29 28)
                             (get [31 28 31 30 31 30 31 31 30 31 30 31] (dec month) 0)))]

   "infinity for a number"
   [#'json/finite? (constantly true)]

   "an unknown field ignored"
   [#'json/unknown-keys (constantly nil)]

   "the last unknown field reported"
   [#'json/unknown-keys (fn [from fields x]
                          (reverse (sort (reduce disj (set (keys x)) (map from fields)))))]})

(deftest a-broken-rule-turns-the-cases-red
  (doseq [[mistake [rule replacement]] broken-rules]
    (testing mistake
      (is (seq (with-redefs-fn {rule replacement} #(wrong @fixture/wire-plan)))))))

(def ^:private bounded-plan
  "A plan with a bounded list, map and text, a float and a timestamp."
  (plan-of [[:list {:kind :list :element {:kind :text :max 3} :min 2 :max 3}]
            [:map {:kind :map :value {:kind :float} :min 2 :max 3}]
            [:float {:kind :float}]
            [:time {:kind :timestamp}]]))

(defn- with-leaf
  "`side` of the reference codec with `convert` for the wire types of `kind`."
  [side kind convert]
  (assoc-in side [:leaf kind] convert))

(defn- parts-first
  "The conversion `convert-parts` of a list or a map with the size checked
   after the parts."
  [convert-parts]
  (fn [type x convert]
    (r/bind (convert-parts (dissoc type :min :max) x convert)
            (fn [_parts-are-right] (convert-parts type x convert)))))

(def ^:private codecs-that-passed
  "What a wrong codec does that once answered every case right -> the private
   vars of the reference codec it replaces, and with what."
  {"a zero written with its sign"
   (let [signed (fn [_type x]
                  (cond (not (number? x)) (refused :not-a-number)
                        (Double/isInfinite (double x)) (refused :not-finite)
                        :else (r/ok (double x))))]
     {#'json/reading (with-leaf @#'json/reading :float signed)
      #'json/writing (with-leaf @#'json/writing :float signed)})

   "the fraction of a timestamp shortened"
   {#'json/writing (with-leaf @#'json/writing :timestamp
                              (fn [_type x] (r/ok (str/replace x "000Z" "Z"))))}

   "the parts of a list before its size"
   {#'json/convert-list (parts-first @#'json/convert-list)}

   "the parts of a map before its size"
   {#'json/convert-map (parts-first @#'json/convert-map)}

   "the last bad part reported"
   (let [gather @#'json/gather]
     {#'json/gather (fn [into add parts convert]
                      (let [backwards (gather [] (fn [_ _ _] []) (reverse parts) convert)]
                        (if (r/err? backwards) backwards (gather into add parts convert))))})

   "an unknown field reported after a bad one"
   (let [convert-message @#'json/convert-message]
     {#'json/convert-message
      (fn [{:keys [from] :as side} {:keys [fields] :as message} x convert]
        (let [known (when (map? x)
                      (convert-message side message (select-keys x (map from fields)) convert))]
          (if (and known (r/err? known)) known (convert-message side message x convert))))})

   "the names an object inherits ignored"
   (let [unknown-keys @#'json/unknown-keys]
     {#'json/unknown-keys (fn [from fields x]
                            (remove #{"constructor" "toString" "__proto__"}
                                    (unknown-keys from fields x)))})

   "unknown fields in the order of their code points"
   (let [unknown-keys @#'json/unknown-keys]
     {#'json/unknown-keys (fn [from fields x]
                            (sort-by #(vec (.toArray (.codePoints ^String (str %))))
                                     (unknown-keys from fields x)))})})

(defn- wrong-of-bounded
  "The cases of the bounded plan that the reference codec answers wrong."
  []
  (vectors/wrong (vectors/cases bounded-plan) (vectors/reference bounded-plan)))

(deftest a-codec-that-once-passed-turns-the-cases-red
  (is (= [] (wrong-of-bounded)))
  (doseq [[mistake replaced] codecs-that-passed]
    (testing mistake
      (is (seq (with-redefs-fn replaced wrong-of-bounded))))))

(def ^:private node-plan
  "One message that may hold itself, and a list it writes empty."
  (plan-of [[:next {:kind :message :id :t.v1/m}]
            [:tags {:kind :list :element {:kind :text}} {:absent :empty :zero []}]]))

(def ^:private answers-that-passed
  "What a wrong codec does that once answered every case right -> the plan whose
   cases show it, and the wrong answer made of `answer`, the right codec, for a
   message and a text."
  {"no Unicode asked of the name of an unknown field"
   [bounded-plan
    (fn [answer message text]
      (let [given (answer message text)]
        (if (= {"path" ["\ud800"] "reason" "unknown-field"} (get given "problem"))
          {"problem" {"path" [] "reason" "not-unicode"}}
          given)))]

   "an innermost empty object that is no level"
   [bounded-plan
    (fn [answer message text]
      (let [given (answer message text)]
        (if (= "too-deep" (get-in given ["problem" "reason"]))
          (answer message (str/replace text "{}" "1"))
          given)))]

   "a zero with a sign refused for an integer"
   [(plan-of [[:a {:kind :int :min -9 :max 9}]])
    (fn [answer message text]
      (if (str/includes? text "-0}")
        {"problem" {"path" ["a"] "reason" "not-an-integer"}}
        (answer message text)))]

   "an exponent refused for an integer"
   [(plan-of [[:a {:kind :int :min -9 :max 999}]])
    (fn [answer message text]
      (if (re-find #"[0-9][eE]" text)
        {"problem" {"path" ["a"] "reason" "not-an-integer"}}
        (answer message text)))]

   "the levels of the value counted for those of the text"
   [node-plan
    (fn [answer message text]
      (let [given (answer message text)]
        (if (contains? given "unwritten") {"json" text} given)))]})

(deftest an-answer-that-once-passed-turns-the-cases-red
  (doseq [[mistake [plan wrong-answer]] answers-that-passed]
    (testing mistake
      (let [cases (vectors/cases plan)
            answer (vectors/reference plan)]
        (is (= [] (vectors/wrong cases answer)))
        (is (seq (vectors/wrong cases (partial wrong-answer answer))))))))

(deftest a-message-that-holds-itself-is-asked-at-the-last-level
  (let [cases (filter #(str/includes? (get % "note") "next: ") (vectors/cases node-plan))
        deep (filter #(< 98 (count (re-seq #"\{" (get % "text")))) cases)]
    (is (= [[99 "json"] [100 "unwritten"] [101 "problem"]]
           (for [{:strs [text] :as asked} deep]
             [(count (re-seq #"\{" text))
              (some #(when (contains? asked %) %) ["json" "unwritten" "problem"])])))))

(deftest the-document-survives-utf-8
  (let [document (vectors/document @fixture/wire-plan)]
    (is (= document (String. (.getBytes ^String document "UTF-8") "UTF-8")))))

(deftest some-mistakes-only-the-gate-of-an-emitter-can-see
  (testing "a writer without bounds: no case hands a writer a bad value"
    (is (= [] (with-redefs-fn
                {#'json/writing (-> @#'json/writing
                                    (with-leaf :text (fn [_type x] (r/ok x)))
                                    (with-leaf :float (fn [_type x] (r/ok (+ 0.0 x)))))}
                wrong-of-bounded))))
  (testing "two members with their keys swapped in reader and writer"
    (let [plan (plan-of [[:a {:kind :enum :id :t.v1/e}]] "X" "Y")
          swapped (assoc-in plan [:enums :t.v1/e :members]
                            [{:key :Y :json "X"} {:key :X :json "Y"}])]
      (is (= [] (vectors/wrong (vectors/cases plan) (vectors/reference swapped))))))
  (testing "two fields of one type with their keys swapped in reader and writer"
    (let [plan (plan-of [[:a {:kind :text}] [:b {:kind :text}]])
          swapped (plan-of [[:b {:kind :text} {:json "a"}] [:a {:kind :text} {:json "b"}]])]
      (is (= [] (vectors/wrong (vectors/cases plan) (vectors/reference swapped)))))))

(defn- with-fields
  "The plan of the fixture with `(change field)` for each field."
  [change]
  (update @fixture/wire-plan :messages update-vals
          (fn [message] (update message :fields #(mapv change %)))))

(defn- absent-as
  "The plan where a missing key means `to` wherever it means `from`."
  [from to]
  (with-fields (fn [field] (cond-> field (= from (:absent field)) (assoc :absent to)))))

(def ^:private broken-plans
  "What a codec made from a wrong plan does -> that plan."
  {"a missing field let through" (delay (absent-as :refused :left-out))
   "no zero for an absent scalar" (delay (absent-as :zero :left-out))
   "no empty list for an absent one" (delay (absent-as :empty :left-out))
   "an optional field required" (delay (absent-as :left-out :refused))
   "the names of the proto file" (delay (with-fields #(assoc % :json (:name %))))
   "UNSPECIFIED for a member"
   (delay (update @fixture/wire-plan :enums update-vals
                  (fn [{:keys [unspecified] :as enum}]
                    (cond-> enum
                      unspecified (update :members conj {:key :unspecified
                                                         :json unspecified})))))
   "a member forgotten"
   (delay (update-in @fixture/wire-plan [:enums :hive.domain.test.v1/codec-phase :members]
                     subvec 1))
   "the fields in another order"
   (delay (update @fixture/wire-plan :messages update-vals
                  (fn [message] (update message :fields (comp vec reverse)))))})

(deftest a-broken-plan-turns-the-cases-red
  (doseq [[mistake plan] broken-plans]
    (testing mistake
      (is (seq (wrong @plan))))))

;; --- the document and the judge ----------------------------------------------

(deftest the-document-holds-the-cases
  (is (= @cases (get (:ok (text/parse (vectors/document @fixture/wire-plan))) "cases"))))

(deftest numbers-are-compared-as-doubles
  (is (vectors/same-json? "{\"a\":[5,1e2]}" "{ \"a\": [5.0, 100] }"))
  (is (not (vectors/same-json? "{\"a\":5}" "{\"a\":\"5\"}")))
  (testing "but a zero with a sign is another text"
    (is (vectors/same-json? "[0]" "[0.0]"))
    (is (not (vectors/same-json? "[0]" "[-0.0]")))
    (is (not (vectors/same-json? "[0]" "[-0]"))))
  (is (not (vectors/same-json? "{\"a\":5}" "{\"a\":5,\"b\":null}")))
  (is (not (vectors/same-json? "nul" "nul"))))

(deftest the-judge-names-what-a-codec-answered
  (let [expected {"type" "t.v1.M" "note" "" "text" "{}"
                  "problem" {"path" ["a"] "reason" "missing"}}]
    (is (= [] (vectors/wrong [expected] (constantly {"problem" {"path" ["a"] "reason" "missing"}}))))
    (doseq [answer [{"problem" {"path" ["b"] "reason" "missing"}}
                    {"problem" {"path" ["a"] "reason" "too-short"}}
                    {"json" "{}"}
                    nil]]
      (is (= [(assoc expected "answer" answer)]
             (vectors/wrong [expected] (constantly answer)))))))
