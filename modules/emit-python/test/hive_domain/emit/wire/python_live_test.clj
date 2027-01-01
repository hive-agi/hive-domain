(ns hive-domain.emit.wire.python-live-test
  "The Python contracts emitter against a real Python: every plan passes its gate,
   and a wrong text turns it red. The annotations are never checked here.

   Skipped, with one `SKIP:` line each, when `python3` on PATH is absent or older
   than 3.10: a machine without it proves nothing either way."
  (:require [clojure.java.io :as io]
            [clojure.java.shell :as shell]
            [clojure.set :as set]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.emit.wire.fixtures :as fixtures]
            [hive-domain.emit.wire.python :as python]
            [hive-domain.emit.wire.python.gate :as gate]
            [hive-domain.emit.wire.python.names :as python-names]
            [hive-domain.wire.fixture :as fixture]
            [hive-domain.wire.vectors :as vectors]
            [jsonista.core :as json]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private python?
  (delay (try (zero? (:exit (shell/sh "python3" "-I" "-c"
                                      "import sys; sys.exit(sys.version_info < (3, 10))")))
              (catch java.io.IOException _absent false))))

(defmacro ^:private with-python
  "Run `body` when there is a Python that can run the generated text."
  [& body]
  `(if @python?
     (do ~@body)
     (println "SKIP: no python3 of 3.10 or later on PATH, a live Python contracts test did not run")))

(defn- text-of [plan]
  (first (vals (:files (python/render plan {:module 'demo.contracts})))))

(defn- checked
  "The gate's refusal of `text` as the contracts of `plan`, or nil."
  [plan text]
  (try (gate/check! text 'demo.contracts plan (python-names/named plan))
       nil
       (catch clojure.lang.ExceptionInfo e (ex-data e))))

;; --- the gate, green ---------------------------------------------------------

(deftest ^:integration every-plan-passes-its-gate-and-is-written
  (with-python
    (doseq [[title plan] {"fixture" @fixture/wire-plan
                          "odd" fixtures/odd-plan
                          "deep" fixtures/deep-plan
                          "least" fixtures/least-plan}]
      (testing title
        (fixtures/with-temp-dir
          (fn [dir]
            (let [{:keys [status gate written files] :as answer}
                  (python/emit! plan {:module 'demo.contracts} dir)
                  cases (count (vectors/cases plan))]
              (is (= :emitted status) (pr-str (select-keys answer [:reason :step :lines])))
              (is (= {:host :python :cases cases
                      :checks (+ 1 cases (count (:enums plan)) (count (:operations plan)))}
                     (dissoc gate :version)))
              (is (nil? files))
              (is (= [(str (io/file dir "demo" "contracts.py"))] (map str written)))
              (is (= (text-of plan) (slurp (first written)))))))))))

(deftest ^:integration every-name-the-text-takes-from-elsewhere-is-reserved
  (with-python
    (let [reader (str (io/file (io/resource "hive_domain/emit/web/python_names.py")))
          {:keys [out]} (shell/sh "python3" "-I" reader
                                  :in (text-of @fixture/wire-plan))
          {:keys [builtins imported]} (json/read-value out json/keyword-keys-object-mapper)
          upper-case? #(Character/isUpperCase (char (first %)))]
      (is (< 10 (count builtins)))
      (is (= #{} (set/difference (set (filter upper-case? (concat builtins imported)))
                                 (:classes python-names/reserved)))))))

;; --- the gate, red -----------------------------------------------------------

(def ^:private wrong-codecs
  "`[right wrong]` texts of the fixture's contracts, each one fault."
  [;; sizes and characters
   ["utf-16-be" "utf-8"]
   ["// 2, value" "// 1, value"]
   ["if size < low" "if size <= low"]
   ["size > high" "size >= high"]
   ;; numbers
   [" and not isinstance(value, bool)" ""]
   ["if not _double(data).is_integer()" "if False"]
   ["except OverflowError" "except KeyError"]
   ["if value < low" "if value <= low"]
   ["if value > high" "if False"]
   ["return int(value)" "return value"]
   ["if not isinstance(value, int)" "if False"]
   ["0|-?[1-9][0-9]*" "-?[0-9]+"]
   ["-?[1-9][0-9]*\"" "-?[1-9]\\\\d*\""]
   ["_INTEGER.fullmatch" "_INTEGER.match"]
   ["if data.startswith(\"-\") else" "if False else"]
   ["else str(number)" "else number"]
   ["number + 0.0" "number"]
   ["if math.isfinite(number)" "if True"]
   ;; other values
   ["return value if isinstance(value, bool) else" "return value if value in (0, 1) else"]
   ["|[0-9]{9}))?Z" "))?Z"]
   ["_TIMESTAMP.fullmatch" "_TIMESTAMP.match"]
   ["            datetime(year, month, day, hour, minute, second)\n" ""]
   ["_NAMES[enum].get(data)" "_NAMES[enum].get(data.upper())"]
   ;; lists, maps and messages
   ["else tuple(item for" "else list(item for"]
   ["sorted(value, key=_units)" "sorted(value)"]
   ["min(unknown, key=_units)" "max(unknown, key=_units)"]
   ["        if unknown:" "        if False:"]
   ["if held is _LEFT_OUT:" "if held is _LEFT_OUT or held is None:"]
   ["_under(field.json, value)" "_under(field.name, value)"]
   ["_under(field.name, written)" "_under(field.json, written)"]
   ["held is None and field.absent is _LEFT_OUT" "held is None"]
   [", parse_constant=_no_constant" ""]
   ["text, parse_int=_number, " "text, "]
   ["        return _refused(\"too-deep\")\n    except ValueError"
    "        return _refused(\"not-json\")\n    except ValueError"]
   ["range(_DEEPEST + 1)" "range(_DEEPEST)"]
   ["range(_DEEPEST + 1)" "range(_DEEPEST + 2)"]
   ["    if _is_too_deep(data):\n        return _refused(\"too-deep\")\n" ""]
   ;; text that is no Unicode
   ["        if not _is_unicode(data):\n            return _refused(\"not-unicode\")\n        if not _INTEGER"
    "        if not _INTEGER"]
   ["        if not _is_unicode(value):\n            return _refused(\"not-unicode\")\n        return _sized"
    "        return _sized"]
   ["        if not _is_unicode(value):\n            return _refused(\"not-unicode\")\n        parts"
    "        parts"]
   ["        if not _is_unicode(data):\n            return _refused(\"not-unicode\")\n        member"
    "        member"]
   ["        if not all(map(_is_unicode, value)):\n            return _refused(\"not-unicode\")\n" ""]
   ;; what the plan says
   ["\"minorUnits\"" "\"minor_units\""]
   ["_text(3, 3)" "_text(3)"]
   ["_int(0, 100)" "_int(0, 101)"]
   ["_enum(CodecSide), \"CODEC_SIDE_LEFT\"" "_enum(CodecSide), \"CODEC_SIDE_RIGHT\""]
   ["_Field(\"rank\", \"rank\", _int(-2147483648, 2147483647))"
    "_Field(\"rank\", \"rank\", _int(-2147483648, 2147483647), 0)"]
   ["_text(), _LEFT_OUT" "_text()"]
   ["\"CODEC_PHASE_DRAFT\": CodecPhase.DRAFT" "\"CODEC_PHASE_DRAFT\": CodecPhase.LIVE_NOW"]
   ["DRAFT = \"draft\"" "DRAFT = \"DRAFT\""]
   ["tags: tuple[str, ...] = ()" "tags: tuple[str, ...] = (\"\",)"]
   ["    \"CodecMoney\",\n" ""]
   ;; operations
   ["CodecOfferService/PutOffer\", request" "CodecOfferService/putOffer\", request"]
   ["request, CodecNumbers)" "request, CodecEmpty)"]
   ["service.count_offers" "service.put_offer"]
   ["if type(answer) is answer_type" "if True"]
   ["if status != 200" "if status >= 500"]
   ["if path not in operations" "if False"]
   ["    \"data_loss\",\n" ""]
   ["\"not_found\": 404" "\"not_found\": 400"]
   ["429: \"unavailable\"" "429: \"resource_exhausted\""]
   ["message if isinstance(message, str) else \"\"" "message"]
   ["Failure(\"invalid_argument\", f\"request: {text}\", text)"
    "Failure(\"invalid_argument\", f\"request: {text}\")"]])

(defn- answers
  "`[fault refusal]` of each of `faults`, four gates at a time."
  [plan text faults]
  (letfn [(judge [[right wrong :as fault]]
            [fault (checked plan (str/replace-first text right wrong))])]
    (into []
          (mapcat (fn [group] (mapv deref (mapv #(future (judge %)) group))))
          (partition-all 4 faults))))

(deftest ^:integration a-wrong-text-turns-the-gate-red
  (with-python
    (let [plan @fixture/wire-plan
          text (text-of plan)]
      (doseq [[[right wrong] refusal] (answers plan text wrong-codecs)]
        (testing (pr-str right wrong)
          (is (str/includes? text right))
          (is (= [:python/gate-refused :replay] ((juxt :reason :step) refusal)))
          (is (pos? (:failures refusal 0))))))))

(deftest ^:integration a-writer-that-checks-no-depth-turns-the-gate-red
  (with-python
    (let [plan fixtures/deep-plan
          right "    if _is_too_deep(value):\n        return _refused(\"too-deep\")\n"
          text (text-of plan)]
      (is (nil? (checked plan text)))
      (is (str/includes? text right))
      (is (= [:python/gate-refused :replay]
             ((juxt :reason :step) (checked plan (str/replace-first text right ""))))))))

(deftest ^:integration a-field-named-dict-may-stand-before-a-map
  (with-python
    (let [plan (update-in fixtures/odd-plan [:messages :odd.v1/sizes :fields]
                          #(into [(fixtures/field :dict {:kind :text} {:absent :left-out})] %))]
      (is (nil? (checked plan (text-of plan)))))))

(deftest ^:integration messages-of-two-classes-are-never-equal
  (with-python
    (fixtures/with-temp-dir
      (fn [dir]
        (let [text #(fixtures/field % {:kind :text} {:absent :zero :zero ""})
              plan {:messages (into (sorted-map)
                                    [(fixtures/message :odd.v1/money (text :units))
                                     (fixtures/message :odd.v1/offer (text :id))
                                     (fixtures/message :odd.v1/not-implemented (text :why))])
                    :enums (sorted-map)
                    :operations []}
              program (str "import sys; sys.path.insert(0, sys.argv[1])\n"
                           "from demo.contracts import Money, Offer\n"
                           "money, offer = Money(units='5'), Offer(id='x')\n"
                           "print(money == offer, offer in [money], money != offer,"
                           " money == Money(units='5'))")]
          (is (= :emitted (:status (python/emit! plan {:module 'demo.contracts} dir))))
          (is (= {:exit 0 :out "False False True True\n" :err ""}
                 (shell/sh "python3" "-I" "-c" program (str dir)))))))))

(deftest ^:integration a-module-named-as-one-of-python-is-refused
  (with-python
    (fixtures/with-temp-dir
      (fn [dir]
        (is (= [:unsupported :python/contracts :python/invalid-module 'json.contracts]
               ((juxt :status :emitter :reason :module)
                (python/emit! fixtures/least-plan {:module 'json.contracts} dir))))
        (is (= [] (vec (.list dir))))))))

;; --- names that hold code ----------------------------------------------------

(defn- names-with-code
  "Title -> a wire name that is Python code which makes the file `mark`, when a
   docstring holds it as it stands."
  [mark]
  (let [code (str "__import__('pathlib').Path('" mark "').write_text('ran')")]
    {"on one line" (str "x\"\"\"; " code "; \"\"\"y")
     "on a line of its own" (str "x\"\"\"\n" code "\n\"\"\"y")}))

(def ^:private named-parts
  "Part of a plan -> `fixtures/odd-plan` with that part called `wire-name`."
  {"message" (fn [wire-name]
               (assoc-in fixtures/odd-plan [:messages :odd.v1/words :name] wire-name))
   "enum" (fn [wire-name]
            (assoc-in fixtures/odd-plan [:enums :odd.v1/failure :name] wire-name))
   "service" (fn [wire-name]
               (update fixtures/odd-plan :operations
                       (partial mapv #(cond-> %
                                        (= "odd.v1.First" (:service %))
                                        (assoc :service wire-name)))))})

(deftest ^:integration code-in-a-wire-name-never-runs
  (with-python
    (fixtures/with-temp-dir
      (fn [dir]
        (let [mark (io/file dir "ran")
              ran? #(let [there? (.exists mark)] (io/delete-file mark true) there?)]
          (testing "the judge sees code that does run"
            (shell/sh "python3" "-I" "-c"
                      (str "\"\"\"" (get (names-with-code mark) "on one line") "\"\"\""))
            (is (ran?)))
          (doseq [[part called] named-parts
                  [title wire-name] (names-with-code mark)]
            (testing (str part ", " title)
              (let [{:keys [status written] :as answer}
                    (python/emit! (called wire-name) {:module 'demo.contracts} dir)]
                (is (= :emitted status) (pr-str (select-keys answer [:reason :step :lines])))
                (is (not (ran?)) "in the gate")
                (doseq [file written]
                  (shell/sh "python3" "-I" (str file)))
                (is (not (ran?)) "from the written file")))))))))
