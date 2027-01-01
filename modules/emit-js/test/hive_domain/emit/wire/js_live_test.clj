(ns hive-domain.emit.wire.js-live-test
  "The JavaScript contracts emitter against a real node and a real deno: every plan
   passes its gate, and a wrong text or a wrong type turns it red.

   Skipped, with one `SKIP:` line each, when a program is not on PATH: a machine
   without it proves nothing either way."
  (:require [clojure.java.io :as io]
            [clojure.java.shell :as shell]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.emit.web.host :as host]
            [hive-domain.emit.wire.fixtures :as fixtures]
            [hive-domain.emit.wire.js :as js]
            [hive-domain.emit.wire.js.gate :as gate]
            [hive-domain.emit.wire.js.names :as js-names]
            [hive-domain.wire.fixture :as fixture]
            [hive-domain.wire.vectors :as vectors]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- answers? [program]
  (try (zero? (:exit (shell/sh program "--version")))
       (catch java.io.IOException _absent false)))

(def ^:private hosts
  "Form -> the program it needs, and whether it is there."
  {:js ["node" (delay (answers? "node"))]
   :ts ["deno" (delay (and (answers? "node") (answers? "deno")))]})

(defmacro ^:private with-host
  "Run `body` when the hosts of `form` are there."
  [form & body]
  `(let [[program# there?#] (get hosts ~form)]
     (if @there?#
       (do ~@body)
       (println "SKIP: no" program# "on PATH, a live JavaScript contracts test did not run"))))

(defn- texts-of [plan]
  (into {}
        (map (fn [form]
               [form (first (vals (:files (js/render plan {:module "demo" :form form}))))]))
        [:js :ts]))

(defn- checked
  "The gate's refusal of `texts` as the contracts of `plan`, or nil."
  [plan form texts]
  (try (gate/check! texts form plan (js-names/named plan))
       nil
       (catch clojure.lang.ExceptionInfo e (ex-data e))))

;; --- the gate, green ---------------------------------------------------------

(defn- passes! [form expected]
  (doseq [[title plan] {"fixture" @fixture/wire-plan
                        "odd" fixtures/odd-plan
                        "deep" fixtures/deep-plan
                        "least" fixtures/least-plan}]
    (testing title
      (fixtures/with-temp-dir
        (fn [dir]
          (let [{:keys [status gate written files] :as answer}
                (js/emit! plan {:module "demo/contracts" :form form} dir)
                cases (count (vectors/cases plan))]
            (is (= :emitted status) (pr-str (select-keys answer [:reason :step :lines])))
            (is (= (merge {:cases cases
                           :checks (+ 1 cases (count (:enums plan)) (count (:operations plan)))}
                          expected)
                   (update gate :hosts (comp set keys))))
            (is (nil? files))
            (is (= [(str (io/file dir "demo" (str "contracts." (name form))))] (map str written)))
            (is (= (get (texts-of plan) form) (slurp (first written))))))))))

(deftest ^:integration every-plan-passes-as-javascript-with-node-alone
  (with-host :js
    (binding [host/*programs* {"deno" "/no/such/deno"}]
      (passes! :js {:hosts #{:js} :types :not-checked}))))

(deftest ^:integration every-plan-passes-as-typescript-with-its-types-checked
  (with-host :ts
    (passes! :ts {:hosts #{:js :ts} :types :checked})))

(deftest ^:integration the-typescript-is-not-written-without-a-deno
  (with-host :js
    (fixtures/with-temp-dir
      (fn [dir]
        (binding [host/*programs* {"deno" (str (io/file dir "deno"))}]
          (is (= {:status :unsupported :emitter :js/contracts :reason :js/gate-unavailable
                  :program "deno"}
                 (js/emit! fixtures/least-plan {:module "least" :form :ts} dir))))
        (is (= [] (vec (.list dir))))))))

;; --- the gate, red -----------------------------------------------------------

(def ^:private wrong-codecs
  "`[right wrong]` texts of the fixture's contracts, each one fault."
  [;; sizes and characters
   ["missized_(value.length, low, high) ?? ok_(value)"
    "missized_([...value].length, low, high) ?? ok_(value)"]
   ["if (size < low)" "if (size <= low)"]
   ["size > high" "size >= high"]
   ;; numbers
   ["return ok_(value + 0);" "return ok_(value);"]
   ["? ok_(value + 0) : refused_(\"not-finite\")" "? ok_(value) : refused_(\"not-finite\")"]
   ["if (value < low)" "if (value <= low)"]
   ["if (value > high)" "if (false)"]
   ["if (typeof value !== \"number\") return refused_(\"not-a-number\");\n  if" "if"]
   ["if (!Number.isInteger(value))" "if (false)"]
   ["Number.isFinite(value) ?" "true ?"]
   ["(?:0|-?[1-9][0-9]*)" "-?[0-9]+"]
   ["-?[1-9][0-9]*)$/" "-?[1-9][0-9]*)/"]
   ["/^(?:0|" "/(?:0|"]
   ["ok_(String(number.value))" "ok_(number.value)"]
   ["Number(data), low" "parseInt(data.slice(0, 9)), low"]
   ;; other values
   ["typeof value === \"boolean\" ?" "value == true || value == false ?"]
   ["|[0-9]{9}))?Z" "))?Z"]
   ["))?Z$/" "))?Z/"]
   [" && isDayAndTime_(value)" ""]
   ["year % 100 !== 0 ||" "true ||"]
   ["|| year % 400 === 0" ""]
   ["year >= 1 &&" ""]
   ["second <= 59" "second <= 60"]
   ["[4, 6, 9, 11]" "[4, 6, 9]"]
   ["json === data" "json === data.toUpperCase()"]
   ["member === value" "member == value || _json === value"]
   ;; lists, maps and messages
   ["Array.isArray(value)" "value?.length !== undefined"]
   ["under_(index, item.problem)" "under_(String(index), item.problem)"]
   ["Object.keys(value).sort();" "Object.keys(value);"]
   ["Object.keys(value).sort();" "Object.keys(value).sort((a, b) => a.localeCompare(b));"]
   ["return ok_(Object.fromEntries(entries));\n}\n\n/**\n * @param {Kind_} element"
    "return ok_(entries.reduce((all, [key, part]) => { all[key] = part; return all; }, {}));\n}\n\n/**\n * @param {Kind_} element"]
   ["Object.prototype.toString.call(value) === \"[object Object]\""
    "value?.constructor === Object"]
   ["Object.prototype.toString.call(value) === \"[object Object]\""
    "typeof value === \"object\" && value !== null"]
   ["    .sort();" ";"]
   ["if (unknown !== undefined)" "if (false)"]
   ["given === undefined && side" "given == null && side"]
   ["if (held === undefined && field.absent === leftOut_)"
    "if (held == null && field.absent === leftOut_)"]
   ["if (held === undefined && field.absent === leftOut_)" "if (held === undefined)"]
   ["Object.hasOwn(value, key) ? value[key] : undefined" "value[key] ?? undefined"]
   ["(absent) => typeof absent === \"object\"" "(absent) => typeof absent !== \"symbol\""]
   ["(absent) => typeof absent === \"object\"" "() => false"]
   ["ok_(JSON.parse(text))" "ok_(JSON.parse(text.trim() || \"null\"))"]
   ["error instanceof SyntaxError" "false"]
   ["depth === 100" "depth === 101"]
   ["depth === 100" "depth === 99"]
   ["throw new TypeError(" "return []; ("]
   ;; text that is no Unicode
   ["if (!isUnicode_(data)) return refused_(\"not-unicode\");\n      if" "if"]
   ["if (!isUnicode_(data)) return refused_(\"not-unicode\");\n      const" "const"]
   ["if (!isUnicode_(value)) return refused_(\"not-unicode\");\n    return shape" "return shape"]
   ["if (!isUnicode_(value)) return refused_(\"not-unicode\");\n    return missized_" "return missized_"]
   ["if (!keys.every(isUnicode_)) return refused_(\"not-unicode\");" ""]
   ;; what the plan says
   ["\"minorUnits\", \"minorUnits\"" "\"minorUnits\", \"minor_units\""]
   ["\"displayName\", \"customLabel\"" "\"customLabel\", \"customLabel\""]
   ["text_(3, 3)" "text_(3, Infinity)"]
   ["int_(0, 100)" "int_(0, 101)"]
   ["enum_(\"hive.domain.test.v1.CodecSide\"), \"CODEC_SIDE_LEFT\""
    "enum_(\"hive.domain.test.v1.CodecSide\"), \"CODEC_SIDE_RIGHT\""]
   ["\"rank\", int_(-2147483648, 2147483647), required_"
    "\"rank\", int_(-2147483648, 2147483647), 0"]
   ["\"note\", text_(0, Infinity), leftOut_" "\"note\", text_(0, Infinity), \"\""]
   ["[\"CODEC_PHASE_DRAFT\", \"draft\"]" "[\"CODEC_PHASE_DRAFT\", \"live-now\"]"]
   ["[\"CODEC_PHASE_LIVE_NOW\", \"live-now\"]" "[\"CODEC_PHASE_LIVE_NOW\", \"liveNow\"]"]
   ["export const CodecMoney" "const CodecMoney"]
   ;; operations
   ["CodecOfferService/PutOffer\"" "CodecOfferService/putOffer\""]
   ["CodecEmpty, CodecNumbers, request" "CodecEmpty, CodecEmpty, request"]
   ["if (status !== 200)" "if (status >= 500)"]
   ["if (text.outcome === \"invalid\") return broken_(\"invalid_argument\", \"request\", text.problem);" ""]
   ["broken_(\"internal\", \"answer\"" "broken_(\"unknown\", \"answer\""]
   ["  \"data_loss\",\n" ""]
   ["[429, \"unavailable\"]" "[429, \"resource_exhausted\"]"]
   ["typeof message === \"string\" ? message : \"\"" "message ?? \"\""]
   ["held?.[\"message\"]" "held[\"message\"]"]
   ["${problem.reason}`, problem }" "${problem.reason}` }"]
   ["code === held?.[\"code\"]" "code == held?.[\"code\"]"]])

(def ^:private wrong-types
  "`[form right wrong]` texts of the fixture's contracts, each one type that is not
   the plan's. None changes what the module does."
  [[:ts "readonly minorUnits: number" "readonly minorUnits: string"]
   [:js "readonly minorUnits: number" "readonly minorUnits: string"]
   [:ts "readonly note?: string | undefined" "readonly note?: string"]
   [:ts "readonly note?: string | undefined" "readonly note: string | undefined"]
   [:ts "readonly rank: number" "readonly rank?: number"]
   [:ts "readonly paid: boolean" "readonly paid: any"]
   [:ts "readonly tags: readonly string[]" "readonly tags: string[]"]
   [:ts "\"draft\" | \"live-now\"" "string"]
   [:js "\"draft\" | \"live-now\"" "\"draft\""]
   [:ts "export type CodecPhase" "type CodecPhase"]
   [:ts "CodecMoney: Type<CodecMoney>" "CodecMoney: Type<CodecEmpty>"]
   [:ts "(request: CodecOffer) => Promise<Called<CodecEmpty>>"
    "(request: CodecOffer) => Promise<unknown>"]
   [:ts "(send: Transport): CodecOfferService" "(send: Transport): any"]])

(defn- answers
  "`[fault refusal]` of each of `faults`, `judge` making the refusal, four at a
   time."
  [judge faults]
  (into []
        (mapcat (fn [group] (mapv deref (mapv #(future [% (judge %)]) group))))
        (partition-all 4 faults)))

(deftest ^:integration a-wrong-text-turns-the-gate-red
  (with-host :js
    (let [plan @fixture/wire-plan
          texts (texts-of plan)
          judge (fn [[right wrong]]
                  (checked plan :js (update texts :js str/replace-first right wrong)))]
      (doseq [[[right wrong] refusal] (answers judge wrong-codecs)]
        (testing (pr-str right wrong)
          (is (str/includes? (:js texts) right))
          (is (= [:js/gate-refused :js :replay] ((juxt :reason :form :step) refusal)))
          (is (pos? (:failures refusal 0))))))))

(deftest ^:integration a-writer-that-counts-the-levels-of-the-value-turns-the-gate-red
  (with-host :js
    (let [plan fixtures/deep-plan
          right "return isTooDeep_(made.value) ? refused_(\"too-deep\") : made;"
          texts (texts-of plan)]
      (is (nil? (checked plan :js texts)))
      (is (str/includes? (:js texts) right))
      (is (= [:js/gate-refused :js :replay]
             ((juxt :reason :form :step)
              (checked plan :js (update texts :js str/replace-first right "return made;"))))))))

(deftest ^:integration a-wrong-type-turns-the-gate-red
  (with-host :ts
    (let [plan @fixture/wire-plan
          texts (texts-of plan)
          judge (fn [[form right wrong]]
                  (checked plan :ts (update texts form str/replace-first right wrong)))]
      (doseq [[[form right wrong] refusal] (answers judge wrong-types)]
        (testing (pr-str form right wrong)
          (is (str/includes? (get texts form) right))
          (is (= [:js/gate-refused :types] ((juxt :reason :step) refusal))))))))

(deftest ^:integration a-wrong-typescript-alone-turns-the-gate-red
  (with-host :ts
    (let [plan @fixture/wire-plan]
      (is (= [:js/gate-refused :ts :replay]
             ((juxt :reason :form :step)
              (checked plan :ts (update (texts-of plan) :ts str/replace-first
                                        "int_(0, 100)" "int_(0, 101)"))))))))

(deftest ^:integration a-text-that-does-not-answer-is-refused
  (with-host :js
    (let [plan fixtures/least-plan
          texts (texts-of plan)
          step #((juxt :reason :step) (checked plan :js (update texts :js str %)))]
      (is (= [:js/gate-refused :load] (step "\nexport const = 1;\n")))
      (is (= [:js/gate-refused :load] (step "\nthrow new Error(\"no\");\n")))
      (is (= [:js/gate-refused :answer] (step "\nglobalThis.process.exit(0);\n")))
      (binding [host/*timeout-ms* 1500]
        (is (= [:js/gate-timeout :replay] (step "\nfor (;;);\n")))))))
