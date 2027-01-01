(ns hive-domain.emit.go.replay
  "The table-driven Go test of a generated core, from the cases
   `hive-domain.case-export/export-cases` answers.

   Every case becomes one row: the state and input as Go values, and either
   the next state or the refusal the model names. The test calls the
   generated step function and compares both, so a generated function that
   answers anything else for any case turns the test red. The export header's
   spec hash is written into the file, so the table says which model it
   replays."
  (:require [clojure.string :as str]
            [hive-domain.emit.go.expr :as gexpr]
            [hive-domain.emit.go.names :as names]
            [hive-domain.emit.go.source :as source]
            [hive-domain.emit.go.types :as types]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- scalar-literal [{:keys [kind enum-id]} value]
  (case kind
    :int (str value)
    :bool (str value)
    :enum (gexpr/enum-constant enum-id value)))

(defn value-literal
  "The Go composite literal of the record `value` of `record`, fields in
   declaration order; `overrides` `{field-key go-text}` replaces fields."
  ([record value] (value-literal record value {}))
  ([{:keys [go-name fields]} value overrides]
   (str go-name "{"
        (str/join ", " (map #(str (:go-name %) ": "
                                  (get overrides (:key %) (scalar-literal % (get value (:key %)))))
                            fields))
        "}")))

(defn- out-of-type-texts
  "Go texts of values outside the type of `field`: one below a finite lower
   bound, one above a finite upper bound, a non-member for an enum. A bound
   at an int64 extreme has nothing beyond it."
  [{:keys [kind min max enum-id]}]
  (case kind
    :int (cond-> []
           (< types/int64-min min) (conj (str (dec' min)))
           (< max types/int64-max) (conj (str (inc' max))))
    :bool []
    :enum [(str (names/exported enum-id) "(\"not-a-member\")")]))

(defn violations
  "One literal of `record` per field and per out-of-type value of it, every
   other field taken from the valid `base`."
  [record base]
  (for [field (:fields record)
        text (out-of-type-texts field)]
    (value-literal record base {(:key field) text})))

(defn- constructor-call
  "`NewX(a, b, ...)` with the fields of the literal `v` (a variable)."
  [{:keys [go-name fields]} v]
  (str "New" go-name "(" (str/join ", " (map #(str v "." (:go-name %)) fields)) ")"))

(defn- limits-test
  "The test that every out-of-type value of `record` is rejected by
   Validate and by the checked constructor; nil when the type has none."
  [record base]
  (when-let [rows (seq (violations record base))]
    (source/lines
     (concat
      [(str "func Test" (:go-name record) "RejectsValuesOutsideItsType(t *testing.T) {")
       (str "\tfor _, v := range []" (:go-name record) "{")]
      (map #(str "\t\t" % ",") rows)
      ["\t} {"
       "\t\tif v.Validate() == nil {"
       "\t\t\tt.Errorf(\"Validate accepts %+v, outside the type\", v)"
       "\t\t}"
       (str "\t\tif _, err := " (constructor-call record "v") "; err == nil {")
       (str "\t\t\tt.Errorf(\"New" (:go-name record) " accepts %+v, outside the type\", v)")
       "\t\t}"
       "\t}"
       "}"]))))

(defn- step-limits-test
  "The test that the step of `t` answers an error, never a next state, and its
   guard does not hold, for a state or an input outside its type; nil when
   neither type has a limit."
  [{:keys [go-name state-record input-record]} {:keys [state input]}]
  (let [rows (concat (map #(vector % (value-literal input-record input)) (violations state-record state))
                     (map #(vector (value-literal state-record state) %) (violations input-record input)))]
    (when (seq rows)
      (source/lines
       (concat
        [(str "func Test" go-name "RefusesValuesOutsideTheType(t *testing.T) {")
         "\tfor _, c := range []struct {"]
        (map #(str "\t" %) (source/aligned [["s" (:go-name state-record)] ["in" (:go-name input-record)]]))
        ["\t}{"]
        (map (fn [[s in]] (str "\t\t{" s ", " in "},")) rows)
        ["\t} {"
         (str "\t\tif _, _, err := " go-name "(c.s, c.in); err == nil {")
         "\t\t\tt.Errorf(\"step accepts %+v, outside the type\", c)"
         "\t\t}"
         (str "\t\tif " go-name "Enabled(c.s, c.in) {")
         "\t\t\tt.Errorf(\"Enabled holds for %+v, outside the type\", c)"
         "\t\t}"
         "\t}"
         "}"])))))

(defn- record-bases
  "`{type-id value}`: a valid value of every record, from the first case of
   the transition that reads it."
  [transitions by-transition]
  (reduce (fn [acc {:keys [id state-record input-record]}]
            (let [c (first (get by-transition id))]
              (cond-> acc
                c (update (:type-id state-record) #(or % (:state c)))
                c (update (:type-id input-record) #(or % (:input c))))))
          {} transitions))

(defn limit-tests
  "Every limit test of the plan: per record, Validate and NewX reject each
   out-of-type value; per transition, the step answers an error for one."
  [{:keys [records transitions]} by-transition]
  (let [bases (record-bases transitions by-transition)]
    (keep identity
          (concat (map #(when-let [base (bases (:type-id %))] (limits-test % base)) records)
                  (map #(when-let [c (first (get by-transition (:id %)))] (step-limits-test % c))
                       transitions)))))

(defn- refusal-literal [refusal]
  (if refusal (source/refusal-constant refusal) "RefusalUnnamed"))

(defn- case-row
  "One table row of a case of the transition plan `t`."
  [{:keys [state-record input-record]} {:keys [id state input outcome next refusal]}]
  (str "\t\t{" (names/string-literal id) ", "
       (value-literal state-record state) ", "
       (value-literal input-record input) ", "
       (if (= :ok outcome) (value-literal state-record next) (value-literal state-record state))
       ", " (if (= :ok outcome) "RefusalNone" (refusal-literal refusal)) "},"))

(defn- transition-test
  "The test function replaying every case of the transition plan `t`."
  [{:keys [go-name state input] :as t} cases]
  (source/lines
   (concat
    [(str "func Test" go-name "ReplaysTheModel(t *testing.T) {")
     (str "\tcases := []struct {")
     "\t\tid      string"
     (str "\t\tstate   " state)
     (str "\t\tinput   " input)
     (str "\t\tnext    " state)
     "\t\trefusal Refusal"
     "\t}{"]
    (map #(case-row t %) cases)
    ["\t}"
     (str "\tif len(cases) != " (count cases) " {")
     (str "\t\tt.Fatalf(\"table holds %d cases, the export " (count cases) "\", len(cases))")
     "\t}"
     "\tfor _, c := range cases {"
     (str "\t\tnext, refusal, err := " go-name "(c.state, c.input)")
     "\t\tif err != nil {"
     "\t\t\tt.Errorf(\"%s: unexpected error %v\", c.id, err)"
     "\t\t\tcontinue"
     "\t\t}"
     "\t\tif next != c.next || refusal != c.refusal {"
     "\t\t\tt.Errorf(\"%s: got (%+v, %q), the model answers (%+v, %q)\", c.id, next, refusal, c.next, c.refusal)"
     "\t\t}"
     (str "\t\tif (refusal == RefusalNone) != " go-name "Enabled(c.state, c.input) {")
     "\t\t\tt.Errorf(\"%s: Enabled disagrees with the step\", c.id)"
     "\t\t}"
     "\t}"
     "}"])))

(defn- validity-row [state-record {:keys [state valid?]}]
  (str "\t\t{" (value-literal state-record state) ", " valid? "},"))

(defn- invariants-test
  "The test checking the conjunction of every invariant against the export's
   state validity table, or nil when the machine keeps no invariant."
  [{:keys [invariants state-record state]} validity]
  (when (seq invariants)
    (source/lines
     (concat
      ["func TestInvariantsMatchTheModel(t *testing.T) {"
       (str "\trows := []struct {\n\t\tstate " state "\n\t\tvalid bool\n\t}{")]
      (map #(validity-row state-record %) validity)
      ["\t}"
       "\tfor _, r := range rows {"
       (str "\t\tgot := " (str/join " && " (map #(str (:fn-name %) "(r.state)") invariants)))
       "\t\tif got != r.valid {"
       "\t\t\tt.Errorf(\"%+v: invariants answer %v, the model %v\", r.state, got, r.valid)"
       "\t\t}"
       "\t}"
       "}"]))))

(defn test-file
  "The whole Go test file replaying `export` against the plan."
  [{:keys [package transitions] :as plan} {:keys [header cases state-validity]}]
  (let [by-transition (group-by :transition cases)]
    (str (str/join "\n\n"
                   (concat
                    [(str (source/comment-block
                           ["Code generated by hive-domain.emit.go (:go/core). DO NOT EDIT."
                            ""
                            (str "Replays " (:count header) " cases of machine "
                                 (subs (str (:machine header)) 1) ", exported by"
                                 " hive-domain.case-export " (:hive-domain-version header) ".")
                            (str "model-hash " (:model-hash plan))
                            (str "case-table hash " (:spec-hash header))
                            (str "exhaustive " (:exhaustive? header))])
                          "\n\npackage " package)
                     "import \"testing\""]
                    (map #(transition-test % (get by-transition (:id %))) transitions)
                    (limit-tests plan by-transition)
                    (keep identity [(invariants-test plan state-validity)])))
         "\n")))
