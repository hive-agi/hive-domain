(ns hive-domain.emit.adt-helpers-test
  "Properties of emit.adt's pure helpers: the kebab word boundary and the
   per-kind wire decoders."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is]]
            [clojure.test.check.generators :as gen]
            [hive-domain.emit.adt]
            [hive-test.trifecta :refer [deftrifecta]]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

;; Private helpers bound as values so the trifecta facets can name them.
(def ^:private kebab-case @#'hive-domain.emit.adt/kebab-case)
(def ^:private word-start? @#'hive-domain.emit.adt/word-start?)
(def ^:private decode-enum @#'hive-domain.emit.adt/decode-enum)
(def ^:private single-arm @#'hive-domain.emit.adt/single-arm)

(def ^:private gen-name
  (gen/fmap #(apply str %) (gen/vector (gen/elements (seq "aAbBzZ09")) 0 12)))

(deftrifecta kebab-case-is-lower-case-and-only-adds-hyphens
  hive-domain.emit.adt-helpers-test/kebab-case
  {:gen gen-name
   :pred (fn [k] (and (= k (str/lower-case k)) (not (str/starts-with? k "-"))))
   :num-tests 200})

(deftest kebab-case-matches-defadt-on-the-pinned-names
  (is (= "http-mode" (kebab-case "HTTPMode")))
  (is (= "http-mode" (kebab-case "HttpMode")))
  (is (= "foo2-bar" (kebab-case "Foo2Bar")))
  (is (= "ab" (kebab-case "AB"))))

;; The lower-case property above also holds for a kebab-case that drops every
;; boundary, so it cannot catch a lost rule; this facet pins each rule. With
;; no :golden-path, hive-test 0.5.2 needs an explicit zero-arg :assert (it
;; throws NullPointerException resolving a nil golden path otherwise); the
;; thunk runs once per mutant with the subject replaced by that mutant.
(deftrifecta kebab-case-keeps-every-word-boundary
  hive-domain.emit.adt-helpers-test/kebab-case
  {:assert (fn []
             (is (= "http-mode" (kebab-case "HTTPMode")))
             (is (= "foo2-bar" (kebab-case "Foo2Bar")))
             (is (= "a-b" (kebab-case "aB")))
             (is (= "ab" (kebab-case "AB"))))
   :mutations [["no-boundaries" (fn [s] (str/lower-case (str s)))]
               ["no-acronym-end"
                (fn [s] (str/lower-case (str/replace (str s) #"([a-z0-9])([A-Z])" "$1-$2")))]
               ["no-digit-boundary"
                (fn [s] (str/lower-case
                         (str/replace (str s) #"([A-Z])(?=[A-Z][a-z])|([a-z])(?=[A-Z])" "$1$2-")))]
               ["boundary-before-every-capital"
                (fn [s] (str/lower-case (str/replace (str s) #"(?<=.)([A-Z])" "-$1")))]]})

;; One property per answer. The first draws upper-case characters too, where
;; they start no word: first of all, inside an acronym, at the end of one.
(deftrifecta a-word-starts-only-at-an-upper-case-char
  hive-domain.emit.adt-helpers-test/word-start?
  {:apply? true
   :gen (gen/one-of
         [(gen/tuple (gen/elements [nil "a" "A" "1"])
                     (gen/elements ["a" "1" "-"])
                     (gen/elements [nil "a" "A"]))
          (gen/tuple (gen/return nil) (gen/elements ["A" "Z"]) (gen/elements [nil "a" "A"]))
          (gen/tuple (gen/elements ["A" "Z"]) (gen/elements ["A" "Z"])
                     (gen/elements [nil "A" "1"]))])
   :pred false?
   :num-tests 100})

(deftrifecta an-upper-case-char-after-a-word-or-ending-an-acronym-starts-a-word
  hive-domain.emit.adt-helpers-test/word-start?
  {:apply? true
   :gen (gen/one-of
         [(gen/tuple (gen/elements ["a" "z" "1" "9"]) (gen/elements ["A" "Z"])
                     (gen/elements [nil "a" "A" "1"]))
          (gen/tuple (gen/elements ["A" "Z"]) (gen/elements ["A" "Z"])
                     (gen/elements ["a" "z"]))])
   :pred true?
   :num-tests 100})

(def ^:private enum-plan
  {:kind :enum :type-kw :T
   :variants [{:arm :a :number 1 :variant :t/a} {:arm :b :number 2 :variant :t/b}]})

(deftrifecta an-unknown-wire-number-decodes-to-nil
  hive-domain.emit.adt-helpers-test/decode-enum
  {:apply? true
   :gen (gen/fmap (fn [n] [enum-plan n]) (gen/such-that #(not (#{1 2} %)) gen/small-integer))
   :pred nil?
   :num-tests 100})

(def ^:private oneof-plan
  {:kind :oneof :type-kw :O
   :variants [{:arm :x :variant :o/x} {:arm :y :variant :o/y}]})

(deftrifecta a-oneof-map-with-more-than-one-key-has-no-single-arm
  hive-domain.emit.adt-helpers-test/single-arm
  {:apply? true
   :gen (gen/fmap (fn [extra] [oneof-plan (merge {:x 1} extra)])
                  (gen/elements [{:y 2} {:zz 3} {:y 2 :zz 3}]))
   :pred nil?
   :num-tests 20})
