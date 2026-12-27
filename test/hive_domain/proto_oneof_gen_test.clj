(ns hive-domain.proto-oneof-gen-test
  "PROTO-ADT-2b: a constrained oneof can be SAMPLED, and the emitters that read
   a type do not mistake its conjunction for something else.

   The constraints of `hive-domain.proto.oneof` validate. Generating from them
   alone is rejection sampling, which gives up on a wide group, so a message
   that would sample badly leads its conjunction with its sampling cases.
   These tests pin that every seed yields a valid map, that every arm is
   reached, that the case list grows with the widest group rather than with the
   product of the groups, and that the cases never change what validates."
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.core :as domain]
            [hive-domain.emit.adt :as adt]
            [hive-domain.proto :as proto]
            [hive-domain.proto.oneof :as oneof]
            [hive-domain.verify :as verify]
            [malli.core :as m]
            [malli.generator :as mg]
            [malli.registry :as mr]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private seeds (range 200))

(defn- arm-keys [prefix n]
  (mapv #(keyword (str prefix %)) (range n)))

(defn- message
  "A closed map with one required key and every arm of `groups` optional,
   held to `policy`."
  [policy groups]
  (oneof/constrain (into [:map {:closed true} [:id :string]]
                         (map (fn [arm] [arm {:optional true} :int]))
                         (mapcat val (sort-by key groups)))
                   (oneof/normalize policy) :t groups))

(defn- samples
  "One sample per seed, or the keyword of the failure that seed met."
  [schema options]
  (let [schema (m/schema schema options)]
    (mapv (fn [seed]
            (try (mg/generate schema {:size 5 :seed seed})
                 (catch clojure.lang.ExceptionInfo e (:type (ex-data e)))))
          seeds)))

(def ^:private ten-arms {:g (arm-keys "a" 10)})

(def ^:private five-pairs
  (into {} (map (fn [i] [(keyword (str "g" i)) (arm-keys (str "g" i "a") 2)]))
        (range 5)))

(deftest every-seed-yields-a-valid-map
  (doseq [policy [:at-most-one :exactly-one]
          [label groups] [["one ten-arm group" ten-arms]
                          ["five two-arm groups" five-pairs]]]
    (testing (str (name policy) ", " label)
      (let [schema (message policy groups)
            drawn (samples schema nil)]
        (is (every? map? drawn) "no seed gave up")
        (is (every? (m/validator schema) drawn))
        (is (= (set (mapcat val groups))
               (disj (set (mapcat keys drawn)) :id))
            "every arm is reached")))))

(deftest at-most-one-also-samples-the-unset-group
  (is (some #(= [:id] (keys %)) (samples (message :at-most-one ten-arms) nil))))

(deftest cases-grow-with-the-widest-group-not-with-the-product
  (let [cases (fn [policy groups]
                (let [[head base & more] (second (message policy groups))]
                  (is (= :or head))
                  (is (= :map (first base)) "the product map leads, so a valid
                                             map is accepted on the first try")
                  more))]
    (is (= 10 (count (cases :exactly-one ten-arms))))
    (is (= 2 (count (cases :exactly-one five-pairs))) "not 2^5")
    (is (= 11 (count (cases :at-most-one ten-arms))) "ten arms, or none")
    (testing "a case requires its chosen arm and drops the group's others"
      (is (= [:map {:closed true} [:id :string] [:a0 :int]]
             (first (cases :exactly-one ten-arms)))))
    (testing "a flattened group's arms stay free optional keys in every case"
      (is (= [[:map {:closed true} [:f {:optional true} :int] [:a :int]]
              [:map {:closed true} [:f {:optional true} :int] [:b :int]]]
             (oneof/sampling-cases
              [:map {:closed true}
               [:f {:optional true} :int]
               [:a {:optional true} :int]
               [:b {:optional true} :int]]
              [[[:a] [:b]]]))))
    (testing "entry properties other than :optional survive"
      (is (= [[:map [:a {:title "A"} :int]]]
             (oneof/sampling-cases
              [:map [:a {:optional true :title "A"} :int]] [[[:a]]]))))))

(deftest only-a-message-that-samples-badly-carries-its-cases
  (let [leads-with (fn [policy groups] (first (second (message policy groups))))]
    (testing "one narrow group is sampled as the plain product map"
      (is (= :map (leads-with :exactly-one {:g (arm-keys "a" 4)})) "4/16")
      (is (= :map (leads-with :exactly-one {:g (arm-keys "a" 5)})) "5/32")
      (is (= :map (leads-with :at-most-one five-pairs)) "(3/4)^5"))
    (testing "below the floor the cases lead"
      (is (= :or (leads-with :exactly-one {:g (arm-keys "a" 6)})) "6/64")
      (is (= :or (leads-with :exactly-one five-pairs)) "(1/2)^5")
      (is (= :or (leads-with :at-most-one ten-arms)) "11/1024"))
    (is (= 0.125 oneof/sampling-floor))))

(deftest the-cases-never-change-what-validates
  (let [groups {:g (arm-keys "a" 6) :h (arm-keys "h" 2)}
        arms (vec (mapcat val groups))
        subsets (reduce (fn [acc arm] (into acc (map #(conj % arm)) acc)) [[]] arms)]
    (doseq [policy [:at-most-one :exactly-one]]
      (testing (name policy)
        (let [[_ lead & constraints] (message policy groups)
              with-cases (m/validator (message policy groups))
              without (m/validator (into [:and (second lead)] constraints))]
          (is (= :or (first lead)))
          (is (empty? (remove (fn [chosen]
                                (let [value (into {:id "x"} (map (fn [arm] [arm 1])) chosen)]
                                  (= (with-cases value) (without value))))
                              subsets)))
          (is (false? (with-cases {:id 1 :a0 1 :h0 1})) "a bad field still fails"))))))

(deftest a-single-arm-at-most-one-group-adds-nothing
  (let [base [:map {:closed true} [:a {:optional true} :int]]]
    (is (= base (oneof/constrain base (oneof/normalize :at-most-one) :t
                                 {:g [:a]})))))

;; --- the wire fixture, through the emitters ---------------------------------

(def ^:private envelope :hive.domain.test.v1/wire-envelope)

(defn- temp-project []
  (.toFile (java.nio.file.Files/createTempDirectory
            "hive-domain-proto-oneof-gen-test"
            (make-array java.nio.file.attribute.FileAttribute 0))))

(def ^:private wire-domain
  (memoize
   (fn [policy]
     (:domain
      (proto/transpile!
       {:project-dir (.getAbsolutePath (temp-project))
        :proto-paths [(.getCanonicalPath (io/file "test/fixtures/proto"))]
        :files ["hive/domain/test/v1/wire.proto"]
        :namespace 'hive-domain.generated.wire
        :output-dir "generated"
        :domain-id :hive.domain.test/wire
        :domain-version "1.0.0"
        :oneof-policy policy})))))

(defn- wire-options [policy]
  {:registry (mr/composite-registry
              (m/default-schemas)
              (update-vals (:types (wire-domain policy)) :schema))})

(deftest the-wire-envelope-samples-on-every-seed
  (doseq [policy [:at-most-one :exactly-one]]
    (testing (name policy)
      (let [schema (get-in (wire-domain policy) [:types envelope :schema])
            drawn (samples schema (wire-options policy))]
        (is (every? map? drawn))
        (is (every? (m/validator schema (wire-options policy)) drawn))
        (is (true? (:sampled (verify/check-spec (wire-domain policy)))))))))

(deftest the-emitters-read-a-constrained-domain-as-they-read-a-flat-one
  (let [flat (wire-domain :flatten)]
    (doseq [policy [:at-most-one :exactly-one]]
      (testing (name policy)
        (let [strict (wire-domain policy)]
          (testing "the conjunction really is in the type the emitters see"
            (is (= :and (first (get-in strict [:types envelope :schema])))))
          (testing "emit.adt reads :wire :proto, so the sums are unchanged"
            (is (= (adt/emit-ns-source flat {:namespace 'x.adt})
                   (adt/emit-ns-source strict {:namespace 'x.adt}))))
          (testing "the Typed Clojure type is the product type, alone or as the
                    first member of a union with its own sampling cases: a
                    sound over-approximation either way, since the constraints
                    only remove values"
            (let [types #(update-vals
                          (:types (domain/compile-domain
                                   % {:facets [:typed-clojure]}))
                          (comp :type :typed-clojure))
                  product (get (types flat) envelope)
                  constrained (get (types strict) envelope)]
              (is (= (dissoc (types flat) envelope)
                     (dissoc (types strict) envelope)))
              (is (or (= product constrained)
                      (= ['typed.clojure/U product] (take 2 constrained))))))
          (testing "every default facet still compiles"
            (is (= :compiled
                   (get-in (domain/compile-domain strict) [:report :status])))))))))
