(ns hive-domain.rule-premises-snapshot-test
  "Holds `hive-domain.examples.refine/rule-premises` to its pinned snapshot,
   `test/hive_domain/golden/rule-premises.edn`, which hive-ansatz carries
   byte for byte as `hive_ansatz/cbc/hive_domain_rule_premises.edn` and
   checks against its own rule table and soundness theorems.

   The snapshot is `{:snapshot/of :snapshot/sha256 :snapshot/table}`; the
   sha256 is over the UTF-8 bytes of the table's canonical print (sets as
   vectors and map keys in the order of their printed form), the function
   `hive-ansatz.cbc.lockstep/canonical-string` computes on the other side.

   A change to the table fails here until the snapshot is regenerated with
   `(write-snapshot!)` and copied to hive-ansatz. When hive-ansatz is on the
   classpath (alias :test-kernel), its copy must carry the same hash."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.pprint :as pp]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.examples.refine :as rf]
            [hive-domain.kernel-skip :as kernel])
  (:import (java.security MessageDigest)))

(def snapshot-file
  "The pinned snapshot, relative to the repository root."
  "test/hive_domain/golden/rule-premises.edn")

(def ansatz-copy
  "Classpath path of hive-ansatz's copy of the snapshot."
  "hive_ansatz/cbc/hive_domain_rule_premises.edn")

(defn- canonical
  [x]
  (cond
    (map? x) (into (sorted-map-by #(compare (pr-str %1) (pr-str %2)))
                   (map (fn [[k v]] [(canonical k) (canonical v)]))
                   x)
    (set? x) (vec (sort-by pr-str (map canonical x)))
    (vector? x) (mapv canonical x)
    (seq? x) (apply list (map canonical x))
    :else x))

(defn canonical-string
  "The printed canonical form of `table`: the bytes its hash is taken over."
  [table]
  (binding [*print-namespace-maps* false
            *print-length* nil
            *print-level* nil
            *print-meta* false]
    (pr-str (canonical table))))

(defn table-sha256
  "Lower-case hex sha256 of the UTF-8 bytes of `table`'s canonical string."
  [table]
  (let [d (.digest (MessageDigest/getInstance "SHA-256")
                   (.getBytes ^String (canonical-string table) "UTF-8"))]
    (apply str (map #(format "%02x" (bit-and % 0xff)) d))))

(defn snapshot
  "The snapshot of `table` (default the live `rule-premises`)."
  ([] (snapshot rf/rule-premises))
  ([table]
   {:snapshot/of 'hive-domain.examples.refine/rule-premises
    :snapshot/sha256 (table-sha256 table)
    :snapshot/table table}))

(defn write-snapshot!
  "Regenerate the pinned snapshot from the live table. Run it from the
   repository root, then copy the file to hive-ansatz's resources."
  []
  (spit snapshot-file (with-out-str (pp/pprint (snapshot)))))

(defn- read-edn [s] (when s (edn/read-string s)))

(defn- pinned [] (read-edn (let [f (io/file snapshot-file)] (when (.exists f) (slurp f)))))

(deftest the-snapshot-is-the-live-table
  (let [p (pinned)]
    (is (some? p) (str snapshot-file " is missing: run (write-snapshot!)"))
    (testing "the pinned table is the live table"
      (is (= rf/rule-premises (:snapshot/table p))
          "rule-premises changed: run (write-snapshot!) and copy it to hive-ansatz"))
    (testing "the pinned hash is the hash of the live table"
      (is (= (table-sha256 rf/rule-premises) (:snapshot/sha256 p))))
    (testing "the snapshot names what it is a snapshot of"
      (is (= 'hive-domain.examples.refine/rule-premises (:snapshot/of p))))))

(deftest the-hash-sees-a-change-and-not-an-order
  (testing "a renamed premise changes the hash"
    (is (not= (table-sha256 rf/rule-premises)
              (table-sha256 (assoc-in rf/rule-premises [:loop 2 :premise] :bounded)))))
  (testing "a dropped row changes the hash"
    (is (not= (table-sha256 rf/rule-premises)
              (table-sha256 (update rf/rule-premises :call (comp vec butlast))))))
  (testing "reordering rows changes the hash: premise order is part of the table"
    (is (not= (table-sha256 rf/rule-premises)
              (table-sha256 (update rf/rule-premises :seq (comp vec reverse))))))
  (testing "a set's iteration order does not"
    (is (= (table-sha256 {:a #{:P :G :I}}) (table-sha256 {:a (into #{} [:I :G :P])}))))
  (testing "a table read back from its own print hashes the same"
    (is (= (table-sha256 rf/rule-premises)
           (table-sha256 (edn/read-string (pr-str rf/rule-premises)))))))

(deftest hive-ansatz-carries-the-same-snapshot
  (if-let [r (io/resource ansatz-copy)]
    (let [theirs (read-edn (slurp r))]
      (is (= (table-sha256 rf/rule-premises) (:snapshot/sha256 theirs))
          (str "hive-ansatz's " ansatz-copy " is stale: copy " snapshot-file " there"))
      (is (= rf/rule-premises (:snapshot/table theirs))))
    (kernel/skip! "its snapshot copy was not compared")))
