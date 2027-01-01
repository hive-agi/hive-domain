(ns hive-domain.compat-spelling-property-test
  "The answer about a pair does not get more permissive when its names are written
   with a namespace, on one side or on both, and every pair accepted so written
   fits.

   `:n` becomes `:d/n`, its value before the call `:old.d/n` or `:old/n`. No plain
   name is left on a side written so, hence both mean the same. `hive-domain.compat`
   reads the second writing and the oracle the first, so the oracle needs no rule
   for what a name with a namespace means; what is state and what the result it
   says by its own rule."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.test.check.generators :as gen]
            [hive-domain.compat-named-pairs :as named]
            [hive-domain.compat-oracle :as oracle]
            [hive-domain.compat-pairs :as pairs]
            [hive-domain.compat-property-test :as property]
            [hive-domain.compat.names :as names]
            [hive-domain.expr :as expr]
            [hive-domain.compat :as compat]
            [hive-domain.compat-field-pairs :as fields]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- v [x] [:var x])

;; ----------------------------------------------------------------- writing

(def ^:private spaces {:x "a" :y "b" :s "c" :n "d" :m "e"})

(def ^:private kept "The names that mean the result." #{:result :output :refine/ret})

(defn- writing
  "The writing of a plain name: `:plain` leaves it, `:full` writes `:old/n` as
   `:old.d/n`, `:short` leaves it."
  [spelling]
  (fn [x]
    (let [variable (keyword (name x))
          space (get spaces variable "z")]
      (cond
        (or (= :plain spelling) (kept x) (kept variable)) x
        (nil? (namespace x)) (keyword space (name x))
        (= :full spelling) (keyword (str "old." space) (name x))
        :else x))))

(defn- written [{:keys [params frame effect pre post] :as contract} write]
  (let [assertion (fn [expression]
                    (expr/substitute expression
                                     (into {} (map (fn [x] [x [:var (write x)]]))
                                           (expr/variables-in expression))))]
    (cond-> contract
      (map? params) (update :params update-keys write)
      (vector? params) (update :params #(mapv write %))
      frame (update :frame #(into #{} (map write) %))
      effect (update :effect #(-> % (update-keys write) (update-vals assertion)))
      (some? pre) (update :pre assertion)
      (some? post) (update :post assertion))))

(defn- names-in [{:keys [params frame effect pre post]}]
  (-> (set frame) (into (if (map? params) (keys params) params)) (into (keys effect))
      (into (oracle/reads pre)) (into (oracle/reads post))))

(defn- respelled
  "`pair` with each side in its own spelling. Where the two differ, the map says
   which name of the provider each name of the caller is."
  [{:keys [required provided param-map]} [ours theirs]]
  (let [caller (writing ours)
        provider (writing theirs)
        same (for [x (names-in required)
                   :when (not= (caller x) (provider x))]
               [x x])
        entries (into {} (map (fn [[from to]] [(caller from) (provider to)]))
                      (concat same param-map))]
    (cond-> {:required (written required caller) :provided (written provided provider)}
      (seq entries) (assoc :param-map entries))))

(def ^:private spellings
  "The spelling of the caller and that of the provider."
  [[:full :full] [:short :short] [:short :full] [:full :short]
   [:plain :full] [:plain :short] [:full :plain] [:short :plain]])

;; ------------------------------------------------------------------ search

(def ^:private gen-changing-pair
  "A pair whose caller bounds its parameter and whose provider may change it, or
   says something of its value before the call."
  (gen/let [type-id (gen/elements [:t/int :t/mid])
            [caller provider] (gen/elements [[:x :x] [:x :x] [:x :y] [:n :x]])
            bound (gen/choose 1 3)
            wanted (gen/elements [(v caller) (v caller) (v :result)])
            promise (gen/elements
                     (let [x (v provider) old (v (keyword "old" (name provider)))]
                       [[:= x [:+ old -1]] [:and [:= x 0] [:>= old 0]] [:= x old] [:>= old 0]
                        [:= (v :result) x] [:= (v :result) old] true]))]
    (let [side (fn [x pre post] {:params {x type-id} :types oracle/types :pre pre :post post})]
      (cond-> {:required (side caller [:>= (v caller) bound] [:>= wanted bound])
               :provided (side provider true promise)}
        (not= caller provider) (assoc :param-map {caller provider})))))

(def ^:private gen-role-pair
  "A pair in which it is the question what `:n` is: state, or a result."
  (let [n (v :n) old (v :old/n) result (v :result)]
    (gen/let [frames (gen/vector (gen/elements [nil nil nil #{:n} #{}]) 2)
              effect (gen/elements [nil nil nil {:n [:+ n 1]}])
              pres (gen/vector (gen/elements [true true true [:>= n 2] [:>= old 0]]) 2)
              wanted (gen/elements [[:>= result 2] [:>= n 2] [:>= n old] [:>= result old]
                                    [:and [:>= n old] [:>= result 1]]])
              promised (gen/elements [[:>= n 2] [:and [:>= n old] [:>= n 2]] [:= n [:+ old 1]]
                                      [:>= result old] [:= result 3] [:>= (v :m) 2]
                                      [:and [:= result n] [:>= n 2]]
                                      [:and [:= result 3] [:>= n old]]])
              swap? gen/boolean]
      (let [side (fn [frame pre post] (cond-> {:params {} :types oracle/types :pre pre :post post}
                                        frame (assoc :frame frame)))
            [wanted promised] (if swap? [promised wanted] [wanted promised])]
        {:required (side (first frames) (first pres) wanted)
         :provided (cond-> (side (second frames) (second pres) promised)
                     effect (assoc :effect effect))}))))

(defn- search
  "How many of `total` pairs of `generator` are accepted when written in
   `spelling`, the first accepted only so written, and the first accepted that
   does not fit."
  [generator total spelling]
  (reduce (fn [found i]
            (let [pair (gen/generate generator 30 (+ 20261228 i))
                  again (respelled pair spelling)]
              (if-not (oracle/accepted? again)
                found
                (cond-> (update found :accepted inc)
                  (not (or (:only-so found) (oracle/accepted? pair))) (assoc :only-so again)
                  (nil? (:wrong found)) (assoc :wrong (when-let [hit (oracle/hit pair)]
                                                        [again hit]))))))
          {:accepted 0 :only-so nil :wrong nil}
          (range total)))

(deftest a-pair-with-namespaces-is-accepted-only-if-the-plain-one-is-and-fits
  (doseq [[id generator total enough] [[:any property/gen-pair 1000 50]
                                       [:changing gen-changing-pair 300 25]
                                       [:roles gen-role-pair 800 25]]
          spelling (cons [:plain :plain] spellings)]
    (let [{:keys [accepted only-so wrong]} (search generator total spelling)]
      (println (str "compat spelling " id " " spelling ": " total " pairs, accepted " accepted))
      (testing (str id spelling)
        (is (nil? only-so))
        (is (nil? wrong))
        (is (< enough accepted) "enough pairs are accepted for the search to mean something")))))

(deftest the-search-sees-a-state-variable-taken-for-the-result
  (let [owners names/owners
        judged @#'names/judged]
    (testing "when the short spelling of an old value is that of a plain name alone"
      (with-redefs [names/owners (fn [contract x] (take 1 (owners (dissoc contract :params :frame :effect :pre :post) x)))]
        (is (:wrong (search gen-role-pair 800 [:short :short])))
        (is (:wrong (search gen-changing-pair 500 [:short :short])))))
    (testing "when a guess is not held against the names of the other side"
      (with-redefs [names/judged (fn [found own _ partner?] (judged found own #{} partner?))]
        (is (:wrong (search gen-role-pair 800 [:full :full])))))))

;; ------------------------------------------------------- the pairs by hand

(def ^:private by-hand
  "Every pair of the other tests that is written with plain names."
  (into {}
        (filter (fn [[_ {:keys [required provided]}]]
                  (every? #(contains? #{nil "old" "refine"} (namespace %))
                          (into (names-in required) (names-in provided)))))
        (mapcat (fn [[set-id found]] (map (fn [[id pair]] [[set-id id] pair]) found))
                {:compatible pairs/compatible :incompatible pairs/incompatible
                 :misread pairs/misread :compatible-too pairs/compatible-too
                 :beyond pairs/beyond-the-precondition
                 :refused pairs/refused-although-compatible
                 :named named/compatible :misplaced named/misplaced
                 :fields fields/without-a-type})))

(defn- unbroken?
  "True when both halves of `pair` can be stated and no state of its domain,
   whose names are written as the provider's, breaks one."
  [{:keys [required provided param-map domain]} write]
  (let [report (compat/check-compatibility {:model (some-> domain (update-keys write))}
                                           required provided param-map)]
    (every? #(= :checked (:status %)) (vals (:results report)))))

(deftest a-pair-by-hand-has-one-answer-in-both-spellings
  (is (< 100 (count by-hand)))
  (doseq [[id pair] by-hand
          :let [plain (unbroken? pair identity)]
          [_ theirs :as spelling] spellings
          :let [again (unbroken? (assoc (respelled pair spelling) :domain (:domain pair))
                                 (writing theirs))]]
    (testing (str id spelling)
      (if (contains? #{[:full :full] [:short :short]} spelling)
        (is (= plain again))
        (is (or plain (not again)))))))

(def ^:private oracle-type
  {:p/int :t/int :p/low :t/low :p/mid :t/mid :p/mid-too :t/mid :p/real :t/real :p/any :t/any
   :p/maybe-any :t/maybe-any :p/ab :t/ab :p/abc :t/abc :p/maybe-a :t/maybe-a
   :p/nil-first :t/nil-first :p/nil-last :t/nil-last})

(defn- in-oracle-types
  "`contract` over the types the oracle knows, or nil."
  [{:keys [params output] :as contract}]
  (let [params (if (map? params) params (zipmap params (repeat oracle/untyped)))
        known (assoc oracle-type oracle/untyped oracle/untyped)]
    (when (every? known (cond->> (vals params) output (cons output)))
      (cond-> (assoc contract :params (update-vals params known) :types oracle/types)
        output (update :output known)))))

(deftest every-pair-by-hand-that-is-accepted-fits
  (let [quantified? (fn [{:keys [pre post]}]
                      (some #{:every} (tree-seq coll? seq [pre post])))
        judged (for [[id {:keys [required provided] :as pair}] by-hand
                     :let [again (assoc pair :required (in-oracle-types required)
                                        :provided (in-oracle-types provided))]
                     :when (and (:required again) (:provided again)
                                (not-any? quantified? [required provided])
                                (oracle/accepted? again))]
                 [id (oracle/hit again)])]
    (is (< 25 (count judged)))
    (is (= [] (filterv second judged)))))

;; ---------------------------------------------------------------- one rule

(defn- roles [required provided param-map]
  (mapv (juxt :post names/unclear)
        (take 2 (names/canonical-pair required provided param-map))))

(deftest the-roles-do-not-depend-on-which-side-is-the-caller
  (doseq [[id generator] [[:any property/gen-pair] [:roles gen-role-pair]]
          i (range 3000)
          :let [{:keys [required provided param-map]} (gen/generate generator 30 (+ 5000 i))
                back (into {} (map (fn [[from to]] [to from])) param-map)]
          :when (= (count back) (count param-map))]
    (let [there (roles required provided (or param-map {}))
          again (roles provided required back)]
      (when (not= there (rseq again))
        (is (= there (rseq again)) (pr-str id i))))))
