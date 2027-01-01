(ns hive-domain.compat-property-test
  "No generated contract pair that `hive-domain.compat` accepts has a call or an
   end that shows it does not fit (`hive-domain.compat-oracle`).

   The kernel is not asked: `oracle/accepted?` takes every step before it and
   enumerates the obligations the kernel would be given."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.test.check.generators :as gen]
            [clojure.walk :as walk]
            [hive-domain.compat-oracle :as oracle]
            [hive-domain.compat.call :as call]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- v [x] [:var x])

;; ------------------------------------------------------------- generators

(defn- gen-atom
  "One comparison over `names`."
  [names]
  (gen/let [x (gen/elements names)
            shape (gen/frequency [[6 (gen/return :constant)] [2 (gen/return :name)]
                                  [2 (gen/return :member)] [1 (gen/return :successor)]])
            op (gen/elements [:< :<= :> :>= := :not=])
            y (gen/elements names)
            n (gen/choose 0 3)
            k (gen/elements [:a :b :c])]
    (case shape
      :constant [op (v x) n]
      :name [op (v x) (v y)]
      :member (if (= :not= op) [:not= (v x) k] [:in (v x) (conj #{:a} k)])
      :successor [:= (v x) [:+ (v y) 1]])))

(defn- gen-assertion [names]
  (if (empty? names)
    (gen/return true)
    (gen/frequency [[3 (gen/return true)]
                    [6 (gen-atom names)]
                    [1 (gen/let [a (gen-atom names) b (gen-atom names) op (gen/elements [:and :or])]
                         [op a b])]])))

(def ^:private gen-type
  (gen/frequency [[3 (gen/return oracle/untyped)]
                  [8 (gen/elements [:t/int :t/low :t/mid])]
                  [6 (gen/elements (vec (sort (keys oracle/types))))]]))

(def ^:private gen-type-pair
  "The caller's type of a parameter and the provider's: one type, a narrower and
   a wider one, a type and none, or any two."
  (gen/frequency
   [[3 (gen/fmap (fn [t] [t t]) gen-type)]
    [3 (gen/elements [[:t/low :t/mid] [:t/low :t/int] [:t/mid :t/int] [:t/a :t/ab] [:t/ab :t/abc]
                      [:t/int :t/any] [:t/low :t/maybe-low] [:t/real :t/any]
                      [:t/maybe-a :t/nil-last] [:t/maybe-a :t/nil-first]
                      [:t/default :t/optional]])]
    [2 (gen/elements [[oracle/untyped :t/any] [oracle/untyped :t/maybe-any]
                      [oracle/untyped :t/int] [:t/int oracle/untyped]])]
    [2 (gen/tuple gen-type gen-type)]]))

(def ^:private gen-frame
  (gen/frequency [[2 (gen/return nil)]
                  [1 (gen/return #{:x})]
                  [3 (gen/fmap set (gen/vector (gen/elements [:n :s :x :x :output]) 0 2))]]))

(defn- renamed [expression image]
  (walk/postwalk (fn [e] (if (and (vector? e) (= :var (first e)))
                           (let [x (second e)]
                             [:var (if (= "old" (namespace x))
                                     (keyword "old" (name (image (keyword (name x)))))
                                     (image x))])
                           e))
                 expression))

(defn- integer-twin
  "`expression` with each strict comparison to a number made the wide one that
   says the same of integers, and the other way round: `x > 0` and `x >= 1` part
   at 0.5."
  [expression]
  (walk/postwalk (fn [e]
                   (if (and (vector? e) (= 3 (count e)) (int? (peek e)))
                     (let [[op x n] e]
                       (case op
                         :> [:>= x (inc n)] :>= [:> x (dec n)]
                         :< [:<= x (dec n)] :<= [:< x (inc n)]
                         e))
                     e))
                 expression))

(defn- gen-near
  "An assertion near `assertion`: itself, one that says the same of integers,
   itself said of another name, nothing, or any."
  [assertion names]
  (gen/frequency
   [[4 (gen/return assertion)]
    [3 (gen/return (integer-twin assertion))]
    [2 (gen/return true)]
    [2 (if (empty? names)
         (gen/return assertion)
         (gen/fmap (fn [to] (renamed assertion (constantly to)))
                   (gen/elements (vec (remove #(= "old" (namespace %)) names)))))]
    [2 (gen-assertion names)]]))

(defn- names-in-pre [params frame] (-> (vec params) (into params) (into frame) (conj :m)))

(defn- names-in-post [params frame]
  (let [state (into (vec params) (or frame [:n]))]
    (-> state (conj :result :result) (into (map #(keyword "old" (name %))) state))))

(defn- contract [params frame output pre post]
  (cond-> {:params params :types oracle/types :pre pre :post post}
    frame (assoc :frame frame)
    output (assoc :output output)))

(def ^:private gen-param-map
  "None, or one or two names sent to others, most often with their old values."
  (gen/frequency
   [[4 (gen/return {})]
    [3 (gen/let [entries (gen/vector (gen/tuple (gen/elements [:x :y :n :s :result])
                                                (gen/elements [:x :y :n :s :result])) 1 2)
                 old? (gen/frequency [[3 (gen/return true)] [1 (gen/return false)]])]
         (cond-> (into {} entries)
           old? (into (map (fn [[from to]] [(keyword "old" (name from)) (keyword "old" (name to))]))
                      entries)))]]))

(def gen-pair
  "A caller, a provider made from it with a few changes, and a map of names."
  (gen/let [params (gen/elements [[] [] [:x] [:x] [:x] [:x :y]])
            pairs (gen/vector gen-type-pair 2)
            param-map gen-param-map
            frame gen-frame
            other-frame (gen/frequency
                         [[2 (gen/return (when frame (set (map #(get param-map % %) frame))))]
                          [1 gen-frame]])
            outputs (gen/frequency [[5 (gen/return [oracle/untyped oracle/untyped])]
                                    [1 (gen/tuple gen-type gen-type)]])
            pre (gen-assertion (names-in-pre params frame))
            post (gen-assertion (names-in-post params frame))]
    (let [image #(get param-map % %)
          taken (mapv image params)
          [output other-output] (map #(when-not (= oracle/untyped %) %) outputs)]
      (gen/let [other-pre (gen-near (renamed pre image) (names-in-pre taken other-frame))
                other-post (gen-near (renamed post image) (names-in-post taken other-frame))]
        (cond-> {:required (contract (zipmap params (map first pairs)) frame output pre post)
                 :provided (contract (zipmap taken (map second pairs)) other-frame other-output
                                     other-pre other-post)}
          (seq param-map) (assoc :param-map param-map))))))

;; ------------------------------------------------------------------ search

(defn- frameless
  "`contract` without what says that a name is state: its frame, and its old
   values, which become a number."
  [contract]
  (let [plain (fn [expression]
                (walk/postwalk #(if (and (vector? %) (= :var (first %)) (namespace (second %))) 0 %)
                               expression))]
    (-> (dissoc contract :frame) (update :pre plain) (update :post plain))))

(defn- odd-form
  "The type of a caller's or provider's parameter that Malli reads otherwise than
   it looks, when `hit` is a call with a value of it."
  [{:keys [required provided param-map]} {:keys [why call]}]
  (when (= :call why)
    (some (fn [[x given]]
            (let [value (get-in call [:args x])]
              (cond
                (and (nil? value) (= :t/nil-first (get-in provided [:params (get param-map x x)]))) :F7
                (and (map? value) (= :t/default given)) :F8)))
          (:params required))))

(defn kind
  "The known fault that lets the wrongly accepted `pair` through, read off the
   `hit` against it, else `:other`. The letters are those of the review of round
   2; `:mapped-result` is a map that sends the result elsewhere."
  [{:keys [required provided param-map] :as pair} hit]
  (let [image #(get param-map % %)
        params (keys (:params required))
        state (into (into #{} (map image) (oracle/state-of required)) (oracle/state-of provided))
        named (distinct (concat params (:frame required)
                                (remove namespace (oracle/reads (:pre required)))
                                (remove namespace (oracle/reads (:post required)))))]
    (or (odd-form pair hit)
        (cond
          (not= :result (image :result)) :mapped-result
          (some (fn [x] (and (= oracle/untyped (get-in required [:params x]))
                             (not (contains? #{nil oracle/untyped}
                                             (get-in provided [:params (image x)])))
                             (= :call (:why hit))
                             (not (int? (get-in hit [:call :args x])))))
                params) :B1
          (and (seq named) (not (apply distinct? (map image named)))) :F5
          (some state (concat (map image params) (keys (:params provided)))) :B2
          (or (some #{:result :output} state)
              (not= (mapv (comp oracle/own-result frameless) [required provided])
                    (oracle/results pair))) :F3
          :else :other))))

(defn run
  "The outcome of `total` pairs from `seed` on: how many were accepted, and by
   kind how many of those do not fit, with the first pair and its position."
  [seed total]
  (reduce (fn [found i]
            (let [pair (gen/generate gen-pair 30 (+ seed i))]
              (if-not (oracle/accepted? pair)
                found
                (let [found (update found :accepted inc)]
                  (if-let [hit (oracle/hit pair)]
                    (update-in found [:hits (kind pair hit)]
                               #(-> (or % {:first (inc i) :count 0 :pair pair :hit hit})
                                    (update :count inc)))
                    found)))))
          {:total total :accepted 0 :hits {}}
          (range total)))

(deftest no-accepted-pair-fails-to-fit
  ;; a longer run: -J-Dhive.domain.compat.seed=<n> -J-Dhive.domain.compat.pairs=<n>
  (let [seed (Long/getLong "hive.domain.compat.seed" 20261225)
        total (Long/getLong "hive.domain.compat.pairs" 6000)
        started (System/currentTimeMillis)
        {:keys [accepted hits]} (run seed total)]
    (println (str "compat property: seed " seed ", " total " pairs, " accepted " accepted, "
                  (reduce + (map :count (vals hits))) " of them do not fit, "
                  (- (System/currentTimeMillis) started) " ms"))
    (testing "enough pairs are accepted for the search to mean something"
      (is (< (quot total 20) accepted) (str accepted " accepted")))
    (doseq [[fault {:keys [pair hit] :as found}] hits]
      (is (nil? hit) (pr-str fault (select-keys found [:first :count])
                             (walk/postwalk #(if (map? %) (dissoc % :types) %) pair) hit)))))

(def ^:private gen-resting-pair
  "A pair whose answer can rest on the caller's precondition: the provider ties
   its result or the state to the parameter, or leaves the state open."
  (gen/let [type-id (gen/elements [:t/int :t/mid])
            frame (gen/elements [nil #{:n}])
            bound (gen/choose 1 3)
            shift (gen/choose -1 1)
            pre-read (gen/elements [(v :x) (v :x) (v :n) [:+ (v :x) (v :n)]])
            beside (gen/elements [true [:>= (v :n) 1] [:<= (v :x) 3]])
            post-read (gen/elements [(v :result) (v :x) (v :n) [:+ (v :x) (v :n)]])
            promise (gen/elements [true [:= (v :result) (v :x)] [:>= (v :result) (v :x)]
                                   [:= (v :n) (v :x)] [:= (v :n) (v :old/n)]
                                   [:>= (v :n) (v :old/n)] [:>= (v :n) 0]])]
    {:required (contract {:x type-id} frame nil [:and [:>= pre-read bound] beside]
                         [:>= post-read (+ bound shift)])
     :provided (contract {:x type-id} frame nil true promise)}))

(defn- resting
  "How many of `total` resting pairs are accepted, how many of those only for
   what the precondition says, and the first accepted one that does not fit."
  [total]
  (reduce (fn [found i]
            (let [pair (gen/generate gen-resting-pair 30 i)]
              (cond-> found
                (oracle/accepted? pair)
                (-> (update :accepted inc)
                    (update :resting + (if (oracle/accepted? (assoc-in pair [:required :pre] true)) 0 1))
                    (update :wrong #(or % (when-let [hit (oracle/hit pair)] [pair hit])))))))
          {:accepted 0 :resting 0 :wrong nil}
          (range total)))

(deftest what-is-carried-past-the-call-is-still-true-there
  (let [{:keys [resting wrong]} (resting 1500)]
    (is (nil? wrong))
    (is (< 50 resting) "enough pairs rest on the precondition"))
  (testing "a premise that kept what is said of the state would be caught"
    (let [kept call/kept]
      (with-redefs [call/kept (fn [pre _ names] (kept pre (constantly true) names))]
        (is (some? (:wrong (resting 1500))))))))
