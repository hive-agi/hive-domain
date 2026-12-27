(ns hive-domain.emit.web.fixtures
  "Machines and dialects the shared web lowering is tested on.

   HORIZON is `hive-domain.emit.go-fixtures` with its int64 fields narrowed to
   the safe integers of a double. PUBLISH has the shape of
   `hive-site.publish/spec`: two fields of one enum, an input of one int, and a
   transition with no update.

   `text-target` spells an expression as text to compare plans as data.
   `reading-target` spells it as a function of `{:state :input}`, so a plan can
   be run against the model."
  (:require [clojure.string :as str]
            [hive-domain.core :as domain]
            [hive-domain.emit.go-fixtures :as go-fixtures]
            [hive-domain.emit.web.names :as names]
            [hive-domain.emit.web.types :as types]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn lowered
  "`spec` compiled without the dead-end check, as the Go fixtures are."
  [spec]
  (domain/compile-unchecked (domain/normalize spec)))

(defn horizon-spec []
  (let [wide [:int {:min 0 :max types/safe-max}]]
    (assoc (go-fixtures/horizon-spec)
           :types {:horizon/state [:map {:closed true} [:watermark wide]]
                   :horizon/pass [:map {:closed true}
                                  [:settled wide] [:fence wide] [:last-read wide]
                                  [:exhausted :boolean] [:budget-spent :boolean]]})))

(defn- s [k] [:get [:var :state] k])

(def ^:private seen [:get [:var :input] :seen])

(def publish-refusals
  {:site/publish [:site/stale :site/not-valid :site/already-live]
   :site/save-valid [:site/stale :site/out-of-revisions]})

(defn publish-spec []
  (let [revision [:int {:min 0 :max 3}]
        fresh [:= seen (s :draft)]
        transition (fn [id guard updates]
                     [id {:id id :state :site/state :input :site/seen
                          :input-domain (mapv #(hash-map :seen %) (range 4))
                          :guard guard :updates updates}])]
    {:domain/id :site/v1
     :domain/version "0.1.0"
     :types {:site/verdict [:enum :none :valid :invalid]
             :site/seen [:map {:closed true} [:seen revision]]
             :site/state [:map {:closed true}
                          [:draft revision] [:draft-is :site/verdict]
                          [:live revision] [:live-is :site/verdict]]}
     :laws {:site/live-is-never-invalid
            {:kind :invariant :params {:state :site/state}
             :assert [:or [:= (s :live-is) :none] [:= (s :live-is) :valid]]}
            :site/nothing-live-before-publish
            {:kind :invariant :params {:state :site/state}
             :assert [:implies [:= (s :live) 0] [:= (s :live-is) :none]]}}
     :machines
     {:site/publication
      {:state :site/state
       :initial {:draft 0 :draft-is :none :live 0 :live-is :none}
       :terminal [:= (s :draft) 3]
       :invariants [:site/live-is-never-invalid :site/nothing-live-before-publish]
       :transitions
       (into {}
             [(transition :site/save-valid [:and fresh [:< (s :draft) 3]]
                          {:draft-is :valid :draft [:+ (s :draft) 1]})
              (transition :site/publish
                          [:and fresh [:= (s :draft-is) :valid] [:< (s :live) (s :draft)]]
                          {:live-is (s :draft-is) :live (s :draft)})
              (transition :site/refuse-stale [:not= seen (s :draft)] {})])}}}))

(def gate-refusals
  "One refusal id in three transitions, as `hive-site.machine.video-gate` has."
  {:gate/advance [:gate/not-playing :gate/past-the-end]
   :gate/finish [:gate/not-playing :gate/not-at-the-end]
   :gate/pause [:gate/not-playing]
   :gate/play [:gate/not-paused]})

(defn gate-spec
  "Three transitions share one input record with no field."
  []
  (let [playing [:= (s :phase) :playing]
        transition (fn [id input inputs guard updates]
                     [id {:id id :state :gate/state :input input :input-domain inputs
                          :guard guard :updates updates}])]
    {:domain/id :gate/v1
     :domain/version "0.1.0"
     :types {:gate/phase [:enum :paused :playing :done]
             :gate/nothing [:map {:closed true}]
             :gate/tick [:map {:closed true} [:by [:int {:min 0 :max 2}]]]
             :gate/state [:map {:closed true}
                          [:phase :gate/phase] [:at [:int {:min 0 :max 2}]]]}
     :laws {}
     :machines
     {:gate/m
      {:state :gate/state
       :initial {:phase :paused :at 0}
       :terminal [:= (s :phase) :done]
       :transitions
       (into {}
             [(transition :gate/play :gate/nothing [{}]
                          [:and [:= (s :phase) :paused]] {:phase :playing})
              (transition :gate/pause :gate/nothing [{}] [:and playing] {:phase :paused})
              (transition :gate/finish :gate/nothing [{}]
                          [:and playing [:= (s :at) 2]] {:phase :done})
              (transition :gate/advance :gate/tick (mapv #(hash-map :by %) (range 3))
                          [:and playing [:<= [:+ (s :at) [:get [:var :input] :by]] 2]]
                          {:at [:+ (s :at) [:get [:var :input] :by]]})])}}}))

(defn leap-spec
  "A step whose input type is wider than its input domain: `:by` 2 and 3 are never
   exported, and lead out of the state type from 4 on."
  []
  {:domain/id :leap/v1
   :domain/version "0.1.0"
   :types {:leap/state [:map {:closed true} [:n [:int {:min 0 :max 5}]]]
           :leap/size [:map {:closed true} [:by [:int {:min 0 :max 3}]]]}
   :laws {}
   :machines
   {:leap/m
    {:state :leap/state
     :initial {:n 0}
     :transitions
     {:leap/jump {:id :leap/jump :state :leap/state :input :leap/size
                  :input-domain [{:by 0} {:by 1}]
                  :guard [:<= (s :n) 4]
                  :updates {:n [:+ (s :n) [:get [:var :input] :by]]}}}}}})

(def walk-refusals
  {:walk/advance [:walk/went-back :walk/too-far]})

(defn walk-spec
  "Fields of a million values with a check scope of three, all of them whole
   thousands: no exported case tells the slack 2000 from 3999, or a place from
   the thousand it is in."
  []
  (let [place [:int {:min 0 :max 1000000}]
        places [0 1000 2000]
        at [:get [:var :input] :at]]
    {:domain/id :walk/v1
     :domain/version "0.1.0"
     :types {:walk/state [:map {:closed true} [:last place] [:farthest place]]
             :walk/place [:map {:closed true} [:at place]]}
     :laws {:walk/near-the-farthest
            {:kind :invariant :params {:state :walk/state}
             :assert [:<= (s :farthest) [:+ (s :last) 2000]]}}
     :machines
     {:walk/m
      {:state :walk/state
       :state-domain (vec (for [last places farthest places] {:last last :farthest farthest}))
       :initial {:last 0 :farthest 0}
       :invariants [:walk/near-the-farthest]
       :transitions
       {:walk/advance {:id :walk/advance :state :walk/state :input :walk/place
                       :input-domain (mapv #(hash-map :at %) places)
                       :guard [:and [:<= (s :last) at] [:<= at [:+ (s :last) 2000]]]
                       :updates {:last at :farthest [:max (s :farthest) at]}}}}}}))

(defn- joined [separator]
  (fn [texts] (str "(" (str/join separator texts) ")")))

(def text-dialect
  {:int str
   :bool str
   :enum names/member-constructor
   :read (fn [root field] (str (name root) "." (:name field)))
   :arith (fn [op a b] (str "(" a " " (name op) " " b ")"))
   :negate (fn [a] (str "(- " a ")"))
   :extremum (fn [which texts] (str (name which) ((joined ", ") texts)))
   :compare (fn [op a b] (str "(" a " " (name op) " " b ")"))
   :all (joined " and ")
   :any (joined " or ")
   :not (fn [a] (str "(not " a ")"))
   :if (fn [c a b] (str "(if " c " then " a " else " b ")"))})

(def text-target
  {:dialect text-dialect
   :value-name names/camel
   :reserved {:values #{} :types #{} :fields #{}}})

(def ^:private host
  {:+ + :- - :* * :min min :max max := = :< < :<= <= :> > :>= >=})

(defn- applied [op & readings]
  (fn [env] (apply (host op) (map #(% env) readings))))

(def reading-dialect
  "Every text is a function of `{:state :input}`."
  {:int constantly
   :bool constantly
   :enum (fn [_ member] (constantly member))
   :read (fn [root field] #(get-in % [root (:key field)]))
   :arith applied
   :negate (partial applied :-)
   :extremum (fn [which readings] (apply applied which readings))
   :compare applied
   :all (fn [readings] (fn [env] (every? #(% env) readings)))
   :any (fn [readings] (fn [env] (boolean (some #(% env) readings))))
   :not complement
   :if (fn [c a b] (fn [env] (if (c env) (a env) (b env))))})

(def reading-target
  (assoc text-target :dialect reading-dialect))
