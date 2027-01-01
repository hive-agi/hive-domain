(ns hive-domain.glue-route-test
  "The failure route of an effect is a reviewed, hashed part of its row."
  (:require [clojure.test :refer [deftest is testing]]
            [hive-domain.glue :as glue]
            [hive-domain.machine :as machine]
            [hive-domain.module :as module]
            [hive-domain.deadlock :as deadlock]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def fixture (module/describe "test/fixtures/glue/uci"))
(def spec (module/read-spec fixture))
(def table (get-in fixture [:config :glue]))
(def route {:transition :uci/transport-failed :input {}})

(defn- problem [f]
  (try (f) nil (catch clojure.lang.ExceptionInfo e (ex-data e))))

(defn- edit-row [mapping id f & args]
  (update mapping :bindings
          (fn [rows] (mapv #(if (= id (:transition %)) (apply f % args) %) rows))))

(defn- respec
  "[spec table] with transition declarations edited (path value ...) and the
   hash pinned again."
  [& edits]
  (let [changed (reduce (fn [acc [path value]]
                          (assoc-in acc (into [:machines :uci/engine :transitions] path) value))
                        spec (partition 2 edits))]
    [changed (assoc table :spec-hash (machine/declaration-hash {:domain changed :machine :uci/engine}))]))

(deftest the-single-candidate-is-derived-and-written-out
  (let [{:keys [transitions] :as manifest} (glue/manifest spec table)
        full (glue/reviewed-table spec table)]
    (is (every? #(not (contains? % :failure)) (:bindings table)))
    (is (= 7 (count (filter (comp #{route} :failure) (vals transitions)))))
    (is (every? #(= (= :pure (:effect %)) (not (contains? % :failure))) (vals transitions)))
    (is (= (sort-by :transition (:bindings full)) (:bindings full)))
    (is (= route (:failure (first (:bindings full)))))
    (is (= manifest (glue/manifest spec full)) "a derived and a written route are one binding")
    (is (= full (glue/reviewed-table spec full)))))

(deftest several-or-no-candidates-are-refused-by-name
  (let [two (edit-row table :uci/crash assoc :effect :pure)]
    (is (= {:reason :several-failure-routes :transition :uci/best-move
            :candidates [:uci/crash :uci/transport-failed]}
           (select-keys (problem #(glue/manifest spec two)) [:reason :transition :candidates])))
    (testing "naming one in every row settles it"
      (let [named (update two :bindings
                          (fn [rows] (mapv #(cond-> % (not= :pure (:effect %)) (assoc :failure route)) rows)))]
        (is (= route (get-in (glue/manifest spec named) [:transitions :uci/go :failure]))))))
  (is (= [:no-failure-route :uci/best-move]
         ((juxt :reason :transition)
          (problem #(glue/manifest spec (edit-row table :uci/transport-failed assoc :direction :command)))))))

(deftest a-written-route-is-checked
  (doseq [[id failure reason]
          [[:uci/go {:transition :uci/crash :input {}} :bad-failure-route]          ; internal, but effectful
           [:uci/go {:transition :uci/ready :input {}} :bad-failure-route]          ; pure, but an observation
           [:uci/go {:transition :uci/absent :input {}} :bad-failure-route]
           [:uci/go {:transition :uci/transport-failed :input {:extra 1}} :bad-failure-input]
           [:uci/go {:transition :uci/transport-failed} :bad-shape]
           [:uci/go (assoc route :same-as-success " ") :bad-shape]
           [:uci/ready route :failure-on-pure]]]
    (is (= [reason id] ((juxt :reason :transition)
                        (problem #(glue/manifest spec (edit-row table id assoc :failure failure)))))
        (pr-str id failure)))
  (testing "a route must be enabled wherever its effect is"
    (let [[changed mapping] (respec [:uci/transport-failed :guard]
                                    [:= [:get [:var :state] :phase] :idle])]
      (is (= [:disabled-failure-route :uci/best-move]
             ((juxt :reason :transition) (problem #(glue/manifest changed mapping))))))))

(deftest a-failure-that-looks-like-success-needs-a-reason
  ;; The model before this check existed: a failed release was simply Down.
  (let [[changed mapping] (respec [:uci/transport-failed :updates] {:phase :down :positioned false})
        refused (problem #(glue/manifest changed mapping))
        reason "the release is idempotent, a new launch repeats it"
        waived (edit-row mapping :uci/crash assoc :failure (assoc route :same-as-success reason))]
    (is (= {:reason :failure-looks-like-success :transition :uci/crash
            :failure-transition :uci/transport-failed
            :result {:phase :down :positioned false}}
           (select-keys refused [:reason :transition :failure-transition :result])))
    (is (contains? #{:handshake :idle :searching :stopping} (get-in refused [:state :phase])))
    (is (= reason (get-in (glue/manifest changed waived) [:transitions :uci/crash :failure :same-as-success])))))

(deftest only-reachable-pre-effect-states-can-collide
  ;; Crash and its route agree only where :positioned is already true.
  (let [phase-in (fn [phases] [:in [:get [:var :state] :phase] phases])
        verdict (fn [crash-phases]
                  (let [[changed mapping]
                        (respec [:uci/crash :guard] (phase-in crash-phases)
                                [:uci/crash :updates] {:phase :failed :positioned true}
                                [:uci/transport-failed :updates] {:phase :failed}
                                [:uci/launch :guard] (phase-in #{:down :failed})
                                [:uci/launch :updates] {:phase :handshake :positioned false})]
                    (select-keys (problem #(glue/manifest changed mapping)) [:reason :transition :state])))]
    (is (= {} (verdict #{:handshake})) "handshake is never positioned")
    (is (= {:reason :failure-looks-like-success :transition :uci/crash
            :state {:phase :idle :positioned true}}
           (verdict #{:handshake :idle})))))

(deftest a-cut-short-search-hides-no-collision
  (let [[changed mapping] (respec [:uci/transport-failed :updates] {:phase :down :positioned false})
        reachable deadlock/reachable]
    ;; The search sees the initial state alone, where Crash is not enabled.
    (with-redefs [deadlock/reachable (fn ([machine] (reachable machine 1))
                                       ([machine limit] (reachable machine limit)))]
      (is (= [:failure-looks-like-success :uci/crash]
             ((juxt :reason :transition) (problem #(glue/manifest changed mapping))))))))

(deftest the-route-is-in-the-binding-hash
  (let [hash-of #(:binding-hash (glue/manifest spec %))
        written (edit-row table :uci/go assoc :failure route)
        reasoned (edit-row table :uci/go assoc :failure (assoc route :same-as-success "reviewed"))]
    (is (= (hash-of table) (hash-of written)))
    (is (not= (hash-of table) (hash-of reasoned)))
    (is (= [:manifest-mismatch :uci/go :failure]
           ((juxt :reason :transition :field)
            (problem #(glue/preview spec table (glue/manifest spec reasoned))))))))

(deftest an-upgrade-refusal-names-the-remedy
  (let [message (fn [f] (try (f) nil (catch clojure.lang.ExceptionInfo e (ex-message e))))
        [changed mapping] (respec [:uci/transport-failed :updates] {:phase :down :positioned false})
        old (update (glue/manifest spec table) :transitions update-vals #(dissoc % :failure))]
    (doseq [[text parts]
            [[(message #(glue/manifest changed mapping)) [#"own state" #":same-as-success" #"regenerate"]]
             [(message #(glue/preview spec table old)) [#":missing\? true" #"regenerate"]]]
            part parts]
      (is (re-find part (str text)) (str part)))))

(deftest preview-carries-no-metadata
  (let [stamp {:hive/proof {:reached :proven}}
        tagged (update-in spec [:machines :uci/engine :initial] with-meta stamp)
        {:keys [initial fire]} (glue/preview tagged table)]
    (is (= {:phase :down :positioned false} initial))
    (is (nil? (meta initial)))
    (is (nil? (meta (:ok (fire (with-meta initial stamp) :uci/launch {})))))))
