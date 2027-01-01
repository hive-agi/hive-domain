(ns hive-domain.law-role-live-test
  "What the `prove` task stamps on a law that an operation and a transition
   share, through the REAL kernel and TLC. Without them the test says it
   measured nothing."
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [hive-domain.evidence :as evidence]
            [hive-domain.fs :as fs]
            [hive-domain.kernel-skip :as kernel]
            [hive-domain.module :as module]
            [hive-domain.recife-port :as recife-port]
            [hive-domain.refused-machine :as refused]
            [hive-domain.tools :as tools]
            [hive-domain.workspace :as workspace]
            [hive-domain.core :as domain]
            [hive-domain.proof :as proof])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- temp-dir ^java.io.File []
  (.toFile (Files/createTempDirectory "hive-domain-law-role" (make-array FileAttribute 0))))

(defn- x [variable] [:get [:var variable] :x])

(defn- shared-spec
  "One law of `params` and `assert`, named by an operation of `signature` and,
   when `checked?`, checked on the one transition, which takes the inputs 0
   and 1 of a type that has 0 to 3. The ids are unique to `run`: the kernel
   keeps a theorem name for the life of the JVM."
  [run signature params assert checked?]
  (let [id #(keyword run %)
        flag [:get [:var :state] :flag]
        in (id "in")
        typed #(update-vals % (constantly in))]
    {:domain/id (id "v1") :domain/version "0.1.0"
     :types {(id "state") [:map {:closed true} [:flag :boolean]]
             in [:map {:closed true} [:x [:int {:min 0 :max 3}]]]}
     :operations {(id "op") {:methods [{:signature (vec (repeat signature in)) :output in
                                        :law (id "law")}]}}
     :laws {(id "law") (cond-> {:kind :relation :params (typed params) :assert assert}
                         checked? (assoc :checked-on {:transition (id "set")}))}
     :machines {(id "m") {:state (id "state") :initial {:flag false}
                          :invariants [] :liveness [] :terminal [:= flag true]
                          :transitions {(id "set") {:id (id "set") :state (id "state") :input in
                                                    :input-domain [{:x 0} {:x 1}]
                                                    :guard [:= flag false]
                                                    :updates {:flag true}}}}}}))

(defn- proved
  "`[exit status-of-the-law]` of `prove` over the spec, or the reasons it is
   refused for."
  [signature params assert checked?]
  (let [run (str "role" (System/nanoTime))
        root (temp-dir)
        dir (io/file root "shared")]
    (fs/write-text! (io/file dir "domain-gen.edn")
                    (pr-str {:namespace 'shared.generated.spec :output-dir "src-generated"
                             :domain-version "0.1.0"}))
    (fs/write-text! (io/file dir "VERSION") "0.1.0\n")
    (fs/write-text! (io/file dir "src-generated" "shared" "generated" "spec.cljc")
                    (str "(ns shared.generated.spec)\n(def spec "
                         (pr-str (shared-spec run signature params assert checked?)) ")\n"))
    (try
      (let [exit (atom nil)
            _ (with-out-str (reset! exit (:exit (workspace/run root ["prove" "shared"]))))
            [described] (module/discover root)
            bundle (evidence/read (evidence/bundle-file (module/output-dir described) "shared"))]
        [@exit (get-in bundle [:laws (keyword run "law") :status])])
      (catch clojure.lang.ExceptionInfo e
        (into (sorted-set) (map :reason) (:errors (ex-data e)))))))

(defn- prove!
  "`[exit status-of-the-law]` of a real `prove` over `spec`, whose law is
   `law`, or the reasons the spec is refused for."
  [spec law]
  (let [root (temp-dir)
        dir (io/file root "shared")]
    (fs/write-text! (io/file dir "domain-gen.edn")
                    (pr-str {:namespace 'shared.generated.spec :output-dir "src-generated"
                             :domain-version "0.1.0"}))
    (fs/write-text! (io/file dir "VERSION") "0.1.0\n")
    (fs/write-text! (io/file dir "src-generated" "shared" "generated" "spec.cljc")
                    (str "(ns shared.generated.spec)\n(def spec " (pr-str spec) ")\n"))
    (try
      (let [exit (atom nil)
            _ (with-out-str (reset! exit (:exit (workspace/run root ["prove" "shared"]))))
            [described] (module/discover root)
            bundle (evidence/read (evidence/bundle-file (module/output-dir described) "shared"))]
        [@exit (get-in bundle [:laws law :status])])
      (catch clojure.lang.ExceptionInfo e
        (into (sorted-set) (map :reason) (:errors (ex-data e)))))))

(defn- kernel-status
  "The status the kernel gives `law` of a `spec` that `check` refuses only for a
   step that breaks a law, so that `prove` never asks the kernel."
  [spec law]
  (let [backend (proof/ansatz-backend (workspace/ansatz-ports (temp-dir)))
        proved (proof/prove! (refused/step-breaks-only spec) backend)]
    (get-in (evidence/bundle proved {:module "shared"}) [:laws law :status])))

(deftest ^:kernel no-false-shared-law-is-stamped-by-a-real-prove
  (if (nil? (workspace/ansatz-ports (temp-dir)))
    (kernel/skip! "the live prove run was not measured")
    ;; without recife the machine has no model check, so no run exits 0; what
    ;; the kernel stamps on the law is measured either way
    (let [stamped (if (tools/unavailable? (recife-port/port))
                    (fn [_exit status] [1 status])
                    vector)]
      (testing "output = input, and arg0 = arg1: false of the method, refused at the transition"
        (is (= #{:unknown-variable}
               (proved 1 {:input 0 :output 0} [:= (x :output) (x :input)] true)
               (proved 2 {:arg0 0 :arg1 0} [:= (x :arg0) (x :arg1)] true))))
      (testing "the same laws on the operation alone get no stamp"
        (is (= (stamped 1 :unproven)
               (proved 1 {:input 0 :output 0} [:= (x :output) (x :input)] false)
               (proved 2 {:arg0 0 :arg1 0} [:= (x :arg0) (x :arg1)] false))))
      (testing "true at every step, false of an input the method takes: no stamp"
        (is (= (stamped 1 :unproven) (proved 1 {:input 0} [:<= (x :input) 1] true))))
      (testing "true for both uses"
        (is (= (stamped 0 :proven) (proved 1 {:input 0} [:<= (x :input) 3] true)))))))

(deftest ^:kernel a-law-false-at-one-of-its-uses-gets-no-stamp
  ;; The operation takes x up to 1 and the transition up to 3.
  (if (nil? (workspace/ansatz-ports (temp-dir)))
    (kernel/skip! "the live prove run was not measured")
    (let [stamp (fn [limit params {:keys [operation? low-methods by] :or {by (comp last prove!)}}]
                  (let [run (str "use" (System/nanoTime))
                        id #(keyword run %)
                        method (fn [input] {:signature [(id input)] :output (id "low")
                                            :law (id "law")})]
                    (by (cond-> (-> (shared-spec run 1 {} [:<= (x :input) limit] true)
                                    (assoc-in [:types (id "low")]
                                              [:map {:closed true} [:x [:int {:min 0 :max 1}]]])
                                    (assoc-in [:machines (id "m") :transitions (id "set")
                                               :input-domain] [{:x 0} {:x 3}])
                                    (assoc-in [:laws (id "law") :params]
                                              (into {} (for [[p t] params] [p (id t)])))
                                    (assoc :operations {(id "op") {:methods [(method "low")]}}))
                          (not operation?) (dissoc :operations)
                          low-methods (-> (update-in [:laws (id "law")] dissoc :checked-on)
                                          (assoc-in [:operations (id "op") :methods]
                                                    (mapv method low-methods))))
                        (id "law"))))
          shared {:operation? true}]
      (doseq [[params uses] [[{} shared] [{:state "state"} shared] [{} {:operation? false}]]]
        (testing (str "false at the step " (pr-str params uses))
          (is (= :step-violates-law (stamp 1 params uses)) "prove refuses the spec")
          (is (= :unproven (stamp 1 params (assoc uses :by kernel-status))) "the kernel alone")))
      (testing "true at both uses"
        (is (= :proven (stamp 3 {} shared)))
        (is (= :proven (stamp 3 {:state "state"} shared))))
      (testing "two methods of one operation"
        (is (= :unproven (stamp 1 {} {:operation? true :low-methods ["low" "in"]})))
        (is (= :proven (stamp 1 {} {:operation? true :low-methods ["low"]}))))
      (testing "a declared type is the type of every use, or the law is refused"
        (doseq [declared ["in" "low"]]
          (is (= :law-param-type-differs (stamp 1 {:input declared} shared))))))))

(deftest ^:kernel a-step-law-is-not-proven-over-a-narrower-type-than-the-machine
  ;; The machine reaches n = 3 and the step fires at 2; the narrow type ends at 1.
  (if (nil? (workspace/ansatz-ports (temp-dir)))
    (kernel/skip! "the live prove run was not measured")
    (let [stamp (fn [by step-type params limit]
                  (let [run (str "narrow" (System/nanoTime))
                        id #(keyword run %)
                        n [:get [:var :state] :n]
                        up-to (fn [m] [:map {:closed true} [:n [:int {:min 0 :max m}]]])
                        outcome
                        (by
                         {:domain/id (id "v1") :domain/version "0.1.0"
                          :types {(id "state") (up-to 3) (id "low") (up-to 1) (id "in") [:enum :go]}
                          :laws {(id "law") {:kind :relation :params (update-vals params id)
                                             :checked-on {:transition (id "inc")}
                                             :assert [:<= n limit]}}
                          :machines {(id "m") {:state (id "state") :initial {:n 0}
                                               :invariants [] :liveness [] :terminal [:= n 3]
                                               :transitions
                                               {(id "inc") {:id (id "inc") :state (id step-type)
                                                            :input (id "in") :input-domain [:go]
                                                            :guard [:< n 3]
                                                            :updates {:n [:+ n 1]}}}}}}
                         (id "law"))]
                    (if (vector? outcome) (peek outcome) outcome)))]
      (testing "the transition declares the narrow type"
        (doseq [params [{} {:state "low"} {:state "state"} {:s "low"}]]
          (is (contains? (stamp prove! "low" params 1) :transition-state-differs) (pr-str params))))
      (testing "it declares the machine's"
        (doseq [params [{} {:state "state"}]]
          (is (= #{:step-violates-law} (stamp prove! "state" params 1)) "prove refuses the spec")
          (is (= :unproven (stamp kernel-status "state" params 1)) "the kernel alone"))
        (is (= :proven (stamp prove! "state" {} 3)))))))

(deftest ^:kernel an-invariant-is-not-proven-beside-a-wider-transition
  ;; The machine is typed 0..`machine-max` and its transition 0..3, over states of
  ;; its own, so the machine reaches n = 3.
  (if-let [ports (workspace/ansatz-ports (temp-dir))]
    (let [n [:get [:var :state] :n]
          up-to (fn [m] [:map {:closed true} [:n [:int {:min 0 :max m}]]])
          spec (fn [id machine-max step-type limit]
                 {:domain/id (id "v1") :domain/version "0.1.0"
                  :types {(id "state") (up-to machine-max) (id "wide") (up-to 3)
                          (id "in") [:enum :go]}
                  :laws {(id "law") {:kind :invariant :params {:state (id "state")}
                                     :targets #{:ansatz} :assert [:<= n limit]}}
                  :machines {(id "m") {:state (id "state") :initial {:n 0}
                                       :invariants [(id "law")] :liveness []
                                       :terminal [:= n 3]
                                       :transitions
                                       {(id "inc") {:id (id "inc") :state (id step-type)
                                                    :input (id "in") :input-domain [:go]
                                                    :state-domain (mapv #(hash-map :n %) (range 4))
                                                    :guard [:< n 3]
                                                    :updates {:n [:+ n 1]}}}}}})
          ids (fn [] (let [run (str "wide" (System/nanoTime))] #(keyword run %)))
          stamp (fn [& args] (let [id (ids)] (prove! (apply spec id args) (id "law"))))
          verdict (fn [& args]
                    (try
                      (let [proved (proof/prove! (domain/compile-domain (apply spec (ids) args))
                                                 (proof/ansatz-backend ports))]
                        (evidence/run-verdict (:domain proved)
                                              (evidence/bundle proved {:module "wide"})))
                      (catch clojure.lang.ExceptionInfo e
                        (into (sorted-set) (map :reason) (:errors (ex-data e))))))
          absent (tools/unavailable recife-port/unavailable-reason)
          tlc? (not (tools/unavailable? (recife-port/port)))
          refused #{:transition-state-differs}]
      (println "an-invariant-is-not-proven-beside-a-wider-transition: TLC" (if tlc? "present" "absent"))
      (testing "prove, with TLC where it is on the classpath"
        (is (= refused (stamp 1 "wide" 1))))
      (testing "prove without TLC"
        (with-redefs [recife-port/port (constantly absent)]
          (is (= refused (stamp 1 "wide" 1)))))
      (testing "through the library, with no model check gathered"
        (is (= refused (verdict 1 "wide" 1))))
      (testing "one type for both: the true invariant is proven, the false one is not"
        (is (= [(if tlc? 0 1) :proven] (stamp 3 "state" 3)))
        (is (= :verified (verdict 3 "state" 3)))
        (let [[exit status] (stamp 3 "state" 1)]
          (is (= 1 exit))
          (is (contains? #{:unproven :failed} status)))))
    (kernel/skip! "the wider transition was not measured")))

(deftest ^:kernel a-step-law-that-another-machine-lists-is-refused
  ;; The law is checked on a counter 0..1 and listed by one of 0..3, which
  ;; reaches n = 2, where it is false.
  (if-let [ports (workspace/ansatz-ports (temp-dir))]
    (let [n [:get [:var :state] :n]
          counter (fn [id label top]
                    (let [step (id (str label "-inc"))]
                      {:state (id label) :initial {:n 0} :invariants [] :liveness []
                       :terminal [:= n top]
                       :transitions {step {:id step :state (id label)
                                           :input (id "in") :input-domain [:go]
                                           :guard [:< n top] :updates {:n [:+ n 1]}}}}))
          up-to (fn [top] [:map {:closed true} [:n [:int {:min 0 :max top}]]])
          spec (fn [run bucket]
                 (let [id #(keyword run %)]
                   (cond-> {:domain/id (id "v1") :domain/version "0.1.0"
                            :types {(id "low") (up-to 1) (id "wide") (up-to 3)
                                    (id "in") [:enum :go]}
                            :laws {(id "law") {:kind :relation :params {}
                                               :checked-on {:transition (id "low-inc")}
                                               :assert [:<= n 1]}}
                            :machines {(id "a") (counter id "low" 1)
                                       (id "b") (counter id "wide" 3)}}
                     bucket (assoc-in [:machines (id "b") bucket] [(id "law")]))))
          run (fn [] (str "listed" (System/nanoTime)))
          stamp (fn [bucket] (let [run (run)] (prove! (spec run bucket) (keyword run "law"))))
          verdict (fn [bucket]
                    (try
                      (let [proved (proof/prove! (domain/compile-domain (spec (run) bucket))
                                                 (proof/ansatz-backend ports))]
                        (evidence/run-verdict (:domain proved)
                                              (evidence/bundle proved {:module "listed"})))
                      (catch clojure.lang.ExceptionInfo e
                        (into (sorted-set) (map :reason) (:errors (ex-data e))))))]
      (testing "listed by nobody, it is proven where it is checked"
        (is (= :proven (peek (stamp nil))))
        (is (= :verified (verdict nil))))
      (doseq [bucket [:invariants :liveness]]
        (testing (pr-str bucket)
          (is (= #{:law-kind-mismatch} (stamp bucket)) "the real prove")
          (is (= #{:law-kind-mismatch} (verdict bucket)) "no model check gathered"))))
    (kernel/skip! "the listed step law was not measured")))

(deftest ^:kernel prove-names-a-step-law-without-a-value
  ;; The optional field :n is absent at the only step the machine takes.
  (if (nil? (workspace/ansatz-ports (temp-dir)))
    (kernel/skip! "the live prove run was not measured")
    (let [n [:get [:var :state] :n]
          done [:get [:var :state] :done]
          run (str "absent" (System/nanoTime))
          id #(keyword run %)]
      (is (= #{:law-not-evaluable}
             (prove! {:domain/id (id "v1") :domain/version "0.1.0"
                      :types {(id "state") [:map {:closed true}
                                            [:n {:optional true} [:int {:min 0 :max 3}]]
                                            [:done :boolean]]
                              (id "in") [:enum :go]}
                      :laws {(id "law") {:kind :relation :params {}
                                         :checked-on {:transition (id "finish")}
                                         :assert [:<= n 2]}}
                      :machines {(id "m") {:state (id "state") :initial {:done false}
                                           :state-domain [{:done false} {:done true}]
                                           :invariants [] :liveness [] :terminal [:= done true]
                                           :transitions
                                           {(id "finish") {:id (id "finish") :state (id "state")
                                                           :input (id "in") :input-domain [:go]
                                                           :guard [:= done false]
                                                           :updates {:done true}}}}}}
                     (id "law")))))))
