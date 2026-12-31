(ns hive-domain.glue.host
  "Runs one glue driver: a worker that calls the leaves, a tick that keeps the
   deadline, and a buffer for observations that arrive while an effect is in
   flight. The generated `host` and transition functions are the way in; see
   doc/glue.md."
  (:require [hive-domain.glue.fault :as fault])
  (:import [java.util.concurrent Semaphore TimeUnit]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def ^:private host-keys
  "Host options with what each must be; every other key is the driver's."
  {:tick-ms pos-int? :buffer-limit nat-int?})

(defn- checked-config [config]
  (when-let [key (some (fn [[key ok?]] (when-not (ok? (get config key 1)) key)) host-keys)]
    (throw (ex-info (str "Invalid glue host: " (name key))
                    {:error ::invalid :reason :bad-runtime :key key})))
  config)

(defn- signalling
  "`leaf` with a done! that wakes the worker once the outcome is settled."
  [wake! leaf]
  (fn [intent done!]
    (leaf intent (fn [outcome] (let [row (done! outcome)] (wake!) row)))))

(defn- keeping-interrupts
  "`leaf` for the host's own worker. An interrupt while the leaf runs is the
   leaf's, so the next one does not see it; one from before stays set for the
   worker."
  [leaf]
  (fn [intent done!]
    (let [earlier? (Thread/interrupted)]
      (try (leaf intent done!)
           (catch InterruptedException _ (done! :ambiguous) nil)
           (finally
             (Thread/interrupted)
             (when earlier? (.interrupt (Thread/currentThread))))))))

(defn- print-row!
  "The report without a :report hook: one line on *err* that names the
   transition and its effect, never the input."
  [row]
  (binding [*out* *err*]
    (println "hive-domain.glue.host:"
             (pr-str (select-keys row [:outcome :returned :reason :transition :effects :intent-id
                                       :tries :ended? :error])))))

(defn- reporter
  "`report` as a function that cannot end the thread that calls it, except for
   an error of the virtual machine. A row found while the host is locked is
   `noted`; `exclusively` reports it after the release. What is not a function
   is left for the driver to refuse."
  [lock noted report]
  (if (fn? report)
    (fn [row]
      (if (Thread/holdsLock lock)
        (vswap! noted conj row)
        (fault/contained nil #(report row)))
      nil)
    report))

(defn- report-all!
  "Report every row, also after one whose report threw, then throw the first
   error."
  [report rows]
  (when-let [error (reduce (fn [earlier row]
                             (try (report row) earlier
                                  (catch Throwable error (or earlier error))))
                           nil rows)]
    (throw error)))

(defn- exclusively
  "`(f)` under the host lock. The rows it found are reported after the lock is
   released, so a hook may wait for a thread that uses this host."
  [{:keys [lock noted report]} f]
  (let [rows (volatile! nil)]
    (try
      (locking lock
        (try (f)
             (finally (vreset! rows @noted) (vreset! noted []))))
      (finally (report-all! report @rows)))))

(defn- driver-runtime [{:keys [leaves] :as config} wrap]
  (cond-> (apply dissoc config (keys host-keys))
    (map? leaves) (update :leaves update-vals #(if (fn? %) (wrap %) %))))

(defn- snapshot [{:keys [driver]}] ((get-in driver [:port :snapshot])))

(defn- submit! [{:keys [driver]} version {:keys [direction transition input]}]
  (let [entry (case direction
                :command (get-in driver [:port :submit!])
                :observation (get-in driver [:runtime :observe!])
                :internal (get-in driver [:runtime :internal!]))]
    (entry version transition input)))

(defn- refused [reason {:keys [transition]}]
  {:outcome :refused :reason reason :transition transition})

;; Every submission holds the host lock, so only a settlement can move the
;; version meanwhile, and there is none while nothing is in flight. The driver
;; lock is only ever taken inside this one.

(def ^:private delivery-tries
  "How often a buffered step whose delivery throws is tried."
  3)

(defn- offer!
  "Submit the first buffered step. Its row, or `{:fault error}` when that threw
   and the step has a try left, or an :undelivered row when it has none."
  [{:keys [tries] :as context} version {:keys [transition direction] :as step}]
  (try (submit! context version step)
       (catch Throwable error
         (if (< (vswap! tries inc) delivery-tries)
           {:fault error}
           {:outcome :undelivered :transition transition :direction direction
            :tries @tries :error (str error)}))))

(defn- drain!
  "Deliver buffered steps in arrival order until one is in flight. A step leaves
   the buffer with its journal row, or with a report that it was given up. One
   that is refused was answered :buffered before, so it is reported. Returns
   the fault of a step that stays first in the buffer, else nil."
  [{:keys [buffer tries report] :as context}]
  (loop []
    (when-let [step (peek @buffer)]
      (let [{:keys [in-flight version]} (snapshot context)]
        (when-not in-flight
          (let [{:keys [fault outcome] :as row} (offer! context version step)]
            (or fault
                (do (vswap! buffer pop)
                    (vreset! tries 0)
                    (when (#{:refused :undelivered} outcome) (report row))
                    (recur)))))))))

(defn- drain-untried!
  "`drain!` for a caller with a step of its own. A buffered step that failed is
   tried again by `step!` alone, and its fault is not the caller's unless it is
   an error of the virtual machine."
  [{:keys [tries] :as context}]
  (when (zero? @tries)
    (when-let [fault (drain! context)]
      (when (fault/fatal? fault) (throw fault)))))

(defn- closed
  "Why the host takes no more steps, or nil."
  [{:keys [stopped? ended?]}]
  (cond @stopped? :host-stopped
        @ended? :loop-ended))

(defn- serving
  "`(f)` under the host lock, or `(otherwise reason)` once the host is closed.
   Everything that can reserve an effect comes through here, and the host is
   closed under the same lock, so nothing is reserved after that."
  [context otherwise f]
  (exclusively context #(if-let [reason (closed context)] (otherwise reason) (f))))

(defn- buffer! [{:keys [buffer buffer-limit report]} step]
  (if (< (count @buffer) buffer-limit)
    (do (vswap! buffer conj step)
        {:outcome :buffered :transition (:transition step)})
    (doto (refused :buffer-full step) report)))

(defn- accept!
  "Submit an observation or internal step now, or keep it while one is in
   flight or waits before it."
  [{:keys [buffer wake!] :as context} step]
  (drain-untried! context)
  (let [{:keys [in-flight version]} (snapshot context)
        row (if (or in-flight (seq @buffer))
              (buffer! context step)
              (submit! context version step))]
    (wake!)
    row))

(defn- deliver!
  "An observation or internal step. It is never dropped for being early."
  [context step]
  (serving context #(refused % step) #(accept! context step)))

(defn- decide!
  "Submit a command once everything buffered before it is delivered, or while
   an effect is in flight, which refuses it. It is refused too while a buffered
   step waits for another try, and when it expects a version that only the
   effect in flight can bring: the buffered steps come first. nil when an
   effect settled meanwhile: the caller tries again."
  [{:keys [buffer tries] :as context} step expected]
  (drain-untried! context)
  (let [{:keys [in-flight version]} (snapshot context)
        expected (or expected version)
        guessed? (not= expected version)]
    (cond
      (empty? @buffer) (submit! context expected step)
      in-flight (if guessed? (refused :stale-version step) (submit! context version step))
      (pos? @tries) (refused :undelivered-step step))))

(defn- command!
  "A command is decided now or refused, never queued: its caller chose it for
   the state it saw. Without `expected` the version is read here, and a command
   that lost a race with a settlement is decided again."
  [{:keys [wake!] :as context} step expected]
  (serving context
           #(refused % step)
           #(loop []
              (let [row (decide! context step expected)]
                (if (or (nil? row) (and (nil? expected) (= :stale-version (:reason row))))
                  (recur)
                  (do (wake!) row))))))

(defn- deliver-buffered!
  "Nothing once the host is closed: what is buffered then is for `stop!`."
  [context]
  (when-let [fault (serving context (constantly nil) #(drain! context))]
    (throw fault)))

(defn- step!
  "Deliver what is buffered and run at most one leaf. Returns its intent id.
   Throws the fault of a buffered step that could not be delivered; the next
   call tries it again."
  [{:keys [driver] :as context}]
  (deliver-buffered! context)
  (when-some [intent-id ((get-in driver [:runtime :dispatch!]))]
    (deliver-buffered! context)
    intent-id))

(defn- stop! [{:keys [buffer tries stopped? wake!] :as context}]
  (exclusively context
               (fn []
                 (vreset! stopped? true)
                 (let [undelivered (vec @buffer)]
                   (vreset! buffer clojure.lang.PersistentQueue/EMPTY)
                   (vreset! tries 0)
                   (wake!)
                   undelivered))))

(defn- context
  "The state of one host. `wrap` is applied to each leaf."
  [make-driver config wrap]
  (let [{:keys [buffer-limit]} (checked-config config)
        lock (Object.)
        noted (volatile! [])
        report (reporter lock noted (or (:report config) print-row!))
        signal (Semaphore. 0)
        wake! #(.release signal)]
    {:driver (make-driver (driver-runtime (assoc config :report report)
                                          (comp wrap (partial signalling wake!))))
     :lock lock :noted noted :report report :signal signal :wake! wake!
     :buffer (volatile! clojure.lang.PersistentQueue/EMPTY)
     :buffer-limit (or buffer-limit 1024)
     :tries (volatile! 0)
     :stopped? (volatile! false)
     :ended? (volatile! false)}))

(defn- controls [{:keys [driver lock buffer] :as context}]
  {:port {:description (get-in driver [:port :description])
          :request! (fn request!
                      ([transition input] (request! transition input nil))
                      ([transition input expected]
                       (command! context {:direction :command :transition transition :input input} expected)))
          :snapshot (fn [] (locking lock (assoc (snapshot context) :buffered (count @buffer))))}
   :runtime {:observe! (fn [transition input]
                         (deliver! context {:direction :observation :transition transition :input input}))
             :internal! (fn [transition input]
                          (deliver! context {:direction :internal :transition transition :input input}))
             :step! (partial step! context)
             :tick! (get-in driver [:runtime :tick!])
             :journal (get-in driver [:runtime :journal])
             :stop! (partial stop! context)}})

(defn open
  "A host without threads around `(make-driver runtime)`, for tests and for
   embedding in another scheduler: the caller runs :step! and :tick!."
  [make-driver config]
  (controls (context make-driver config identity)))

(defn- guarded
  "Run one loop turn. A fault is reported and the loop goes on. An error of the
   virtual machine, an interrupt from outside a leaf, and an error of the
   virtual machine in the report itself are thrown: they end the loop."
  [{:keys [report]} turn]
  (try (turn)
       (catch Throwable error
         (when (or (fault/fatal? error) (instance? InterruptedException error))
           (throw error))
         (report {:outcome :loop-failed :error (str error)}))))

(defn- work!
  "One turn of the worker: run leaves until there is none. An interrupt from
   outside a leaf is seen by the wait, which throws."
  [{:keys [^Semaphore signal] :as context} tick-ms]
  (.tryAcquire signal (long tick-ms) TimeUnit/MILLISECONDS)
  (.drainPermits signal)
  (while (and (not (closed context))
              (not (.isInterrupted (Thread/currentThread)))
              (step! context))))

(defn- keep-deadline!
  "One turn of the tick."
  [{:keys [driver wake!]} tick-ms]
  (Thread/sleep (long tick-ms))
  (when ((get-in driver [:runtime :tick!])) (wake!)))

(defn- unless-thrown [fallback f]
  (try (f) (catch Throwable _ fallback)))

(defn- settle-last!
  "Tick on a closed host until nothing is in flight. No error and no interrupt
   ends this early: the other thread may be gone, or in a leaf that does not
   return."
  [{:keys [driver report] :as context} tick-ms]
  (while (unless-thrown true #(:in-flight (snapshot context)))
    (unless-thrown nil #(do (Thread/interrupted) (Thread/sleep (long tick-ms))))
    (unless-thrown nil #(try ((get-in driver [:runtime :tick!]))
                             (catch Throwable error
                               (report {:outcome :loop-failed :error (str error)}))))))

(defn- run-loop!
  "The whole life of a loop's thread: `(turn!)` until the host is closed.
   However the loop is left, the host is closed first; the report, which may
   throw, comes after that; and the last effect is waited for in any case."
  [{:keys [lock ended? report] :as context} tick-ms turn!]
  (try
    (try
      (try (while (not (closed context)) (guarded context turn!))
           (finally (locking lock (vreset! ended? true))))
      (catch Throwable error
        (report {:outcome :loop-failed :ended? true :error (str error)})
        (when (fault/fatal? error) (throw error))))
    (finally (settle-last! context tick-ms))))

(defn- spawn! [title f]
  (doto (Thread. ^Runnable f (str "glue-" title)) (.setDaemon true) (.start)))

(defn- default-tick-ms
  "A tenth of the timeout, between 1 and 100 ms."
  [timeout-ns]
  (-> (quot timeout-ns 10000000) (max 1) (min 100)))

(defn start
  "Run `(make-driver runtime)` with a worker and a tick, each on a daemon
   thread, and return {:port :runtime}.

   `config` is the driver's runtime (:leaves, :timeout-ns, :clock, :report,
   :redact-refused) plus :tick-ms (default a tenth of the timeout, at most 100)
   and :buffer-limit (default 1024 waiting observations and internal steps).

   :port has :request! [transition input] or [transition input expected-version]
   and :snapshot, and is all an application caller needs. :runtime has
   :observe!, :internal! [transition input], :journal and :stop!, which ends
   the worker and returns the steps still buffered. :reserved and :buffered are
   not success; :last-settled in the snapshot tells how an effect ended.
   :report gets each row that needs attention, on the thread that found it,
   after the host is unlocked. Without one, a line without the input goes to
   *err*.

   Every accepted effect ends in exactly one of four ways (its leaf is run, a
   journal row settles it without a run, it is reported as :refused or
   :undelivered, or :stop! returns it), and as soon as one of the two loops has
   ended, whatever the way, the host refuses every step as :loop-ended and
   reserves nothing more."
  [make-driver {:keys [timeout-ns tick-ms] :as config}]
  (let [context (context make-driver config keeping-interrupts)
        tick-ms (or tick-ms (default-tick-ms timeout-ns))]
    (spawn! "worker" (fn [] (run-loop! context tick-ms #(work! context tick-ms))))
    (spawn! "tick" (fn [] (run-loop! context tick-ms #(keep-deadline! context tick-ms))))
    (controls context)))
