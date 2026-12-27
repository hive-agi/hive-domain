(ns hive-domain.lowering-agreement.tools
  "Drivers for the two external checkers the agreement tests ask: TLC (many
   expressions per run, one `PrintT` each, on a one-state model) and the real
   Ansatz kernel through hive-ansatz. Both are resolved lazily and answer nil
   when their tool is not on the classpath, so callers can print SKIP."
  (:require [clojure.java.io :as io]
            [clojure.string :as str])
  (:import [java.io ByteArrayOutputStream PrintStream]
           [java.lang.management ManagementFactory]
           [java.net URL URLClassLoader]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]
           [javax.management ObjectName]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn tla-available?
  "True when SANY and TLC are on the classpath (alias :test-tla)."
  []
  (boolean (and (io/resource "tla2sany/drivers/SANY.class")
                (io/resource "tlc2/TLC.class"))))

(defn- with-temp-dir [f]
  (let [dir (.toFile (Files/createTempDirectory "hive-domain-agree-"
                                                (make-array FileAttribute 0)))]
    (try (f dir)
         (finally (doseq [file (reverse (file-seq dir))]
                    (io/delete-file file true))))))

(defn- with-tla-tools
  "As `hive-domain.emit.tla-test`: TLC keeps static state, so each run gets
   its own classloader over the tla2tools jar and its MBeans are removed."
  [f]
  (let [thread (Thread/currentThread)
        previous (.getContextClassLoader thread)
        server (ManagementFactory/getPlatformMBeanServer)
        tlc-beans (ObjectName. "tlc2.*:*")
        host (clojure.lang.RT/baseLoader)
        jars (->> ["tla2sany.drivers.SANY" "tlc2.TLC"]
                  (map #(-> (Class/forName % false host)
                            .getProtectionDomain .getCodeSource .getLocation))
                  distinct)
        delegate (fn [name]
                   (if (some #(str/starts-with? name %) ["tla2sany." "tlc2." "util." "pcal."])
                     (throw (ClassNotFoundException. name))
                     (.loadClass host name)))
        host-classes (proxy [ClassLoader] [host]
                       (loadClass
                         ([name] (delegate name))
                         ([name _resolve?] (delegate name))))]
    (with-open [loader (URLClassLoader. (into-array URL jars) host-classes)]
      (locking server
        (let [existing (set (.queryNames server tlc-beans nil))]
          (try
            (.setContextClassLoader thread loader)
            (f #(Class/forName % true loader))
            (finally
              (.setContextClassLoader thread previous)
              (doseq [bean (.queryNames server tlc-beans nil) :when (not (existing bean))]
                (.unregisterMBean server bean)))))))))

(defn- sany-errors
  "nil when SANY accepts `path`, else its log."
  [load-class dir path]
  (let [resolver (clojure.lang.Reflector/invokeConstructor
                  (load-class "util.SimpleFilenameToStream") (to-array [(str dir)]))
        spec (clojure.lang.Reflector/invokeConstructor
              (load-class "tla2sany.modanalyzer.SpecObj") (to-array [path resolver]))
        log (ByteArrayOutputStream.)]
    (with-open [out (PrintStream. log)]
      (let [code (clojure.lang.Reflector/invokeStaticMethod
                  (load-class "tla2sany.drivers.SANY") "frontEndMain"
                  (to-array [spec path out]))]
        (when-not (and (zero? code)
                       (.isSuccess (.getParseErrors spec))
                       (.isSuccess (.getSemanticErrors spec)))
          (str log))))))

(defn- tlc-output
  [load-class dir module config]
  (let [tool-io (load-class "util.ToolIO")
        tlc (clojure.lang.Reflector/invokeConstructor (load-class "tlc2.TLC") (object-array 0))
        tool (fn [method & args]
               (clojure.lang.Reflector/invokeStaticMethod tool-io method (to-array args)))
        args (into-array String ["-workers" "1" "-metadir" (str (io/file dir "states"))
                                 "-config" config module])]
    (tool "setMode" (.getInt (.getField tool-io "TOOL") nil))
    (tool "setUserDir" (str dir))
    (when (.handleParameters tlc args)
      (.process tlc)
      (str/join "\n" (tool "getAllMessages")))))

(defn- module-text
  "A one-state module whose invariant prints `<<i, value>>` for each
   definition `E<i>`. `definitions` is a seq of [i tla-text]; a text that reads
   state wraps itself in a `LET` binding the identifiers it reads."
  [definitions]
  (str "---- MODULE Agree ----\nEXTENDS Integers, Sequences, TLC\nVARIABLE v\nvars == <<v>>\n"
       (str/join (map (fn [[i text]] (str "E" i " == " text "\n")) definitions))
       "Init == v = 0\nNext == UNCHANGED vars\nSpec == Init /\\ [][Next]_vars\n"
       "Probe == v = 0"
       (str/join (map (fn [[i _]] (str " /\\ PrintT(<<" i ", E" i ">>)")) definitions))
       "\n====\n"))

(def ^:private cfg "SPECIFICATION Spec\nINVARIANTS\n  Probe\n")

(defn- run-batch
  "{:values {i \"text\"}} or {:error log}, for one module of `definitions`."
  [definitions]
  (with-temp-dir
    (fn [dir]
      (let [module (io/file dir "Agree.tla")
            config (io/file dir "Agree.cfg")]
        (spit module (module-text definitions))
        (spit config cfg)
        (with-tla-tools
          (fn [load-class]
            (if-let [errors (sany-errors load-class dir (str module))]
              {:error errors}
              (let [output (tlc-output load-class dir (str module) (str config))
                    values (into {}
                                 (keep (fn [line]
                                         (when-let [[_ i value]
                                                    (re-matches #"<<(\d+), (.*)>>" line)]
                                           [(parse-long i) value])))
                                 (str/split-lines (or output "")))]
                (if (= (set (map first definitions)) (set (keys values)))
                  {:values values}
                  {:error (str "TLC printed no value for every definition:\n" output)})))))))))

(defn tlc-values
  "TLC's value, as text, of each TLA+ expression in `texts` (id -> text): a map
   id -> \"TRUE\" | \"-3\" | ... or, for an expression SANY rejects,
   `{:rejected log}`. Expressions SANY rejects are isolated by bisection, so
   one bad rendering never hides the others. nil when TLA+ tools are absent."
  [texts]
  (when (tla-available?)
    (letfn [(run [entries]
              (if (empty? entries)
                {}
                (let [{:keys [values error]} (run-batch entries)]
                  (cond
                    values values
                    (= 1 (count entries)) {(ffirst entries) {:rejected error}}
                    :else (let [[left right] (split-at (quot (count entries) 2) entries)]
                            (merge (run left) (run right)))))))]
      (run (vec (sort-by key texts))))))

(defn- adapter [sym]
  (try (requiring-resolve sym) (catch Throwable _not-on-the-classpath nil)))

(defn kernel
  "`{:prove (fn [theorem params prop tactics])}` over the live Ansatz kernel:
   the function answers nil when the kernel accepts the proof and the
   rejection text otherwise. nil when hive-ansatz or the kernel is absent."
  []
  (let [live-env (adapter 'hive-ansatz.adapters.ansatz/live-env)
        prove! (adapter 'hive-ansatz.ports/prove!)]
    (when (and live-env prove!)
      (let [env (live-env)]
        {:prove (fn [theorem params prop tactics]
                  (prove! env theorem params prop tactics))}))))
