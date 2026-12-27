(ns hive-domain.art.render
  "Renders the SVG pictures to PNG in a running VectorCraft, over its control port.

  Start the app (0.27 or later) with a token file, then run this with babashka and
  the same file:

    export VECTORCRAFT_CONTROL_TOKEN_FILE=/absolute/path/control.token
    vectorcraft --control 7990 --control-token-file $VECTORCRAFT_CONTROL_TOKEN_FILE
    bb dev/hive_domain/art/render.clj <scale> <in.svg> <out.png> [<in.svg> <out.png> ...]

  Paths are absolute. Documents that are open in that app are closed first."
  (:require [cheshire.core :as json]
            [clojure.java.io :as io]
            [clojure.string :as str]))

(def ^:private port 7990)

(defn- token
  "The control token of the app, from the file both sides were given."
  []
  (let [file (System/getenv "VECTORCRAFT_CONTROL_TOKEN_FILE")]
    (when-not file
      (throw (ex-info "Set VECTORCRAFT_CONTROL_TOKEN_FILE to the app's token file." {})))
    (str/trim (slurp file))))

(defn- ask!
  "One request on an open connection. Answers its :result, or throws what the app answered."
  [out in method params]
  (.write out (str (json/generate-string {:id 1 :method method :params params}) "\n"))
  (.flush out)
  (let [{:keys [ok result error]} (json/parse-string (.readLine in) true)]
    (if ok result (throw (ex-info (str method ": " error) {:method method})))))

(defn- call!
  "One control request on a connection of its own, which first shows the token."
  [method params]
  (with-open [socket (doto (java.net.Socket. "127.0.0.1" (int port)) (.setSoTimeout 90000))
              out    (io/writer socket)
              in     (io/reader socket)]
    (ask! out in "auth" {:token (token)})
    (ask! out in method params)))

(defn render!
  "Opens `svg`, writes it to `png` at `scale` and closes it. Answers the size."
  [scale svg png]
  (let [{:keys [warnings]} (call! "app.open" {:path svg})
        size (call! "ui.render" {:path png :scale scale})]
    (call! "engine.execute" {:command "file.close" :params {}})
    (assoc (select-keys size [:width :height]) :png png :warnings warnings)))

(defn -main [scale & files]
  (call! "engine.execute" {:command "file.closeAll" :params {}})
  (doseq [[svg png] (partition 2 files)]
    (println (render! (parse-double scale) svg png))))

(when (= *file* (System/getProperty "babashka.file"))
  (apply -main *command-line-args*))
