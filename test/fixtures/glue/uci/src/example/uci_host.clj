(ns example.uci-host
  "The hand-written part of the UCI glue: seven leaves and a timeout."
  (:require [example.uci :as uci]))

(defn- leaf
  "`act!` answers true when the engine took it, false when nothing was sent."
  [act!]
  (fn [_ done!] (done! (if (act!) :ack :failure))))

(defn host [{:keys [start! release! send! reply!]}]
  (uci/host
   {:timeout-ns 2000000000
    :leaves {:engine/start (leaf start!)
             :engine/release (leaf release!)
             :engine/reply (leaf reply!)
             :wire/position (leaf #(send! "position startpos"))
             :wire/go (leaf #(send! "go movetime 100"))
             :wire/stop (leaf #(send! "stop"))
             :wire/quit (leaf #(send! "quit"))}}))
