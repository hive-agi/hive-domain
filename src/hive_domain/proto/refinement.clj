(ns hive-domain.proto.refinement
  "Decode a protobuf-typed RPC contract and its protobuf-JSON refinement tree."
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [hive-domain.examples.refine :as refine]
            [hive-domain.expr :as expr]
            [hive-domain.proto.behaviour :as behaviour]
            [malli.core :as m])
  (:import [com.google.protobuf ByteString DynamicMessage Descriptors$FileDescriptor]
           [com.google.protobuf.util JsonFormat]
           [java.io File PushbackReader StringReader]))

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(defn- refuse! [site reason value]
  (throw (ex-info (str "Proto refinement refused: " (:service site) "/" (:method site)
                       " " (name reason))
                  (merge {:error :hive-domain.proto/inexpressible
                          :option :refinement :reason reason :value value}
                         site))))

(defn- one-edn [site option text]
  (when (or (nil? text) (str/blank? text))
    (refuse! (assoc site :option option) :missing-expression text))
  (try
    (with-open [reader (PushbackReader. (StringReader. text))]
      (let [eof (Object.)
            value (edn/read {:eof eof} reader)]
        (when (or (identical? eof value)
                  (not (identical? eof (edn/read {:eof eof} reader))))
          (refuse! (assoc site :option option) :several-forms text))
        value))
    (catch clojure.lang.ExceptionInfo e (throw e))
    (catch Exception _ (refuse! (assoc site :option option) :unreadable-edn text))))

(defn- expression [site option text]
  (let [value (one-edn site option text)
        variables (set (expr/variables-in value))]
    (when-let [reason (behaviour/fragment-violation value variables)]
      (refuse! (assoc site :option option) reason text))
    value))

(defn- name-key [site text]
  (let [value (one-edn site :name text)]
    (when-not (and (keyword? value) (not (refine/reserved? value)))
      (refuse! site :invalid-variable text))
    value))

(defn- field [message name]
  (.getField message (.findFieldByName (.getDescriptorForType message) name)))

(defn- present? [message name]
  (contains? (.getAllFields message)
             (.findFieldByName (.getDescriptorForType message) name)))

(defn- required [site message name]
  (when-not (present? message name) (refuse! site :missing-field name))
  (field message name))

(defn- entries [site message name]
  (reduce (fn [acc entry]
            (let [k (name-key site (field entry "key"))]
              (when (contains? acc k) (refuse! site :duplicate-field k))
              (assoc acc k (expression site :expression (field entry "value")))))
          (sorted-map)
          (field message name)))

(defn- statement [site message]
  (when (seq (.asMap (.getUnknownFields message)))
    (refuse! site :unknown-statement-field (.asMap (.getUnknownFields message))))
  (let [nodes (vec (keys (.getAllFields message)))]
    (when-not (= 1 (count nodes)) (refuse! site :statement-variant (mapv #(.getName %) nodes)))
    (let [node (.getName (first nodes))
          body (field message node)
          child #(statement site (required site body %))
          leaf #(expression site :expression (required site body %))]
      (case node
        "skip" [:skip]
        "hole" [:hole (name-key site (required site body "id"))]
        "assign" [:assign (entries site body "bindings")]
        "seq" [:seq (child "first") (leaf "midpoint") (child "then")]
        "choice" (let [branches (field body "branches")]
                   (when (empty? branches) (refuse! site :empty-choice node))
                   (into [:case]
                         (map (fn [branch]
                                [(expression site :guard (required site branch "guard"))
                                 (statement site (required site branch "stmt"))]))
                         branches))
        "loop" [:loop {:guard (leaf "guard") :inv (leaf "invariant")
                        :variant (leaf "variant") :body (child "body")}]
        "call" (cond-> [:call (name-key site (required site body "operation"))
                         (entries site body "args")]
                 (present? body "into")
                 (into [:into (name-key site (field body "into"))]))
        "weaken" [:weaken (leaf "pre") (child "stmt")]
        "strengthen" [:strengthen (leaf "post") (child "stmt")]
        (refuse! site :statement-variant node)))))

(defn- contract [site message]
  (let [value (cond-> {:params (mapv #(name-key site %) (field message "params"))
                       :pre (expression site :pre (required site message "pre"))
                       :post (expression site :post (required site message "post"))
                       :frame (set (map #(name-key site %) (field message "frame")))}
                (present? message "result")
                (assoc :result (expression site :result (field message "result")))
                (seq (field message "effect"))
                (assoc :effect (entries site message "effect")))]
    (when (or (not (m/validate refine/Contract value))
              (not= (count (:frame value)) (count (field message "frame")))
              (not= (count (:params value)) (count (set (:params value)))))
      (refuse! site :invalid-contract value))
    value))

(defn- message-descriptors [files]
  (let [file (first (filter #(= "hive/domain/v1/refinement.proto" (.getName %)) files))]
    (when-not file
      (throw (ex-info "Missing refinement.proto descriptor"
                      {:error :hive-domain.proto/missing-refinement-descriptor})))
    (let [descriptor (Descriptors$FileDescriptor/buildFrom
                      file (make-array Descriptors$FileDescriptor 0))]
      {:contract (.findMessageTypeByName descriptor "RefinementContract")
       :tree (.findMessageTypeByName descriptor "RefinementTree")})))

(defn- contract-message [site descriptor bytes]
  (try
    (let [message (DynamicMessage/parseFrom descriptor ^ByteString bytes)]
      (when-not (empty? (.asMap (.getUnknownFields message)))
        (refuse! site :unknown-contract-field (.asMap (.getUnknownFields message))))
      message)
    (catch clojure.lang.ExceptionInfo e (throw e))
    (catch Exception _ (refuse! site :invalid-contract-wire bytes))))

(defn- tree-message [site descriptor file]
  (when-not (.isFile ^File file) (refuse! site :missing-tree (.getPath ^File file)))
  (try (let [builder (DynamicMessage/newBuilder descriptor)]
         (.merge (JsonFormat/parser) (slurp file) builder)
         (.build builder))
       (catch Exception e (refuse! site :invalid-tree-json (ex-message e)))))

(defn- tree-file [site proto-file path]
  (when-not proto-file (refuse! site :missing-proto-file path))
  (let [parent (.getCanonicalFile (.getParentFile ^File proto-file))
        file (when (and (string? path) (not (str/blank? path)))
               (.getCanonicalFile (io/file parent path)))]
    (when (or (nil? file) (.isAbsolute (io/file (or path "")))
              (not (str/ends-with? (or path "") ".json"))
              (and file (not (.startsWith (.toPath file) (.toPath parent)))))
      (refuse! site :unsafe-tree-path path))
    file))

(defn- refinement [descriptors proto-file service method]
  (let [site {:service (:service service) :method (:method method)}
        _ (when (:streaming? method)
            (refuse! site :streaming-rpc (:id method)))
        bytes (:refinement-contract method)
        path (:refinement-tree method)]
    (when-not (and bytes path)
      (refuse! site :incomplete-refinement
               (select-keys method [:refinement-contract :refinement-tree])))
    (let [contract (contract site (contract-message site (:contract descriptors) bytes))
          _ (when (not= (set (:frame contract)) (set (keys (:effect contract))))
              (refuse! site :contract-frame-effect-mismatch contract))
          file (tree-file site proto-file path)
          authored (tree-message site (:tree descriptors) file)
          stmt (statement site (required site authored "stmt"))
          triple (cond-> (assoc (select-keys contract [:pre :post :frame]) :stmt stmt)
                   (present? authored "result")
                   (assoc :result (expression site :result (field authored "result"))))]
      (when-not (m/validate refine/Triple triple)
        (refuse! site :invalid-triple (m/explain refine/Triple triple)))
      (when-let [names (not-empty (refine/reserved-names triple))]
        (refuse! site :reserved-name names))
      {:contract contract :triple triple :tree-file path})))

(defn refinements
  "One parsed tree and contract per annotated RPC. Half-declarations and
   unsafe/missing sidecars are refused by service and method."
  [files services resolve-proto]
  (let [annotated (for [service services
                        method (:methods service)
                        :when (or (:refinement-tree method)
                                  (:refinement-contract method))]
                    [service method])]
    (if (empty? annotated)
      {}
      (let [descriptors (message-descriptors files)]
        (reduce (fn [acc [service method]]
                  (let [id (:id method)]
                    (when (contains? acc id)
                      (refuse! {:service (:service service) :method (:method method)}
                               :duplicate-refinement-id id))
                    (assoc acc id (refinement descriptors
                                              (resolve-proto (:file service))
                                              service method))))
                (sorted-map) annotated)))))
