(ns hive-domain.proto.oneof
  "Opt-in Malli constraints for the REAL oneof groups of a Proto message.

   The product view flattens a real oneof into optional keys, so a map carrying
   two arms of one group validates. `:oneof-policy` closes that gap in the
   emitted schema. The default, `:flatten`, leaves every schema exactly as it
   was.

   Everything here is pure and works on plain data. Groups are GIVEN, as the
   `{group-key [arm keys in declaration order]}` table `hive-domain.proto`
   reads from the descriptor's real oneofs. Nothing in this namespace infers a
   group from optional keys.")

;; SPDX-License-Identifier: LicenseRef-MITNC-1.1
;; Copyright (C) 2026 Pedro Gomes Branquinho (BuddhiLW)

(def policies
  "The policies a real oneof can be held to.

   :flatten     no constraint; the arms stay independent optional keys
   :at-most-one two arms of the group never appear together; none is legal
   :exactly-one at-most-one, and one arm must be present"
  #{:flatten :at-most-one :exactly-one})

(defn normalize
  "`{:default policy :groups {type-id {group-key policy}}}` from the
   `:oneof-policy` option: nil (flatten), one policy keyword for every group, or
   that map itself, whose `:groups` overrides the default per real oneof.

   Throws on an unknown policy or an unknown key, so a typo never silently
   falls back to `:flatten`."
  [policy]
  (let [shaped (cond
                 (nil? policy) {:default :flatten :groups {}}
                 (keyword? policy) {:default policy :groups {}}
                 (map? policy) (merge {:default :flatten :groups {}} policy)
                 :else nil)
        groups (:groups shaped)
        group-policies (when (map? groups)
                         (mapcat (fn [[_ by-group]]
                                   (if (map? by-group) (vals by-group) [::invalid]))
                                 groups))]
    (when-not (and shaped
                   (= #{:default :groups} (set (keys shaped)))
                   (contains? policies (:default shaped))
                   (map? groups)
                   (every? policies group-policies))
      (throw (ex-info "Unknown :oneof-policy"
                      {:error :hive-domain.proto/oneof-policy
                       :oneof-policy policy
                       :allowed policies})))
    shaped))

(defn unknown-targets
  "The per-group overrides of a normalized policy that name a type or a real
   oneof `oneofs-by-type` (`{type-id {group-key arms}}`) does not hold, in a
   deterministic order. Empty when every override has a target.

   A proto3 `optional` is not a group, so it is never a legal target."
  [{:keys [groups]} oneofs-by-type]
  (into []
        (mapcat
         (fn [[type-id by-group]]
           (if (contains? oneofs-by-type type-id)
             (keep (fn [group]
                     (when-not (contains? (get oneofs-by-type type-id) group)
                       {:kind :unknown-oneof :type type-id :group group}))
                   (sort (keys by-group)))
             [{:kind :unknown-type :type type-id}])))
        (sort-by key groups)))

(defn validate!
  "Throw when a per-group override has no target; return the policy otherwise."
  [policy oneofs-by-type]
  (let [unknown (unknown-targets policy oneofs-by-type)]
    (when (seq unknown)
      (throw (ex-info
              "Oneof policy targets a type or oneof the protos do not define"
              {:error :hive-domain.proto/unknown-oneof
               :unknown unknown})))
    policy))

(defn constraints
  "The Malli forms that hold one real oneof to `policy`, as plain data.

   Presence is KEY presence, the same reading the optional entries of the
   product view have: `[:map [arm :any]]` is an open map that requires the key.
   `:at-most-one` forbids every pair of arms together; `:exactly-one` adds that
   some arm is present. `:flatten` constrains nothing."
  [policy arms]
  (let [arms (vec arms)
        pairs (for [[position arm] (map-indexed vector arms)
                    other (subvec arms (inc position))]
                [:not [:map [arm :any] [other :any]]])]
    (case policy
      :flatten []
      :at-most-one (vec pairs)
      :exactly-one (conj (vec pairs)
                         (into [:or] (map (fn [arm] [:map [arm :any]])) arms)))))

(defn- selections
  "The arm sets one group may hold under `policy`, in declaration order: each
   arm alone, and for `:at-most-one` also none. Nil for `:flatten`, which
   leaves its arms as free optional keys."
  [policy arms]
  (case policy
    :flatten nil
    :at-most-one (conj (mapv vector arms) [])
    :exactly-one (mapv vector arms)))

(defn- required-entry
  "A map entry with its `:optional` property dropped."
  [entry]
  (let [props (when (= 3 (count entry)) (dissoc (second entry) :optional))]
    (if (seq props)
      [(first entry) props (peek entry)]
      [(first entry) (peek entry)])))

(defn- acceptance
  "The share of `base` samples that satisfy every held group, taking each
   optional key as present half the time: a group of `n` arms with `k` legal
   selections passes `k / 2^n` of them, and groups are independent."
  [group-selections held]
  (/ (double (reduce * (map count group-selections)))
     (Math/pow 2 (reduce + (map (comp count second) held)))))

(def sampling-floor
  "Below this acceptance a constrained message carries its sampling cases.

   A generator retries a rejected sample about a hundred times, so at 1/8 it
   gives up once in a million draws; at the 1/32 of five two-arm groups it gives
   up once in twenty-five, and at the 1/102 of one ten-arm group, more than one
   time in three."
  0.125)

(defn sampling-cases
  "Plain-data maps whose every sample satisfies the constraints: each is the
   `base` map with one legal arm set per constrained group made required and
   that group's other arms removed.

   Case `n` takes selection `n mod count` of every group, so there are as many
   cases as the widest group has selections, never their product, and every
   arm of every group still appears in some case. Unconstrained entries are
   kept as they are. Every case admits only maps `base` admits."
  [base group-selections]
  (let [[head entries] (split-with (complement vector?) base)
        constrained (into #{} (comp cat cat) group-selections)
        case-schema (fn [n]
                      (let [chosen (into #{}
                                         (mapcat #(nth % (mod n (count %))))
                                         group-selections)]
                        (into (vec head)
                              (keep (fn [entry]
                                      (cond
                                        (not (constrained (first entry))) entry
                                        (chosen (first entry)) (required-entry entry))))
                              entries)))]
    (mapv case-schema (range (apply max (map count group-selections))))))

(defn held
  "`[[policy arms] ...]` for the real oneofs of `type-id` a normalized policy
   holds to something, groups in key order and arms in declaration order. A
   `:flatten` group is left out: it constrains nothing."
  [{:keys [default groups]} type-id oneofs]
  (into []
        (keep (fn [[group arms]]
                (let [policy (get-in groups [type-id group] default)]
                  (when-not (= :flatten policy) [policy arms]))))
        (sort-by key oneofs)))

(defn constrain-held
  "`base` itself when `held` (see `held`) adds no constraint; otherwise
   `[:and base constraint ...]`, the groups taken in the order given.

   A generator samples a conjunction from its FIRST member and rejects what the
   rest refuses. When too few `base` samples would survive (`sampling-floor`),
   the first member is `[:or base case ...]` over `sampling-cases` instead. It
   admits exactly what `base` admits, so validation is unchanged, and all but
   one of its alternatives sample straight into the constraints. The cases are
   members rather than a `:gen/schema` property because Malli resolves that
   property without the schema's own registry, and a case names other types."
  [base held]
  (let [added (into [] (mapcat #(apply constraints %)) held)
        group-selections (mapv #(apply selections %) held)]
    (cond
      (empty? added) base
      (< (acceptance group-selections held) sampling-floor)
      (into [:and (into [:or base] (sampling-cases base group-selections))] added)
      :else (into [:and base] added))))

(defn constrain
  "`base` itself when no group of the type is constrained; otherwise
   `[:and base constraint ...]` (see `constrain-held`).

   Groups are taken in key order and arms in declaration order, so the output
   is deterministic. Each group is constrained on its own: independent groups
   never multiply into a product of cases."
  [base policy type-id oneofs]
  (constrain-held base (held policy type-id oneofs)))
