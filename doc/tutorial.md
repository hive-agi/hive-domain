# hive-domain from Clojure

In Clojure you can write a spec by hand, without a `.proto` file. This page starts
with a function and one law, and ends with a proof. For the way from a `.proto` file,
see the [README](../README.md).

The outputs on this page come from runs. A test compares them with the examples.

Think of a domain as a closed space in which its rules always hold. When you check
it, what breaks a rule is shown to you as a counterexample. This happens while you
develop. By itself, the library does not watch your running program.

Here is a small domain. A hall sells seats. The law says that no seat gets lost:

<!-- source: examples/hive_domain/examples/first_domain.cljc -->
```clojure
(def spec
  "The domain, as plain data."
  {:domain/id :tickets/v1
   :types
   {:tickets/request [:map {:closed true}
                      [:free [:int {:min 0 :max 5}]]
                      [:wanted [:int {:min 1 :max 5}]]]
    :tickets/answer  [:map {:closed true}
                      [:free [:int {:min 0 :max 5}]]
                      [:sold [:int {:min 0 :max 5}]]]}
   :operations
   {:tickets/sell {:input  :tickets/request
                   :output :tickets/answer
                   :law    :tickets/seats-add-up}}
   :laws
   {:tickets/seats-add-up
    {:assert [:= [:+ [:get [:var :output] :free]
                     [:get [:var :output] :sold]]
                 [:get [:var :input] :free]]}}})
```

This function sells seats that do not exist:

<!-- source: examples/hive_domain/examples/first_domain.cljc -->
```clojure
(defn careless-sell
  "Sell what is asked for, and do not look at what is free."
  [{:keys [free wanted]}]
  {:free (max 0 (- free wanted)) :sold wanted})
```

Its answers have the right shape, so a schema alone does not find the mistake.
The law does. The example tries every request and prints the first one that breaks
the law:

<!-- output: hive-domain.examples.first-domain -->
```text
sell: 30 requests, 0 break the law
careless-sell: 30 requests, 15 break the law
  request: {:free 0, :wanted 1}
  answer:  {:free 0, :sold 1}
  right shape? true
```

The whole file is
[first_domain.cljc](../examples/hive_domain/examples/first_domain.cljc). To run it,
clone the repository, and in its root:

```bash
clojure -M:dev -m hive-domain.examples.first-domain
```

## Your first domain in five minutes

Make an empty directory `shop` with two files. The first is `deps.edn`:

```clojure
{:paths ["src"]
 :deps {io.github.hive-agi/hive-domain {:mvn/version "0.6.0"}}}
```

The second file is `src/coupon.clj`:

<!-- program: coupon -->
```clojure
(ns coupon
  (:require [hive-domain.core :as domain]
            [hive-domain.values :as values]))

(def spec
  {:domain/id :shop/v1
   :types
   {:shop/basket [:map {:closed true}
                  [:price [:int {:min 0 :max 20}]]
                  [:coupon [:int {:min 0 :max 10}]]]
    :shop/bill   [:map {:closed true}
                  [:to-pay :int]]}
   :operations
   {:shop/use-coupon {:input :shop/basket
                      :output :shop/bill
                      :law :shop/fair-bill}}
   :laws
   {:shop/fair-bill
    {:assert [:and
              [:>= [:get [:var :output] :to-pay] 0]
              [:<= [:get [:var :output] :to-pay] [:get [:var :input] :price]]]}}})

(defn use-coupon [{:keys [price coupon]}]
  {:to-pay (- price coupon)})

(defn -main [& _]
  (let [law-holds? (domain/relation-predicate spec :shop/fair-bill)
        baskets    (values/values (get-in spec [:types :shop/basket]))
        broken     (remove #(law-holds? % (use-coupon %)) baskets)]
    (println (count baskets) "baskets," (count broken) "break the law")
    (when-let [basket (first broken)]
      (println "first:" basket "->" (use-coupon basket)))))
```

Run it in the directory `shop`:

```bash
clojure -M -m coupon
```

<!-- output of: coupon -->
```text
231 baskets, 55 break the law
first: {:price 0, :coupon 1} -> {:to-pay -1}
```

The coupon is worth more than the basket, and the shop pays the customer. Write
`(max 0 (- price coupon))` instead, and it prints `231 baskets, 0 break the law`.

What you just used:

- **`:types`** are [Malli](https://github.com/metosin/malli) schemas. Every type has
  a name.
- **`:operations`** name the input, the output and the law. The function itself is
  yours.
- **`:laws`** are data too. `[:get [:var :input] :price]` reads the field `:price`
  of the input.
- `values/values` lists every value of a schema, if there are at most 10000.
- `domain/relation-predicate` turns a law into a function of an input and an output.

## From a test to a proof

The coupon program tried 231 baskets. The `prove` task looks for a proof instead.
It does not read your functions, so it finds nothing for the law `fair-bill`, which
is about the answer of a function. It can prove a rule of a **state machine**,
because the whole machine is in the spec.

So write the till of the shop as a state machine. The customer has to pay 7 and has
one coupon, worth 10. This is all of it. Save it as `src/till.cljc`, in the same
project:

<!-- prove: the till -->
```clojure
(ns till)

(def spec
  {:domain/id :till/v1
   :types
   {:till/state   [:map {:closed true}
                   [:to-pay [:int {:min -20 :max 20}]]
                   [:coupons [:int {:min 0 :max 1}]]]
    :till/nothing [:map {:closed true}]}
   :laws
   {:till/never-below-zero
    {:kind   :invariant
     :params {:state :till/state}
     :assert [:>= [:get [:var :state] :to-pay] 0]}}
   :machines
   {:till/till
    {:state      :till/state
     :initial    {:to-pay 7 :coupons 1}
     :invariants [:till/never-below-zero]
     :terminal   [:= [:get [:var :state] :coupons] 0]
     :transitions
     {:till/use-coupon
      {:id           :till/use-coupon
       :state        :till/state
       :input        :till/nothing
       :input-domain [{}]
       :guard        [:> [:get [:var :state] :coupons] 0]
       :updates      {:to-pay  [:max 0 [:- [:get [:var :state] :to-pay] 10]]
                      :coupons [:- [:get [:var :state] :coupons] 1]}}}}}})
```

- `:state` is the type of a state, and `:initial` is the first state.
- `:invariants` are the laws that must hold in every state. The type allows numbers
  below zero, so that the law has something to forbid.
- `:terminal` says where the machine may stop.
- `:transitions` are the steps. `:guard` says when a step may happen, and `:updates`
  says what it changes. `:input` is what a step gets from outside. This one gets
  nothing.

`prove` finds the spec through a file `domain-gen.edn` in the project directory. It
names the namespace and the directory of the source. `prove` reads the source as
data, and the file name must end in `.cljc`:

<!-- prove: domain-gen.edn -->
```clojure
{:namespace till :output-dir "src"}
```

The prover and the model checker are separate libraries. Add them to `deps.edn` as
an alias, so that only `prove` loads them:

<!-- prove: the deps.edn -->
```clojure
{:paths ["src"]
 :deps {io.github.hive-agi/hive-domain {:mvn/version "0.6.0"}}
 :aliases
 {:prove
  {:extra-paths ["classes"]
   :extra-deps {io.github.hive-agi/hive-ansatz {:mvn/version "0.1.9"}
                org.replikativ/ansatz          {:mvn/version "0.2.748"}
                io.github.hive-agi/recife      {:mvn/version "0.23.1"}
                io.github.hive-agi/hive-recife {:mvn/version "0.2.7"
                                                :exclusions [pfeodrippe/recife]}
                io.github.hive-agi/tla-edn     {:mvn/version "0.33.0"}}
   :main-opts ["-m" "hive-domain.workspace" "prove"]}}}
```

The model checker writes into `classes`, so make that directory first:

```bash
mkdir -p classes
clojure -J-Xmx3g -M:prove
```

After some technical lines it ends with:

<!-- prove: the end of the till run -->
```text
── shop                     /home/you/shop/src/shop.evidence.edn  {:proven 2}
OK 1 module(s) verified
```

The 2 is one law, counted for itself and for its machine. It has two kinds of evidence:
the model checker visited every state, and the prover found a proof. The file that the
line names holds both.

Now make the old mistake again: write `[:- [:get [:var :state] :to-pay] 10]` without
the `:max`. `prove` ends with exit code 1 and this line, and the file holds the way to
the broken state `{:to-pay -3, :coupons 0}`:

<!-- prove: the end of the broken till run -->
```text
FAILED shop: failures {:kernel-refused 1, :not-inductive 1, :tlc-violation 1}
```

### `OK` does not mean that everything is proven

`prove` says `OK` when it found no broken law and at least one law has evidence. Other
laws may still be without a proof. To see it, take the right till again and add a second
rule: when the coupon is used, nothing is left to pay. Add its name to `:invariants`
too:

<!-- prove: the second rule -->
```clojure
    :till/coupon-pays-all
    {:kind   :invariant
     :params {:state :till/state}
     :assert [:implies [:= [:get [:var :state] :coupons] 0]
                       [:= [:get [:var :state] :to-pay] 0]]}
```

The till can reach two states, and the rule holds in both, so the model checker accepts
it. A proof has to work for every state that the type and the invariants allow, also for
one the till never reaches. From `{:to-pay 20, :coupons 1}` the step leads to
`{:to-pay 10, :coupons 0}`, which breaks the rule. So there is no proof. The first rule
keeps its proof, because that proof does not need the second rule. `prove` says all this,
and its exit code is still 0:

<!-- prove: the end of the run with an open rule -->
```text
   2 failure(s): {:kernel-refused 1, :not-inductive 1}
   :till/till :till/coupon-pays-all open: 1 of 2 obligations not proven {[:rejected :kernel-refused] 1}
OK 1 module(s) verified; 1 of 2 machine invariants not proven
```

So read the `OK` line to its end. To make `prove` fail instead, write the evidence you
require into the law. With `:assurance :proven` in the second rule it ends with exit
code 1:

<!-- prove: the end of the run that requires a proof -->
```text
FAILED shop: below-assurance {:kernel-refused 1, :not-inductive 1}
BELOW ASSURANCE shop: {:law :till/coupon-pays-all} requires proven, reached model-checked
BELOW ASSURANCE shop: {:machine :till/till, :law :till/coupon-pays-all} requires proven, reached model-checked
```

`:assurance :model-checked` accepts that rule.

## A machine that may stop only where it says so

Here is a machine with more than one end, the life of an order: a draft is paid or
cancelled, and a paid order is shipped. `:terminal` names the states
where the machine may stop:

<!-- source: examples/hive_domain/examples/state_machine.cljc -->
```clojure
     :terminal [:in [:get [:var :state] :status] #{:shipped :cancelled}]
```

`domain/check` walks through the states the machine can reach, at most 10000 of them.
If you forget an end, it finds the state where the order is stuck, and refuses the
domain:

<!-- output: hive-domain.examples.state-machine -->
```text
both ends declared: valid
cancelled forgotten: refused
  dead end: {:status :cancelled}
no end declared: refused
  dead end: {:status :cancelled}
  dead end: {:status :shipped}
```

The whole file is
[state_machine.cljc](../examples/hive_domain/examples/state_machine.cljc).

## What you get from one spec

| From the spec | How |
|---|---|
| Validators, error explanations and JSON Schema for each type | `domain/compile-domain` |
| Errors in the spec: missing names, dead ends, steps that leave the state type | `domain/check` |
| Proofs and model checks, with a file that records them | the `prove` task |
| Types for Typed Clojure | the `typed` task |
| Protocols, records and checked wrappers for each service. Only for a spec that was read from `.proto` files | the `protocols`, `records` and `contracts` tasks |
| A TLA+ module for each state machine | the `tla` task |

hive-domain also **reads** `.proto` files and makes a spec from them (the `gen`
task, which needs `protoc`). It does not write `.proto` files, and it does not
write OpenAPI. Because a spec is plain data, both are short to write yourself. The
example [one_spec.clj](../examples/hive_domain/examples/one_spec.clj) does it. This is
a part of what it prints:

<!-- part of output: hive-domain.examples.one-spec -->
```proto
message SellRequest {
  int64 free = 1 [(buf.validate.field).int64 = {gte: 0, lte: 5}];
  int64 wanted = 2 [(buf.validate.field).int64 = {gte: 1, lte: 5}];
}

service Tickets {
  rpc Sell(SellRequest) returns (SellAnswer);
}
```

The tasks work on a directory with a file `domain-gen.edn`. The
[reference](reference.md#repository-tasks) explains each of them.

## What is proven, and what is only tested

The `prove` task looks for evidence for each law and writes it to a file. This is
what it finds for the example [box-office](../examples/box-office/README.md), where
five seats are sold one at a time:

<!-- prove: the summary -->
```text
seats-add-up: proven, 2 proofs checked by the kernel
sold-out-in-the-end: model-checked, holds in the model, 6 states visited
total-is-seats-times-price: unproven, no evidence
```

The words have an exact meaning:

- **proven**: there is a mathematical proof, and a small program, the kernel,
  checked it. The prover is [Ansatz](https://github.com/replikativ/ansatz).
- **model-checked**: a model checker (TLC, from the TLA+ tools) visited every state
  of the model, and the law held. This says nothing about larger numbers than those
  in the model.
- **tested**: your function ran on examples, and the law held each time. You record
  this yourself; `prove` does not run your code.
- **unproven**: there is no evidence. The law may still be true.

If a state machine breaks one of its laws, `prove` fails with exit code 1, and the
file keeps the way to the broken state. Here is the same example with a false law
added:

<!-- prove: the summary with the false law -->
```text
never-sold-out: failed, broken after 5 steps, in {:free 0, :sold 5}
seats-add-up: proven, 2 proofs checked by the kernel
sold-out-in-the-end: model-checked, holds in the model, 6 states visited
total-is-seats-times-price: unproven, no evidence
```

`seats-add-up` is still `proven`. The proof of one law may assume the other laws of
the machine, so it counts only when those are proven too. When one of them is not,
`prove` tries the others again without it. `seats-add-up` does not need the false law.
A law whose proof does need it is not `proven`.

## Limits

- **Proofs are about the spec, not about code you write by hand.** For your own
  functions, you test the laws, as on the first screen.
- **An open law does not fail `prove`.** `prove` says `OK` when a law is `unproven`, if
  at least one other law has evidence. Its last lines name each such law, with the
  reason. A false law of an operation also stays `unproven`, because `prove` does not
  look for its counterexample. If a state machine has invariants without a proof, the
  `OK` line counts them. See [above](#ok-does-not-mean-that-everything-is-proven) how to
  require more.
- **`check` is not `prove`.** `check` tries the laws of a state machine on every state
  the machine reaches, and names the first state that breaks one. It proves nothing,
  and it does not test a law of an operation: only that the fields the law reads exist.
- **The prover gets a small language**: whole numbers with `+`, `-`, comparisons,
  and, or, not, if, min and max, true and false, and the values of an enum. The prover
  gives no proof for a law that multiplies two fields, or for one that reads a
  `:double`. Such a law of an operation stays `unproven`.
- **A law that something happens in the end is `model-checked`**, unless you give it
  a `:variant`, a number that gets smaller until the law holds. Then it can be
  `proven`, and the evidence names the fairness that the proof assumes
  ([Liveness proofs](reference.md#liveness-proofs)).
- **`check` looks at 10000 states at most.** For a larger machine it answers `:status
  :incomplete` under `:undeclared-dead-ends`, and `:valid?` can be true although there
  is a dead end further on. A law of such a machine that no visited state breaks is
  `:law-not-decided`, and `:valid?` is false.
  `(domain/check spec {:exploration-limit 50000})` goes further.
- **State machines must be finite.** Give every number a smallest and a largest
  value. If the state type has more than 10000 values, you must list the states
  yourself (`:state-domain`). A proof for any number of entries is possible, but you
  write it by hand for one machine, as in
  [todo_n.cljc](../examples/hive_domain/examples/todo_n.cljc). `prove` does not do it.
  That the Clojure code of this example takes the steps of its proof is tested, not
  proven.
- `prove` needs more libraries and 3 GB of memory. The command is in the
  [box-office example](../examples/box-office/README.md#run-it).
