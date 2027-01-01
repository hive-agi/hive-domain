<img src="doc/art/domain-banner.png" width="100%" alt="A round shell of honeycomb cells. Inside it everything is in order, around a glowing figure of eight. Outside is noise. A dark shard is stopped at the shell, and the cells around it glow with heat.">

# hive-domain

<!-- hive-badges -->

[![Clojars Project](https://img.shields.io/clojars/v/io.github.hive-agi/hive-domain.svg)](https://clojars.org/io.github.hive-agi/hive-domain)
[![cljdoc](https://cljdoc.org/badge/io.github.hive-agi/hive-domain)](https://cljdoc.org/d/io.github.hive-agi/hive-domain/CURRENT)
[![release](https://github.com/hive-agi/hive-domain/actions/workflows/release.yml/badge.svg)](https://github.com/hive-agi/hive-domain/actions/workflows/release.yml)
[![License: MIT + No Capture License 1.1](https://img.shields.io/badge/License-MITNC--1.1-blue.svg)](https://github.com/the-shop/mitnc/blob/v1.1/LICENSE)

<!-- /hive-badges -->

A `.proto` file says which messages a service takes. It does not say when a call
is allowed, or what must always stay true. With hive-domain you write these rules
in the same file. hive-domain checks them, looks for proofs of them, and generates
the code that keeps them: **Go, TypeScript, JavaScript, Elm, Python and Clojure**.

```text
                 +-- protoc and its plugins -----------> messages, gRPC
  order.proto ---+
                 +-- hive-domain ---+-- check, prove --> mistakes, proofs
                                    +-- generate ------> the rules as code
```

hive-domain runs on the JVM. The generated code does not need it, and it does not
need any other library.

## One file in

Only the shop may ship an order, only while it is open, and only when it is paid in full.
`guard` says when a call is allowed, and `updates` says what it changes:

<!-- source: examples/order/proto/order/v1/order.proto -->
```proto
  rpc Ship(Caller) returns (Order) {
    option (hive.domain.v1.guard) =
      "[:and [:= [:get [:var :input] :role] :shop]"
      "      [:= [:get [:var :state] :status] :open]"
      "      [:= [:get [:var :state] :paid] [:get [:var :state] :total]]]";
    option (hive.domain.v1.updates) = "{:status :shipped}";
    option (hive.domain.v1.fairness) = "weak";
  }
```

The laws say what must hold, whatever calls arrive and in whatever order:

<!-- source: examples/order/proto/order/v1/order.proto -->
```proto
  // Safety: no order goes out before it is paid in full.
  option (hive.domain.v1.law) =
    "{:id :order/shipped-is-paid :kind :invariant :params {:state :order.v1/order}"
    " :assert [:implies [:= [:get [:var :state] :status] :shipped]"
    "                   [:= [:get [:var :state] :paid] [:get [:var :state] :total]]]}";
  option (hive.domain.v1.machine_invariants) = ":order/shipped-is-paid";

  // Liveness: an order that is paid in full goes out in the end.
  option (hive.domain.v1.law) =
    "{:id :order/paid-is-shipped :kind :leads-to :params {:state :order.v1/order}"
    " :when [:= [:get [:var :state] :paid] [:get [:var :state] :total]]"
    " :assert [:= [:get [:var :state] :status] :shipped]}";
  option (hive.domain.v1.machine_liveness) = ":order/paid-is-shipped";
```

This is the whole file: [order.proto](examples/order/proto/order/v1/order.proto).

## Code out

<!-- emit: the run -->
```text
Go: 552 cases, all agree with the model
TypeScript: 552 cases, all agree with the model
Elm: 552 cases, all agree with the model
Python: 552 cases, all agree with the model
Clojure: 552 cases, all agree with the model
```

A case is a state the order can reach, together with one input. Before a file is
written, its code runs on every case, with the tools of its own language. One wrong
answer, and the file is not written.

This is the guard of `Ship` in Go, and then in Python:

<!-- source: examples/order/generated/go/orders.go -->
```go
	if !((in.Role == OrderV1RoleShop) && (s.Status == OrderV1StatusOpen) && (s.Paid == s.Total)) {
		return RefusalUnnamed
	}
```

<!-- source: examples/order/generated/python/shop/order.py -->
```python
    if not ((input.role == Role.SHOP) and (state.status == Status.OPEN) and (state.paid == state.total)):
        return Refusal.UNNAMED
```

Each file holds the types with their limits, a function for each call, and the laws as
functions: see [examples/order/generated](examples/order/generated). The same spec also gives
JSON Schema, a TLA+ module, types for Typed Clojure, and the table of cases as data, for tests
in any other language.

## Correct by construction

You can write code first and look for its mistakes later. Or you can state the rules
first and derive the code from them, so that it is correct by construction (CbC).
hive-domain is the core of this second way:

1. **State** a rule once, next to the message it is about.
2. **Check** it. `gen` refuses a rule that it cannot read, a step that leaves its type,
   and a machine that can get stuck, and it names the state.
3. **Prove** it. `prove` looks for evidence for each law.
4. **Derive** the code of every language from the same rules.

For the order, `prove` finds this:

<!-- prove: the order -->
```text
cancelled-is-unpaid: proven, 25 proofs checked by the kernel
paid-is-shipped: model-checked, holds in the model, 23 states visited
shipped-is-paid: proven, 25 proofs checked by the kernel
```

`proven`: the kernel of [Ansatz](https://github.com/replikativ/ansatz), a small program,
checked a mathematical proof. `model-checked`: TLC, the model checker of TLA+, visited
every state. `prove` also looks for a condition that you could drop without breaking a law.
Take the law `cancelled-is-unpaid` away, and `prove` fails: nothing says any more why only
an unpaid order may be cancelled.

## Safety and liveness

A **safety** law says that something bad never happens. A **liveness** law says that
something good happens in the end. You want both: a service that never answers keeps every
safety law.

Liveness needs `fairness`: if `Ship` stays possible, it is done at some point. (Without the
option, hive-domain assumes only that the service goes on.) `prove` model-checks such a law.
In a spec written in Clojure it can also be `proven`, from a number that gets smaller with
every step ([Liveness proofs](doc/reference.md#liveness-proofs)). If you promise too much,
`prove` fails.
"Every open order ends" is false, because nobody has to pay:

<!-- prove: the false promise -->
```text
FAILED order: failures {:tlc-violation 1}
```

## In real projects

You can try an app that is built with hive-domain:
[todo-cbc.hive-mcp.com](https://todo-cbc.hive-mcp.com) is a small todo list, and its page
says what is proven and what is only tested.

- A Go service that is not public keeps an old and a new system in step. Its
  contracts are `.proto` files with rules. `protoc-gen-go` writes the messages, and
  hive-domain writes a table of cases for each state machine. The Go tests run handwritten
  code against 38 tables with about 197,000 cases. So you can keep your own code, and let
  the rules judge it.
- **[proved-todo](https://github.com/hive-agi/autonomous/tree/main/example/proved-todo)**
  (public) is a todo list for people and for AI agents. The page, the server and the tools
  of the agent share the types of one `.proto` file and the rules of one spec.

## protoc, and our fork of protoc-plugin

`protoc` and its plugins write the messages and the gRPC code. hive-domain writes the rules.
Both read the same file.

For Clojure, the plugin is `protoc-gen-clojure` from
[Protojure](https://github.com/protojure/protoc-plugin). Its last release, 2.1.2 from 2022,
refuses a proto3 file with `optional` fields. Our fork,
[hive-agi/protoc-plugin](https://github.com/hive-agi/protoc-plugin), reads them, and keeps
"not set" apart from zero. The task `protojure` runs the plugin, and
[`hive-domain.protojure`](doc/reference.md#ports-records-and-contracts-from-proto) translates
its messages into the types of the spec, so that a wrapper around your service can refuse a
bad request or a bad answer. The other languages do not need the fork.

## Compared with other tools

| Tool | Good at | hive-domain |
|---|---|---|
| [protovalidate](https://github.com/bufbuild/protovalidate) | Checks one message at run time, in many languages | Reads its limits for numbers and texts. Adds rules between a state, a call and the next state |
| [TypeSpec](https://typespec.io/) | Describes an API, and writes OpenAPI, JSON Schema and Protobuf | Adds behaviour and laws. Writes no OpenAPI |
| [XState](https://stately.ai/docs/xstate) | Runs state machines in JavaScript and TypeScript, and finds paths for tests | Proves laws, and writes more languages. Runs nothing for you |
| [Quint](https://quint-lang.org/), TLA+ | Model checking of whole distributed systems | Says less, but also writes the code |
| [Dafny](https://dafny.org/) | Proves whole programs, with loops and data structures | Proves only the rules. Your program stays in your language |
| [Event-B](https://event-b.org/) | Correct by construction in many steps, from an abstract model down | One step, from the rules to the code. Starts from a `.proto` file |

## Run it

You need Java 21 or later, the [Clojure CLI](https://clojure.org/guides/install_clojure),
`protoc`, and the tools of each language you write. In a clone of this repository:

```bash
# from the .proto file to the spec
clojure -M:dev -m hive-domain.workspace gen order

# from the spec to the code
clojure -M:dev:emit-js:emit-elm:emit-python -m hive-domain.examples.order

# evidence for the laws: downloads the prover and the model checker, needs 3 GB
mkdir -p classes
clojure -J-Xmx3g -M:dev:test-tla:test-kernel:recife-test -m hive-domain.workspace prove order
clojure -M:dev -m hive-domain.examples.evidence examples/order/src/order.evidence.edn
```

In your own project, take it from Clojars. The emitters for JavaScript, Elm and Python are
jars of their own (`hive-domain-emit-js`, `-elm`, `-python`):

```clojure
io.github.hive-agi/hive-domain {:mvn/version "0.6.0"}
```

## Let agents operate a domain

`hive-domain.autonomous` turns a DomainSpec into tools an AI agent can call,
through the [autonomous](https://github.com/hive-agi/autonomous) protocol. Add
the library to your application (hive-domain itself does not depend on it):

```clojure
io.github.hive-agi/autonomous {:mvn/version "0.3.7"}
```

```clojure
(require '[hive-domain.autonomous :as agentic])

(agentic/start! {:domain (todo/spec)})
```

That is the whole integration. Nothing about a tool is written twice:

| the domain declares | the agent gets |
|---|---|
| a transition | a tool. The guard decides; a refusal names the conjuncts of the guard that do not hold, those that have no value in the current state, and the transitions that are enabled now. |
| a machine | a read-only tool `<machine>-state` answering the state and the enabled transitions, and an evidence resource answering what is established about each transition |
| an operation whose methods all name a `:handler`, and that no machine names in `:commands` | a tool. Its input is the signature, dispatch is the declared one, and the result is checked against the output type and the `:relation` law. |

An operation without a handler, and a machine without declared transitions,
offer nothing. No guard of a machine applies to an operation tool: it runs its
handler whenever it is called. So an operation that a machine commands is
offered only when you name it in `:operations`, which then lists all the
operations you offer. When a domain has nothing else to offer, `start!` succeeds
and answers `:tools []`.

One object argument is the tool's input as it is; any other argument travels as
`:input`, several as `:arg0`, `:arg1`..., the names laws read them by.

The state belongs to the application. Pass the atom that holds it, or a path
inside a larger one; without either, `start!` makes an atom at the initial
state and answers it under `:state`:

```clojure
(def db (atom {:user "ada" :lists {:main {:status :empty}}}))

(def started
  (agentic/start!
   {:domain      (todo/spec)
    :state       {:todo/list (agentic/atom-store db [:lists :main])}
    :transitions [:todo/add :todo/finish]          ; offer only these
    :tools       {:todo/add {:description "Add an item to the list."}}
    :reason      (fn [id state input]               ; your own refusal names
                   (when (= id :todo/finish) :todo/not-open))
    :bundle      #(evidence/read "todo.evidence.edn")
    :bridge      {:url "wss://bridge.example/autonomous/ws"
                  :token (System/getenv "AUTONOMOUS_TOKEN")}}))

(agentic/stop! started)
```

A transition is applied with compare-and-set, so two agents cannot both take a
step only one of them may take. For state that is not in an atom, pass a map of
`:read` and `:transact!` (`hive-domain.autonomous.machine/Store`).

When an option, the domain, a handler or the bridge is wrong, `start!` throws and
agents are offered what they were before. Starting a domain again replaces
everything its earlier start offers, so a transition the new options leave out
is gone; what both offer is replaced where it stands, and no agent misses it.

Stop the earlier start first. If you do not, its bridge stays open, and the
agents on it reach the new tools. A start without `:state` begins with a new
state, so what was used up can be used again. Pass the old state to go on with it:

```clojure
(def spec (todo/spec))
(def first-start (agentic/start! {:domain spec}))

(agentic/stop! first-start)
(def second-start (agentic/start! {:domain spec :state (:state first-start)}))
```

Between these two calls agents have no tools. If that gap matters, start with the
old `:state` first and stop the earlier start right after: that closes its bridge
and leaves the new tools.

The name, description and version that agents read about the application are not
renewed by a restart, unless you pass `:app`.

A tool or resource that something else registered is never replaced: `start!`
refuses its id, name or URI. `stop!` does not take it either, also when it has the
id, the name or the URI of one that the start offered before. When you register a
tool under the id of one of the start and another name, agents have both: `stop!`
takes the one of the start and leaves yours.

`start!` knows its own tools by their metadata. When a surface decorator of the
host drops the metadata of a tool, a second `start!` refuses it as already
registered: call `stop!` first. That one also knows them by a key of hive-domain in
the tool or the resource. When a decorator drops both, `stop!` leaves it in place:
take it back with `autonomous.core/unreg-tool` or `unreg-resource`.

The state only ever becomes one the machine declares. What a handler throws
reaches the agent with its message and `ex-data`, so keep secrets out of both.

Every transition is offered unless `:transitions` says otherwise, also one called
`approve`: leave out what an agent must not do for itself. A guard on an input is
no identity check, because the agent writes the input. For the same reason `start!`
refuses a transition or an operation whose input declares a field `:actor` or
`:machine/actor`. An operation whose input is an open map still receives any field
the agent adds, so declare the map `{:closed true}`. The same holds for a
`:map-of`, and for a map with a `:malli.core/default` entry. `start!` also refuses
`:read-only? true` in `:tools` for a transition, because a transition writes. It
does not check `:annotations`: a `:readOnlyHint` you set there is what agents read.

A field labelled `:secret` in the domain is shown to agents like any other, by the
state tool and in the answers and refusals of transitions. Hide it with
`redact-output` and `redact-refusal` of the autonomous library, before you start:

```clojure
(require '[autonomous.core :as autonomous]
         '[autonomous.decorator :as decorator])

(autonomous/decorate!
 (decorator/each-tool
  (comp (decorator/redact-output [[:state :pin] [:before :pin] [:after :pin]])
        (decorator/redact-refusal [[:before :pin] [:after :pin]]))))
```

Evidence is never invented: a missing bundle reads `:missing`, and a bundle that
is stale, or claims what its own data or the domain contradicts, reads `:stale`
with no assurance. No certificate is checked again when an agent reads it; run
`evidence/verify` where you make the bundle.

A host that mounts a surface itself, such as a Ring middleware, derives it with
source kind `:hive-domain/source` or `agentic/surface`.

## Limits

- **A proof is about the rules**, not about the code around them. The generators are not
  proven either. That is why their code must agree with the model on every case.
- **A machine is finite.** Every number needs a smallest and a largest value.
- **The prover knows a small language**: whole numbers with `+` and `-`, comparisons, and, or,
  not, if, min, max, true and false, and enums. A law that multiplies two fields is never
  `proven`.
- **The generated code has its own types.** You copy the values from the messages of `protoc`.

The [tutorial](doc/tutorial.md#limits) has the full list.

## Where to read on

- [Tutorial](doc/tutorial.md): the same in Clojure, without a `.proto` file.
- [Small helps](doc/first-use.md) for the first domain: which input breaks a law, a spec
  in a file of your choice, and the names of a field in Clojure and in JSON.
- [Examples](examples/README.md), the small ones first.
- [Reference](doc/reference.md): every option and task, with the
  [options of the `.proto` file](doc/reference.md#behaviour-options-one-proto-one-machine).
- The generated code: [Go](doc/go-emitter.md), and [the other languages](doc/core-emitters.md).
- [Changelog](CHANGELOG.md). The library is young: versions before 1.0 can break callers.
  If you used 0.5.3, read [which answers to ask for again](doc/from-0.5.3.md).

## Licence

MIT + No Capture License 1.1 ([`LICENSE`](LICENSE)), as one licence. The source is available;
it is not an OSI open source licence. Commercial use is free. The licence excludes the parties
its section 2(a) describes. It is not compatible with the GPL or the AGPL.
Two files in this repository contain work of other people, under the Apache License 2.0:
see [THIRD-PARTY-NOTICES.md](THIRD-PARTY-NOTICES.md).
