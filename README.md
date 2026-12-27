<img src="doc/art/domain-banner.png" width="100%" alt="A round shell of honeycomb cells. Inside it everything is in order, around a glowing figure of eight. Outside is noise. A dark shard is stopped at the shell, and the cells around it glow with heat.">

# hive-domain

[![Clojars Project](https://img.shields.io/clojars/v/io.github.hive-agi/hive-domain.svg)](https://clojars.org/io.github.hive-agi/hive-domain)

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
option, hive-domain assumes only that the service goes on.) A liveness law is only ever
`model-checked`, never `proven`. If you promise too much, `prove` fails.
"Every open order ends" is false, because nobody has to pay:

<!-- prove: the false promise -->
```text
FAILED order: failures {:tlc-violation 1}
```

## In real projects

- **sisf-sync** (private) is a Go service that keeps an old and a new system in step. Its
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
io.github.hive-agi/hive-domain {:mvn/version "0.5.3"}
```

## Limits

- **A proof is about the rules**, not about the code around them. The generators are not
  proven either. That is why their code must agree with the model on every case.
- **A machine is finite.** Every number needs a smallest and a largest value.
- **The prover knows a small language**: whole numbers with `+` and `-`, comparisons, and, or,
  not, if, min, max, and enums. A law that multiplies two fields is never `proven`.
- **The generated code has its own types.** You copy the values from the messages of `protoc`.

The [tutorial](doc/tutorial.md#limits) has the full list.

## Where to read on

- [Tutorial](doc/tutorial.md): the same in Clojure, without a `.proto` file.
- [Examples](examples/README.md), the small ones first.
- [Reference](doc/reference.md): every option and task, with the
  [options of the `.proto` file](doc/reference.md#behaviour-options-one-proto-one-machine).
- The generated code: [Go](doc/go-emitter.md), and [the other languages](doc/core-emitters.md).
- [Changelog](CHANGELOG.md). The library is young: versions before 1.0 can break callers.

## Licence

MIT + No Capture License 1.1 ([`LICENSE`](LICENSE)), as one licence. The source is available;
it is not an OSI open source licence. Commercial use is free. The licence excludes the parties
its section 2(a) describes. It is not compatible with the GPL or the AGPL.
`proto/buf/validate/validate.proto` is from protovalidate and keeps its Apache-2.0 licence.
