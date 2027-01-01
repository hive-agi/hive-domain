# hive-domain reference

This is the long text: every rule, every option, every limit. If hive-domain is
new to you, start with the [README](../README.md) and the
[examples](../examples/README.md).

`hive-domain` is the CLJC compiler layer for spec-first application development.
One portable domain value uses Malli as its shape kernel and adds operations,
laws, state machines, and wire metadata. The compiler derives a coherent cascade:

```text
DomainSpec
  ├─ Malli runtime schemas, validators, coercers, JSON Schema
  ├─ Typed Clojure aliases and function types
  ├─ hive-schemas / hive-test contract plans
  ├─ Ansatz proof obligations
  ├─ hive-test.stateful / Recife model plans
  └─ Proto wire facts, carried as data (no OpenAPI or .proto writer)
```

hive-domain deliberately distinguishes generated obligations from discharged
proofs. A structural schema cannot invent business semantics: laws, transitions,
and invariants remain explicit portable data.

## Core emitters: one machine, many languages

`hive-domain.emit.web/emit!` writes one compiled machine as a file of another
language, with the same guards, updates, refusals and invariants, after running
the text against every exported case of the model. `:cljc` is in this library;
JavaScript with TypeScript, Elm and Python are jars of their own under `modules/`.
How they work together, and how to add a language:
[core-emitters.md](core-emitters.md). The Go emitter: [go-emitter.md](go-emitter.md).

## Operations and multiple dispatch

An operation is a set of methods, each dispatching on the types of **all** its
arguments. Methods are tried in declaration order, so a method set is never
ambiguous and two methods may not share a signature.

```clojure
:operations
{:bazaar/settle
 {:doc "Settle an installment against one tender."
  :methods
  [{:signature [:bazaar/parcela :bazaar/cash]
    :output    :bazaar/parcela
    :handler   'bazaar/settle-cash
    :law       :bazaar/payment-conserved}
   {:signature [:bazaar/parcela :bazaar/credit]
    :output    :bazaar/parcela
    :handler   'bazaar/settle-credit}]}}
```

The single-method case stays flat, and its compiled artifact keeps the
`:input`/`:output`/`:handler` projection it has always had:

```clojure
:operations
{:bazaar/apply-payment
 {:input :bazaar/payment-command
  :output :bazaar/parcela
  :handler 'hive-domain.examples.bazaar/apply-payment
  :law :bazaar/payment-conserved}}
```

`normalize` lowers both forms to one closed IR — a `:methods` vector — and
`:input` may itself be a vector of argument types for a multi-argument operation
with a single implementation.

Each method derives its own contract plan, so one operation yields one
`hive-schemas.test/deftriad-from-schema` triad **per method**. A multi-argument
method's `:in` is a `:cat` arglist, which is what makes hive-schemas apply the
subject and hand the relation the argument vector; a single-argument method
keeps the bare type and the `(fn [input output])` relation.

Law expressions address arguments positionally as `[:var :arg0]`, `[:var :arg1]`,
…, with `[:var :input]` aliasing the first argument so single-argument laws stay
unchanged.

Malli models a `:function` as a set of distinct *arities*, so an operation whose
methods dispatch two same-arity signatures has no single function schema. The
compiler reports that (`:malli {:status :per-method :reason
:malli.core/duplicate-arities}`) rather than fabricate one — the per-method `:=>`
schemas always stand, and they are what the contract plans consume.

## Facets — the project picks its derivations

A DomainSpec never names what it should be compiled into; it stays portable
data. The **project** selects, either as a `compile-domain` option or as
`:facets` in its `domain-gen.edn`:

```clojure
(domain/compile-domain spec {:facets [:malli :wire]})
```

| facet | projects |
|---|---|
| `:malli` | schemas, JSON Schema, and the `validate`/`explain`/`coerce` runtime |
| `:typed-clojure` | types, `defalias` forms, `ann` forms |
| `:wire` | the wire descriptors carried from the type definitions |
| `:hive-schemas` | one triad plan per method, and the relation it consumes |
| `:sample` | marks a law as reachable by generative sampling |
| `:ansatz` | proof obligations lowered from laws |
| `:stateful` | hive-test command plans for a machine |
| `:recife` | Recife model drafts for a machine |
| `:dispatch` | a runtime dispatcher — first method whose signature accepts the arguments |

Naming none selects every facet except `:dispatch`, so nothing changes for a
project that never asks. An unselected facet is **skipped**, not computed and
filtered, and `:report :coverage` counts only the facets that ran.

A law keeps its own say through `:targets`: the effective set for a law is the
intersection of what it declares provable and what the project wants, so
widening a selection never grants a law a target it withheld.

A facet is a plain map of projection functions keyed by subject, so a project
can add its own without hive-domain knowing about it:

```clojure
(domain/compile-domain
 spec
 {:facets   [:malli :sql]
  :registry (assoc facet/defaults
                   :sql {:facet/id   :sql
                         :facet/type (fn [{id :type/id}] {:sql {:table (name id)}})})})
```

## Proofs

`hive-domain.proof` discharges the obligations the `:ansatz` facet lowered,
through a backend the consumer injects:

```clojure
(require '[hive-domain.proof :as proof])

(proof/prove! artifact {:prove  lower-and-run-the-prover
                        :verify kernel-recheck})
;; => artifact with :proofs, and :report :assurance recomputed
```

A certificate reaches `:proven` only when `:verify` returns **exactly `true`**.
Everything else is bucketed and stays an open obligation:

| outcome | meaning |
|---|---|
| `:proven` | the kernel re-checked the certificate |
| `:rejected` | `:kernel-verification-failed`, `:no-verifier`, or an unrecognized certificate |
| `:refuted` | the backend returned a counterexample |
| `:error` | the prover threw |
| `:unsupported` | never attempted: outside the lowerable subset, or the premise of the law never holds (`:vacuous-premise`, see "A premise that never holds") |

A backend that asserts a theorem its kernel will not confirm is rejected, not
believed. Generating an obligation never discharges it.

### What the lowered theorem states

A law in the linear integer fragment (`:+`, `:-`, `:*` by a literal, the
comparisons, `:and`, `:or`, `:not`, `:implies`) is lowered to a theorem that
reads like the law:

- Each path the law reads is one `Int` binder:
  `[:get [:var :state] :due]` is `state_due`.
- The bounds its schema places on a path (`[:int {:min 0 :max 500}]`,
  `nat-int?`, `pos-int?`) are leading antecedents, `(>= Int state_due 0)`.
  The law is claimed for the values the schemas admit and for no others.
- Every path must hold whole numbers, or the members of a `:boolean` or an `:enum`
  whose type the law knows from its `:params`. A law that reads anything else,
  such as a `:double`, an `:any` or a field that may be absent, is not sent to
  the prover: its obligation is `:unsupported`, with `:reason`
  `:outside-the-ansatz-subset` and `:path-not-an-integer` under `:refusal`, and it is
  never `:proven`.
- A relation law declares no `:params`: the methods that bind it type what it
  reads. `:input` and `:arg0` take the first signature type, `:argN` the nth,
  `:output` the output type; `:args`, the whole vector, has none and stays
  unbounded. A law bound to several methods is claimed for the values of each,
  so its obligation states the smallest interval holding every method's bound,
  and no bound on a path one method leaves unbounded. Each method's own
  `:ansatz` projection states the bounds of its signature alone. A relation
  law no method binds states no bound.
- Operators map one to one: `[:>= [:- due paid] 0]` is
  `(>= Int (- state_due state_paid) 0)`.
- An operator applied to numerals alone is computed: `[:+ 1 2]` is `3`.

The lowered `:binders` report the binder of each path and `:bounds` the
bounds that were stated. Property tests (`lower_ansatz_test`) check that
the theorem holds exactly when the law does, inside the bounds, and that a
relation law's theorem holds exactly when the law does for every value one
of its methods admits.

Since 0.3 the fragment also lowers `:if`, `:min`, `:max`, comparison chains
and `:in` over integer literals (see 0.3.0 in the [changelog](../CHANGELOG.md)).

Refused with a reason, never approximated: a product of two terms that each
read a path (`:nonlinear-product`), a non-integer literal
(`:non-integer-literal`), more than `hive-domain.expr/case-limit` conditional
terms in one atom (`:too-many-cases`), an operator outside the fragment.

Proofs need Ansatz 0.2.715 or later; 0.2.79 does not decide `Int` laws with
numerals. Measured through hive-ansatz
(`proof_ansatz_live_test`): every law of the fragment it states proves, and
no false one does.

### Machines and their laws

`core/check` (and so `compile-domain`) checks every machine against its own
types and refuses it with `{:subject [machine kind id ...] :reason ...}`
values from the closed set `hive-domain.check-machine/reasons`: a guard,
update, invariant or law reading a field its type lacks, operands of
different types, a non-boolean guard, an update writing an undeclared field
or a value its type cannot hold, an initial state outside its type, its
invariants or its domain, domain elements outside their types, a law listed
under `:invariants` or `:liveness` that is not of that kind, a transition that is enabled somewhere but
whose next state never lies in the state type, and an enabled step from a
reachable state whose next state leaves the finite state domain. The last
rule, and how to fix a machine it refuses, is written out in
`doc/domain-exits.md`.

`check` answers `{:valid? :errors :warnings :undeclared-dead-ends ...}`.
`:valid?` is true exactly when `:errors` is empty. The deadlock check is
always on and has no switch. A reachable state with no move where `:terminal`
does not hold is listed under `:undeclared-dead-ends <machine> :states`, and:

| Exploration of the machine | Undeclared dead end found | `:valid?` | Where it is named |
|---|---|---|---|
| exhaustive (`:status :explored`) | yes | false | `:errors`, `{:kind :undeclared-dead-end :subject [machine :dead-end] :states [...] :exhaustive? true}` |
| cut short by `:exploration-limit` (`:incomplete`) | yes | unchanged | `:warnings`, the same entry with `:exhaustive? false` |
| either | no, or every dead end satisfies `:terminal` | unchanged | nowhere |

A bounded exploration cannot speak for the states past its limit, so what it
finds is a warning that says the exploration was not exhaustive; `:exploration`
is then `:partial`. `compile-domain` and `validate!` refuse what `check`
refuses, except a broken invariant (below); `compile-unchecked` still lowers such a machine for tools that study
it. The stateful invariant `:hive-domain/no-undeclared-dead-end` and the
recife deadlock check refuse it as well.

Which layer catches which defect class:

| Defect class | `check` | evaluator / stateful | Ansatz kernel | TLC (recife, TLA+) |
|---|---|---|---|---|
| structure, references, types, wire, flow | `:errors` | | | |
| guard, update or law outside its type; a law premise narrower than its guard | `:errors` (`check-machine`) | | | |
| a list where a vector belongs, in a state, an input or a written value | `:errors`, `:list-not-vector` | | | |
| a Float where a Double belongs, in the same places | `:errors`, `:float-not-double` | | | |
| a law premise that is false by its form | `:errors`, `:premise-never-holds` | | | |
| a law premise that holds at no value | `:vacuous-premises`, `:valid?` stays true | | not attempted, `:vacuous-premise` | not counted as evidence |
| an enabled step from a reachable state that leaves the state domain | `:errors` | | | `StaysInDomain` |
| undeclared dead end, exhaustive exploration | `:errors` | `:hive-domain/no-undeclared-dead-end` | | deadlock |
| undeclared dead end, exploration cut short | `:warnings` | `:hive-domain/no-undeclared-dead-end` | | deadlock |
| an invariant a reachable state breaks while every step stays in the domain | `:errors`, `:reachable-violates-invariant` | reachable state breaks it | inductive obligation refuted | invariant violation |
| a step law that a step from a reachable state breaks | `:errors`, `:step-violates-law` | | obligation refuted | |
| a law of a machine that no visited state breaks, exploration cut short | `:errors`, `:law-not-decided` | | | |
| a law of an operation that reads a field its types do not have | `:errors`, `:unknown-field` | | | |

A law that the machine expects to break (`:expect`) is left to the model check.
`compile-domain` and `validate!` let one error of `check` pass, and only that one:
`:reachable-violates-invariant`, so that `prove` can write the counterexample.
`compile-domain` names it under `[:report :broken-invariants]`, `transpile!`
answers it under `:broken-invariants`, and `validate!` puts it into the metadata
of its answer.

The todo twins, measured on `check`: `:over-limit` is refused as
`:reachable-violates-invariant`, and is caught by the evaluator, the kernel and
TLC too; `:id-reuse`, `:resurrect` and `:narrow-type` are refused by `check` as
`:enabled-transition-leaves-finite-state-domain`, and their invariant
breaches are measured on the lowering alone (`compile-unchecked`).

A machine that still carries
`:terminates?` is refused: `:valid?` is false and the error has
`:kind :terminates-removed`.

The checks that enumerate states run per transition and per checked law,
over the transition's own `:state-domain` or else the machine's finite
domain. One that has neither is not run, and says so: `check` reports
`:machines <id> :bounded-checks {:status :skipped :reason <derivation
refusal> :skipped [{:check <id> :subject [...]} ...]}`, and `compile-domain`
carries the same map under `:report :machine-checks`. When they ran, the
report names them: `{:status :ran :ran [<row id> ...]}`, built from the
bounded rows that executed (a unit ran, or the row had none), never from the
rows present in the table; units that did not run sit beside it under
`:skipped`. A check table whose bounded rows never executed reports
`{:status :none-ran :ran []}`.

The check table (`:machine-checks`, default `hive-domain.check-machine/checks`)
is data with a closed shape, `hive-domain.check-machine/CheckRow`: a
`:static` or `:values` row is `{:id :stage :violations}`, a `:steps` row is
`{:id :stage :units :check}`. A table outside it (an unknown or missing
`:stage`, a missing or extra key) is refused before any row runs with
`:hive-domain/invalid-check-table`, naming the row's `:check` id and the bad
`:key`. A row that throws an `Exception` is rethrown as
`:hive-domain/check-threw`; a row that throws an `Error` is rethrown raw.
The options of `check` are a closed map: `:exploration-limit` must be a
positive integer, `:strict?` a boolean, and an unknown key or an option
outside its shape is refused with `:hive-domain/invalid-check-options`
naming the `:key`.

Strict mode, `(check spec {:strict? true})`, adds the row
`hive-domain.check-machine/next-in-state-type` to the table
(`check-machine/strict`, or the ready table `check-machine/strict-checks`):
every enabled step from a reachable state, or from a state that keeps every
invariant, must land in the machine's state type. Without it
`hive-domain.transition/step` disables such a step silently, so the effective
guard is stronger than the declared one, and `check` only counts the pairs
under `:machines <id> :implicitly-disabled`. In strict mode the first such
step of each transition is refused as `:next-state-outside-type`, naming the
`:transition`, `:state`, `:input`, the offending `:next`, whether the state
is `:reachable?`, and the type's `:errors`. Every example passes strict mode;
the double post of `caixa/defective-spec` is refused by it on both applies.

A valid domain's answer carries `:exploration`: `{:status :complete}` when
every machine with transitions was explored to the end, otherwise
`{:status :partial}` with `:incomplete` (the machines `:exploration-limit`
cut short) and/or `:not-explored` (machines with transitions whose state
domain could not be explored). A partial check is not a full pass: its
`:undeclared-dead-ends` are not the whole answer. A machine without
transitions has nothing to explore and does not make the check partial.

A step whose next state leaves the state type is disabled
(`hive-domain.transition/step`), so the guard that takes effect can be
stronger than the declared one. When the state such a step starts from is
reachable from `:initial` through steps that stay in the domain, `check`
refuses the machine with `:enabled-transition-leaves-finite-state-domain`
and the witness `:state`, `:input` and `:next`: it is the step the TLA+
`StaysInDomain` invariant and the recife `hive-domain-stays-in-domain`
invariant report. From an unreachable state it stays data: `check` counts
such pairs, per transition, under `:machines <id> :implicitly-disabled`,
and `hive-domain.transition/domain-exits` lists the exits from every
declared state. `compile-domain` is `validate!` followed by
`compile-unchecked`; the second alone lowers a machine `check` refuses, for
tools that study twins, mutants and counterexample fixtures.

A `:relation` law that states a step property carries `:checked-on
{:transition t :input i}` (`:input` optional). Only a law with
`:checked-on` is checked against a guard: its `:when` must hold at every
(state, input) pair of the domain, among the states satisfying the
machine invariants, where the transition's guard holds, else it is refused
with `:law-premise-narrower-than-guard` and a witness pair. A premise
narrower than the guard would let `:proven` cover fewer steps than the
transition takes, so a condition belongs in the claim (`:assert [:implies
condition claim]`), where the reader sees it, never in `:when`. Whether a
premise can hold at all is judged for every law, not only for these: see "A
premise that never holds" below.

A `:checked-on` law must also have a value at every step the machine takes from
a reachable state. One that compares a field that is nil there, optional or
`[:maybe ...]`, has none, and neither has one that divides by zero. It is refused
with `:law-not-evaluable`, the step and the `:nil-paths` it reads there (empty for
a division by zero). This is on the JVM: in ClojureScript a comparison with nil has
a value. When some transition has no finite states, only the `:when` of the law is
asked, and `check` names the law under `:skipped` with the check `:law-premises`.

Say what holds without the field:

- `[:implies [:not= field nil] claim]` allows the step without the field.
- `[:and [:not= field nil] claim]` forbids it. Use this one when the guard already
  rules out the absent field: with `:implies` the mutant without that conjunct of
  the guard breaks no law and is reported as unjustified.

Write the test for nil first: the operands are read in order.

```clojure
:caixa/applied-is-final-1.replay-r1.1
{:kind :relation :params {:state :caixa/state}
 :checked-on {:transition :caixa/replay-r1 :input {:amount 1}}
 :when [:and invariants... [:>= [:get [:var :state] :applied-1] 1]] ; covers the guard
 :assert [:implies [:>= [:get [:var :state] :applied-1] 1] same-applied-and-total]
 :targets #{:ansatz}}
```

In a proto, a `method_law` option on the RPC states the same law; its
`:checked-on` transition is the method's own:

```proto
rpc ReplayR1(Movement) returns (State) {
  option (hive.domain.v1.guard)      = "[:>= [:get [:var :state] :applied-1] 1]";
  option (hive.domain.v1.updates)    = "{}";
  option (hive.domain.v1.method_law) = "{:id :caixa/replay-stays :kind :relation :params {:state :caixa/state} :when [:>= [:get [:var :state] :applied-1] 1] :assert [:= [:get [:var :state] :applied-1] 1]}";
}
```

#### The names of a law's parameters

The parameter of an invariant or a liveness law stands for the state of the
machine, and may have any name: `:params {:s :door/state}` and
`:params {:state :door/state}` mean the same. Its type must be the state type of
the machine; a `:state` of another type is refused with
`:law-param-type-differs`. Two parameters for the one state are refused with
`:law-parameter-ambiguous`.

A law `:checked-on` a transition can read two values, the state and the input.
When their types differ, each may have one parameter of any name. When both have
one type, call them `:state` and `:input`; another name is
`:law-parameter-ambiguous`. The `:state` type of that transition must be the one
of its machine (`:transition-state-differs`).

#### A premise that never holds

A law with a `:when` is claimed only where the `:when` holds. If it holds
nowhere, the law forbids nothing, and a proof of it says nothing. So `check`
judges the `:when` of every law, of every kind, with or without `:checked-on`:

| The premise | What `check` answers | Evidence for the law |
|---|---|---|
| is false by its form: `nil`, `false`, `[:literal nil]` or `[:literal false]` | an `:errors` entry `{:kind :law :subject [:law id :when] :reason :premise-never-holds}`; `:valid?` is false | none, the spec is refused |
| was evaluated at every value it can read and held at none, such as `[:and p [:not p]]` | the law id under `:vacuous-premises`; `:valid?` stays true | none: its proof obligation is `:unsupported` with the refusal `:vacuous-premise`, and a test or a model check of it is not counted, so it stays `:unproven` |
| was not seen to hold, and not every value could be tried | the law id and the reason under `:unknown-premises`; `:valid?` stays true | kept |

`:vacuous-premises` and `:unknown-premises` are in the answer only when they
name a law. Each unknown premise is also an entry of `:warnings`, with the reason
`:unknown-premise`; a vacuous one is not, so read `:vacuous-premises` yourself.

An evidence bundle carries both lists, each law with its `:reason`, and carries
them when they are empty too. A law in a list does not change the verdict:
`evidence/run-verdict-report` answers it beside the lists, and `evidence/verify`
puts the lists beside its own answer. A bundle without them,
written before they existed or made from an artifact without a compile `:report`,
answers `:not-judged` for each. Given the spec, the lists are computed from it,
and a recorded list that differs makes the bundle `:unsupported`. Without the
spec they are believed as recorded.

- The values are those of every use of the law: the states a machine that keeps
  it can be in (its `:state-domain`, that of every transition, and `:initial`),
  the states and inputs of the transition it is `:checked-on`, or the arguments
  and the result of the method that names it. A law nothing uses is read at the
  values of its own `:params`.
- The reasons under `:unknown-premises`: a type without a finite enumeration
  (the refusal of `hive-domain.values`, such as `:unbounded-integer`), a
  variable without a type (`:untyped-variable`), a value at which the premise
  raises (`:evaluation-raised`), or `:budget`. Each distinct premise has
  100000 evaluations of its own, so another law never changes the answer.
  Premises that read the same over the same values are evaluated once.
- `:machines <id> :vacuous-premises` names the laws that prove nothing on that
  one machine. A law can be there and still hold somewhere else. Such a law gets
  no `:tested` and no `:model-checked` on that machine.

To repair it, write the premise you meant, or remove the `:when` to claim the
law everywhere.

### Proof-stamped forms (JVM)

`hive-domain.machine/defmachine` takes `{:domain <literal DomainSpec>
:machine <qualified machine id>}`. For a record named `Counter` this emits
`CounterTransitions`, `Counter`, and `initial-Counter`. Each local transition
id names a two-argument protocol function, e.g. `(advance (initial-Counter)
1)`. It returns the next state **map**, or `nil` if disabled or out of domain;
pass that map to `->Counter` to continue. The record keeps the state map intact
and calls `hive-domain.transition/step` with the same Exprs and finite domains
as the model. Local transition names must be unique after JVM name mangling.
Malli contracts use the declared input and state types and require the generated
record as the receiver. They are not automatically instrumented.

`defmachine` checks the declaration and its evidence once, then expands to
smaller macros that each expand on their own: `machine-protocol`,
`machine-transitions` (a private table of the resolved transitions, with large
state domains built from quoted chunks so no class exceeds the JVM method size
limit), `machine-record`, `machine-initial`, `machine-schemas` and
`machine-stamps`. `defproven` expands to `proven-fn` and `proven-schema`. Use
`macroexpand-1` on any of them to see the code it contributes.

`defproven` takes `{:domain <literal DomainSpec> :operation <qualified operation
id> :expr <Expr>}`. The operation needs one method with no `:handler` and its
own relation law that reads `[:var :output]` in its assertion. For example:

```clojure
(machine/defproven add
  {:operation :math/add
   :expr [:+ [:var :arg0] [:var :arg1]]
   :domain {:domain/id :math/v1
            :types {:math/int :int}
            :operations {:math/add {:input [:math/int :math/int]
                                    :output :math/int :law :math/increases}}
            :laws {:math/increases {:when [:>= [:var :arg1] 0]
                                    :assert [:>= [:var :output] [:var :arg0]]}}}}
  {:evidence-file "out/math.evidence.edn" :on-stale :error})
```

**Build first.** Pass the same declaration data to `machine/declaration-spec`
and use that spec as the input to your evidence build (`domain/compile-domain`,
`proof/prove!`, `evidence/bundle`, `evidence/write!`). For a machine it is the
normalized literal DomainSpec. For a function it also embeds the exact Expr
in spec metadata and substitutes it for `[:var :output]` in the relation, so
the theorem concerns the implementation rather than an independent output.
`machine/declaration-hash` is SHA-256 over that spec's canonical form and must
exactly equal the bundle's `:spec-hash`. Changing any part of the normalized
spec invalidates the evidence; changing the emitted Clojure name or file
options does not. Machine and operation selectors address the full ids inside
that spec.

**Compile second.** Both macros accept a literal local `:evidence-file` path
(relative to the compiler's working directory, or absolute). Expansion reads
that file only, checks the bundle schema and declared statuses, and compares
the hash. It does not call a prover, the kernel, TLC, or the network. Missing
or stale evidence warns by default; `:on-stale :error` fails compilation and
names the declaration. Read a stamp with `machine/layer-stamp` on the
generated var. A `defproven` function carries its stamp in `:hive/proof`; a
`defmachine` machine holds its stamp once, in one private var, and each layer
(protocol, methods, constructors, `initial-<Name>`) carries only a reference
`{:hive.proof/currency :declaration-hash :machine :hive.proof/held
:hive.proof/digest}`. `layer-stamp` answers the held stamp only while that var
still holds the stamp the loaded expansion established for that very layer,
else a `:missing` stamp. The currency inside the raw reference is not a
verdict: read it through `layer-stamp`.

- The held var is `<Name>__proof__<sha>`, private, interned in your namespace;
  it joins the name-conflict check. Its text is read back with
  `clojure.edn/read-string` when the namespace loads; an expansion whose stamp
  does not read back equal is refused, naming that var.
- `machine-stamps` emits the code that establishes the held var for the
  machine's layer vars, and that code runs when the namespace loads, from
  source or from AOT class files, so an uberjar or any other ahead-of-time
  build reads `:current` when its build did (no evidence file is needed at
  run time). `machine-protocol` and `machine-initial` used without
  `machine-stamps` carry a reference nobody establishes: `:missing`.
- The registry of established machines holds one entry per machine and one
  live entry per layer var: redefining a machine takes its layer vars from
  the old entry, so a reference kept from before the redefinition reads
  `:missing`. Another `defmachine` of the namespace that takes one of its method
  names evicts it too: every layer it has left reads `:missing`. Only `defmachine`
  and `machine-stamps` do that. When the layer macros without `machine-stamps`, a
  plain `defprotocol` or `defn`, or `defproven` take a method name, that method
  reads `:missing`, but the protocol and the constructors of the first machine
  still read `:current`.
- A var known as a machine layer is never answered from a whole stamp written
  into its own metadata.
- Trust: the registry guards against accident (a copied, outdated or
  hand-made reference), not against code that calls a private var on purpose;
  the evidence bundle verified at build time is the trust base.
- A stamp speaks for a var's name, not for its value: replacing a layer var's
  value (`alter-var-root`) keeps its metadata and its stamp, as in 0.2.

The stamp contains
`:hive.proof/currency` (`:current`, `:stale`, or `:missing`), `:declaration-hash`,
and `:invariants` and `:liveness` (machines) or `:laws` (functions), keyed by
law id. Each entry has `:status` (`:proven`, `:model-checked`, `:tested`, or
`:unproven`) and carries any certificate references, TLC distinct-state count,
or test seeds and trial count from the current bundle. Without current evidence
every entry is `:unproven`.

Use trusted build bundles: `evidence/audit` checks internal consistency, not
certificate authenticity. Recheck certificates separately with `evidence/verify`.
The trust base is the closed Expr evaluator and its Ansatz, TLA+, and Recife
lowerings. Proof claims apply within the model's initial state, transitions,
and declared types, not to arbitrary record values, handwritten protocol
extensions, or liveness beyond the fairness its entry names
(`:assumes-fairness`, see [Liveness proofs](#liveness-proofs)) or a bounded model
check.

## Model checking

`hive-domain.model` lowers a compiled machine into a
hive-recife (the Recife adapter of hive) `ModelSpec`. A machine's *properties* are
derivable — invariant and liveness laws compile to predicates — but its
*transitions* are not: `:handler` is a symbol this library never resolves. So
components come from an injected builder:

```clojure
(require '[hive-domain.model :as model])

(model/plan machine)
;; => {:state :bazaar/parcela
;;     :commands {:pay {:input .. :operation .. :methods [{.. :handler 'ns/fn}]}}
;;     :invariants [{:id .. :name "bazaar/nonnegative-balance" :predicate #fn}]
;;     :liveness   [...]}

(model/check! machine {:components build-recife-components})
;; => {:status :ok | :fail | :skip, :details {..}}
```

Without a builder, or without hive-recife on the classpath, the result is
`:skip` **with a reason** — never `:ok`. Absence of evidence is not a pass.

The emitted recife namespace writes each distinct state and input domain once,
cut into chunks of at most `hive-domain.emit.recife/chunk-nodes` (2048) nodes,
each chunk its own small def joined at load; transitions refer to the shared
domain. A machine whose domain is the whole todo state type (4096 values)
compiles and is checked by TLC; a single domain value larger than one chunk is
refused with `:value-too-large`.

### Fairness

`:fairness :weak` or `:strong` on a transition is a promise about each of its moves,
a transition with one input. Each gets a condition of its own in the model check, and
that condition reads only the state of the machine. A step counts as the move when it
gives the next state of the move, also when another move gives the same one. When a
machine has no `:fairness`, the machine as a whole is weakly fair: it goes on while
it can.

0.5.3 and older could pass a false temporal law of a machine with `:fairness`, when two
moves had the same effect. Run `prove` again for such a machine.

### Terminal states and deadlock

A machine stops only where it says it may: `:terminal` on the machine is a
state predicate (an expression that reads `[:var :state]` only, checked like an
invariant). The recife lowering always checks deadlock. A reachable state with
no enabled move is accepted only when `:terminal` holds there, and every other
one is a deadlock. Without `:terminal`, every such state is a deadlock.
`hive-domain.core/check` lists the reachable states with no move where
`:terminal` does not hold under `:undeclared-dead-ends`, bounded by
`hive-domain.deadlock/exploration-limit` (10000) explored states: every machine
has an entry, `:status :explored`, `:incomplete` (the bound cut the exploration
short, so `:states` is not the whole answer) or `:not-explored` with a
`:reason`. The stateful lowering checks the same rule as the
`:hive-domain/no-undeclared-dead-end` invariant. A state with no move counts
moves that change the state, as recife does: recife adds an inequality check
to every step, so a move that leaves the state unchanged is not enabled there.
`:terminal` holds only where it evaluates to `true`. `check` types it like a
guard that reads only `:state`, without evaluating it, so on an unbounded
state type and on a machine without transitions too. It is refused as a
`:kind :machine` error with `:subject [machine-id :terminal]` and one of the
check-machine reasons: `:terminal-not-boolean` (its type is not exactly
boolean: `nil`, `"yes"`, `:done`, `1`, `[:+ n 1]`), `:type-mismatch` (an
operand inside it, e.g. `[:and [:> n 0] n]`), `:unknown-field` or
`:unknown-variable` (it reads `:input`). A 0.2 `:terminates?` key is refused
as `:terminates-removed`.

Breaking (against staging before 0.3.0): the interim errors
`{:kind :terminal-not-boolean :path .. :state .. :value ..}` and
`{:kind :terminal-reads-non-state :reads ..}` are gone. Match on
`:kind :machine`, `:subject [machine-id :terminal]` and `:reason`. An initial
state that is terminal with no move is an accepted end on both paths.

### State domains

An omitted `:state-domain` is enumerated from the state schema by
`hive-domain.values`, up to 10000 values. Schemas over that limit are refused
with `:enumeration-limit` and `:size` instead of being enumerated. A field over
the limit next to an `:any` field reports `:enumeration-limit`. A `:multi`
schema with a `:malli.core/default` branch is refused with `:multi-default`:
that branch takes every dispatch value the others do not name, so its values
cannot be listed. Refusals name the offending sub-schema and its `:field`.

`:size` is counted in arbitrary precision, so a product that passes
`Long/MAX_VALUE` is reported as a BigInt rather than wrapping to a small or
negative number: a schema whose fields multiply to 2^63 answers
`9223372036854775809N`, not an overflowed `Long`. The count is measured
before any value is built, so the limit is enforced on the true size.

## Proto3 transpilation

The JVM build facet invokes `protoc` once, lowers its descriptor set to
DomainSpec, and writes ordinary deterministic CLJC. It also merges
`.clj-kondo/config.edn`, updates `.lsp/config.edn` source paths, and can emit
a dependency `clj-kondo.exports` config.

```edn
{:project-dir "."
 :proto-paths ["proto"]
 :files ["bazaar/domain/v1/payment_application.proto"]
 :namespace bazaar.domain.generated.payment-application
 :output-dir "lib/clojure/src-generated"
 :domain-id :bazaar.payment/v1
 :domain-version "1.0.0"
 :kondo-export {:group "bazaar"
                :artifact "domain-spec"
                :resources-dir "lib/clojure/resources"}}
```

```bash
clojure -M:generate domain-gen.edn
```

Proto messages, enums, maps, repeated/optional fields, imports, and unary RPCs
become types and operations. Business laws remain a small explicit DomainSpec
overlay; the normal compiler then derives Malli, Typed Clojure, hive-schemas,
Ansatz obligations, stateful plans, and Recife drafts.

### Semantic overrides

Proto3 says a payment id is a `string` and an amount is an `int64`. That is a
wire fact, not a business one. `:overrides` in `domain-gen.edn` is where the
project supplies the semantics, without editing the `.proto`:

```clojure
{:overrides
 {:aliases {:domain/cents [:int {:min 0}]}
  :fields  {:bazaar.domain.v1/parcela
            {:id          :uuid
             :valor-cents {:schema     :domain/cents
                           :properties {:doc "Valor em centavos"}}
             :descricao   [:string {:max 280}]}}}}
```

- A keyword resolves against `:aliases` first, else it is a Malli form
  (`:uuid`, `:string`); a vector is a Malli form verbatim.
- A map form adds `:properties` to the Malli **map entry**, which is where
  per-field metadata belongs.
- An override replaces the **element** schema only. Proto keeps cardinality
  and presence, so a `repeated` field stays `[:vector <your schema>]` and an
  `optional` one stays `{:optional true}`. Field numbers are untouched.
- An override naming a type or field the protos do not define **fails the
  transpile** (`:hive-domain.proto/unknown-override`) — a renamed field must
  not silently drop the constraint attached to it.

When the meaning belongs to the contract rather than to one consumer of it, the
same vocabulary can travel **on the `.proto`**. Put `proto/hive/domain/v1/options.proto`
on your proto path and annotate the field:

```proto
import "hive/domain/v1/options.proto";

message Parcela {
  string id = 1 [(hive.domain.v1.domain_schema) = ":uuid"];
  int64 valor_cents = 2 [
    (hive.domain.v1.domain_schema)     = ":domain/cents",
    (hive.domain.v1.domain_properties) = "{:doc \"Valor em centavos\"}"
  ];
}
```

Both values are EDN and resolve through the same `:aliases`. The two channels
merge per field, and **config wins** — so a repository can still override a
contract it does not own.

### Value constraints: protovalidate

`domain_schema` carries Malli text, which only Clojure reads. For a value
constraint a Go, Rust, C++ or Java consumer should also see, write the standard
**protovalidate** rule instead:

```proto
import "buf/validate/validate.proto";

message Parcela {
  int64 valor_cents = 1 [(buf.validate.field).int64.gte = 0];
  string descricao = 2 [(buf.validate.field).string.max_len = 280];
  optional string id = 3 [(buf.validate.field).required = true];
}
```

**Getting `validate.proto`.** The file is vendored in this repository under
`proto/buf/validate/validate.proto` (protovalidate tag `v1.3.0`), but it is
**not in the published jar**: the jar carries `src` and `resources` only. A
consumer puts it on its own proto path, either as a buf dependency
(`deps: [buf.build/bufbuild/protovalidate:v1.3.0]` in `buf.yaml`, then `buf export`
into a directory on `:proto-paths`), or as a copy of
`proto/protovalidate/buf/validate/validate.proto` from the upstream tag
`v1.3.0`, whose sha256 is the one `proto/buf/validate/README.md` states
(`27e32fd4f04c45c6f7d7f5b4fc2d8a480d2023558258a6b569bd3e687808c02a`). A
contract with no `buf.validate` rule does not need the file at all.

**The rule of the reader: exact or refused.** A rule is lowered only when
the neutral type then accepts exactly the values protovalidate accepts.
Every other rule fails generation, naming the message, the field and the rule
(`:hive-domain.proto/unsupported-rule`, `:message`, `:field`, `:rule`); none
is dropped and none is approximated. A rule name is the rule's own in
`validate.proto` (`int32.gte`, `string.email`, `map.keys`), or the id of its
upstream CEL rule where a combination of rules is refused
(`int32.gt_lt_exclusive`), so it can be looked up there.

| rule family | lowered | refused (the `:rule` you see) |
|---|---|---|
| `int32`, `int64` on a field of that type | `gte n` → `:min n`; `lte n` → `:max n`; `gt n` → `:min n+1`; `lt n` → `:max n-1`; `const n` → `:min n :max n`. Two rules on one field narrow each other: the greater `:min` and the lesser `:max` win, never the last written, so `{const: 7, gte: 3}` is `{:min 7 :max 7}` and `{const: 1, gt: 3}` is `{:min 4 :max 1}`, which no value passes, as in protovalidate. `{gte: 5, lt: 5}` is likewise the empty `{:min 5 :max 4}` | `in`, `not_in`, `example`; an inverted range (upper bound below the lower one), which protovalidate reads as *outside* the range, by its upstream rule id: `int32.gt_lt_exclusive`, `int32.gt_lte_exclusive`, `int32.gte_lt_exclusive`, `int32.gte_lte_exclusive` and the same four for `int64`; `int64.gt` at the largest `int64` and `int64.lt` at the smallest, whose inclusive bound would overflow a long (refused as `int64.gt` / `int64.lt`) |
| `uint32`, `uint64`, `sint32`, `sint64` | — | every rule, e.g. `uint32.gte` |
| `fixed32`, `fixed64`, `sfixed32`, `sfixed64` | — | every rule, by its name, e.g. `fixed32.gt`, `sfixed64.lte` (their values are read as fixed-width, so the refusal names message and field) |
| `float`, `double` | — | every rule, e.g. `float.gte`, `double.finite` |
| `string` | `min_len n` → `:min n`; `max_len n` → `:max n` (a length; see the unit below), for `n` up to the largest long | `min_len` and `max_len` above the largest long (they are uint64: `max_len = 18446744073709551615` is refused as `string.max_len`), `pattern` (RE2, see below), `const`, `len`, `min_bytes`, `max_bytes`, `len_bytes`, `prefix`, `suffix`, `contains`, `not_contains`, `in`, `not_in`, every well-known format (`email`, `hostname`, `ip`, `ipv4`, `ipv6`, `uri`, `uri_ref`, `address`, `uuid`, `tuuid`, `ulid`, `ip_with_prefixlen`, `ipv4_with_prefixlen`, `ipv6_with_prefixlen`, `ip_prefix`, `ipv4_prefix`, `ipv6_prefix`, `host_and_port`, `protobuf_fqn`, `protobuf_dot_fqn`, `well_known_regex`), `strict`, `example` |
| `bytes` | — | every rule, e.g. `bytes.min_len`, `bytes.pattern` |
| `bool` | — | `bool.const`, `bool.example` |
| `enum` | — | `enum.const`, `enum.defined_only`, `enum.in`, `enum.not_in`, `enum.example` |
| `repeated` | — | `repeated.min_items`, `repeated.max_items`, `repeated.unique`, `repeated.items` |
| `map` | — | `map.min_pairs`, `map.max_pairs`, `map.keys`, `map.values` |
| `any`, `duration`, `timestamp`, `field_mask` | — | every rule, e.g. `any.in`, `duration.gt`, `timestamp.gt_now`. A `google.protobuf.FieldMask` field fails earlier, with or without a rule, as `:hive-domain.proto/unknown-type` (FieldMask is not a well-known type the reader maps), so `field_mask.*` is never the refusal you see |
| `uint32`, `uint64`, `sint32`, `sint64` values | — | refused by name as above; their values are read as protovalidate means them (zigzag for `sint32`/`sint64`, unsigned for `uint64`), so a future row lowers the right number |
| a predefined rule (an extension of a rule message) | — | `<type>.#<number>`, e.g. `int32.#1001` |
| `cel`, `cel_expression` on a field | — | `cel` |
| `ignore` | — | `ignore` |
| `required` | `true` on a field with presence: a proto3 `optional`, a message field, a proto2 `optional` or `required` field, or an arm of a oneof rendered under no policy, or under a policy that makes no sum of that oneof (`:flatten`, or one arm under `:at-most-one`). The field becomes required, also beside `domain_properties` or a properties-only override without `:optional`, whose properties it keeps. `false` changes nothing. `required` is no type rule, so it is never a type mismatch | `required`, when `true` on a field without presence (a plain proto3 scalar or enum, a repeated or a map field in either syntax), where protovalidate means "not the zero value" or "not empty", which the neutral type has no form for yet; and when `true` on an arm of a real oneof whose policy makes a sum of it (`:exactly-one`, or `:at-most-one` over two arms or more), naming the oneof (`:oneof`): the sum needs every arm optional. `true` beside properties that carry `:optional` (from `domain_properties` or an override, whatever its value) is a `:hive-domain.proto/conflicting-constraint`: two sources for one field's presence |
| `(buf.validate.message)`: `cel`, `cel_expression`, `oneof` | — | `message.cel`, `message.cel_expression`, `message.oneof`, naming the message |
| `(buf.validate.oneof)`: `required` | — | `oneof.required`, naming the message and the oneof (`:oneof`), whether it is `true` or `false` |
| a `FieldRules` field of no known family (a rule message newer than v1.3.0) | — | `#<n>`, its field number |

Any option at extension number 1159 on a message or a oneof is read as
protovalidate's (`buf.validate.message`, `buf.validate.oneof`) and refused as
above, so another vendor's extension at that number is refused too.

**A rule of another type than its field** (`int32` rules on a `string` or a
`uint32` field, `string` rules on an `int64` field, a scalar rule directly on
a repeated or map field) is refused as `:hive-domain.proto/rule-type-mismatch`,
naming the message, the field, the rule and the field's type (`:field-type`,
e.g. `"uint32"`, `"repeated int32"`, `"map"`), with the message "buf.validate
rule int32.gte does not apply to a field of type string". The family is the
rule message present, as protovalidate decides it, so an EMPTY rule message of
the wrong family (`string v = 1 [(buf.validate.field).int32 = {}]`) is refused
too, with `:rule` the family name (`"int32"`); an empty rule message of the
field's own family changes nothing. protoc accepts these; protovalidate rejects
them at run time.

**`string.pattern` is refused** in this release. protovalidate patterns are
RE2; the Malli projection would run them as `java.util.regex`, and the two
accept different sets: `"^[a-z]+$"` accepts `"abc\n"` in Java and not in RE2,
and lookaround or POSIX classes differ too. An exact lowering needs an owner
decision. A pattern written with `domain_schema` (`[:re ...]`) is Malli's own
and keeps working.

**String length is counted in code points by protovalidate** (`min_len`,
`max_len` are "characters"), while the Malli projection counts UTF-16 code
units, as Java's `String.length` does. The two differ only for characters
outside the Basic Multilingual Plane, such as most emoji: `"😀"` is one
character to protovalidate and two to `[:string {:max 1}]`, which rejects it.
For text in the BMP (every Latin, Cyrillic, Greek, Arabic or CJK character in
common use) the two agree. The unit of a length in the neutral type is an open
owner decision.

**One constraint, one source.** A field carrying a `buf.validate` rule
**fails generation** with `:hive-domain.proto/conflicting-constraint`, naming
the message and the field, when it also carries a `domain_schema`, or when a
`domain-gen.edn` `:overrides` entry gives it a schema (a Malli form, an alias,
or `{:schema ...}`): the override would otherwise set the base the rule
narrows, or be widened by it. `domain_schema` alone still works, but it is
**deprecated**: each generation run that reads it prints ONE line to stderr,
naming every `Message.field` that carries it, and a later version refuses
it. Move the constraint to a `buf.validate` rule, or to
`:overrides` in `domain-gen.edn` for what only Clojure can say. The generated
file is the same either way. `domain_properties`, and an override that adds only `:properties`, say
nothing about the value and compose with a rule. `required` counts as a rule
here like any other: a schema override on a field marked `required` conflicts.

The checks on one field run in a fixed order, so a field that breaks several
rules always gets the same error: the `domain_schema` conflict, then the
override conflict, then the presence conflict (`required` against `:optional`
properties), then the rule type mismatch, then an inverted range, then each
rule in wire order, then `required`. A `(buf.validate.message)` or
`(buf.validate.oneof)` rule is refused before any field of its message is
read, and `required` on an arm of a oneof its policy makes a sum before any field of its message
is lowered.

### Oneof policy

By default a Proto `oneof` is flattened: each arm becomes an optional key, so a
map carrying two arms of one group still validates. `:oneof-policy` in
`domain-gen.edn` opts the generated Malli into the stricter reading:

```clojure
{:oneof-policy :at-most-one}          ; every real oneof

{:oneof-policy
 {:default :at-most-one
  :groups  {:legal.v1/invariante {:corpo :exactly-one}}}}
```

- `:flatten` (the default) emits exactly what was emitted before.
- `:at-most-one` rejects two arms of one group; an unset group is legal.
- `:exactly-one` also rejects an unset group.
- A constrained message becomes `[:and [:map {:closed true} ...] ...]`, with
  `[:not [:map [a :any] [b :any]]]` per pair of arms and, for `:exactly-one`,
  an `[:or [:map [a :any]] ...]`. It is plain data: no function, no macro.
- Presence is **key presence**: an arm key holding `nil` counts as set.
- Groups come from the descriptor's **real** oneofs only. A proto3 `optional`
  is never a group, and two optional keys are never inferred to be one.
- An unknown policy (`:hive-domain.proto/oneof-policy`) or an override naming a
  type or oneof the protos do not define (`:hive-domain.proto/unknown-oneof`)
  **fails the transpile**.

Sampling a constrained schema is rejection sampling over the optional keys. A
generator draws from the first member of the conjunction and gives up after
about a hundred rejected draws, which one ten-arm group reaches more than one
time in three. So when fewer than one draw in eight would pass, the first
member becomes `[:or [:map {:closed true} ...] case ...]`: the same closed map,
then one closed map per sampling case with a legal arm of each group required
and that group's other arms removed. It accepts exactly what the closed map
accepts, so validation does not change. There are as many cases as the widest
group has arms, never the product of the groups.

On such a message a field error is reported once per case, and the Typed
Clojure alias is the union of the product type with the cases.

A relation law that reads `:arg1` or beyond is called with the argument vector:
`((relation-predicate spec law-id) [arg0 arg1] output)`. A lone input is
refused with `:hive-domain/relation-arity`.

### Behaviour options: one proto, one machine

A service carrying the behaviour options of `hive/domain/v1/options.proto` is a
state machine; each RPC with a `guard` is one of its transitions (and not an
operation). From that one file the transpiler produces the DomainSpec machine
that already yields the ADTs, the recife model, the stateful tests and the proof
obligations. Correctness by construction: the guard in the proto IS the guard
the prover and the generated record read.

```proto
service Machine {
  option (hive.domain.v1.machine_state)      = "parcela.State";
  option (hive.domain.v1.machine_initial)    = "{:status :pending :amount 2 :amount-paid 0}";
  option (hive.domain.v1.machine_invariants) = ":parcela/open-is-unpaid";
  option (hive.domain.v1.law) = "{:id :parcela/open-is-unpaid :kind :invariant :params {:state :parcela/state} :assert [:implies [:in [:get [:var :state] :status] #{:pending :overdue}] [:= [:get [:var :state] :amount-paid] 0]] :targets #{:ansatz} :satisfies [\"REQ-12\"]}";
  rpc Cancel(NoInput) returns (State) {
    option (hive.domain.v1.guard)   = "[:in [:get [:var :state] :status] #{:pending :overdue}]";
    option (hive.domain.v1.updates) = "{:status :canceled}";
    option (hive.domain.v1.fairness) = "weak";
  }
}
```

- Service options: `machine_state`, `machine_initial`, `machine_invariants`,
  `machine_liveness`, `law` (with optional `:satisfies` requirement ids),
  `machine_state_domain` (a vector, or `:invariant-states`), `machine_terminal`
  (an Expr over `:state`, lowered to `:terminal`), `domain_type` (a named type
  no message carries). Breaking: the 0.2 `machine_terminates` bool is refused
  by name (`{:option :machine-terminates :reason :removed}`).
- Method options: `guard`, `updates`, `input_domain` (omitted: every value of
  the input type), `fairness` (`weak` or `strong`), `method_law` (a step law
  whose `:checked-on` transition is the method's own; naming another is
  refused).
- Refused, naming the service and method: behaviour options on a streaming
  RPC, and a machine option (`law`, `machine_initial`, `machine_invariants`,
  ...) on a service with no `machine_state`.
- Every Expr is the EDN text of the portable Expr AST, the notation a
  hand-written DomainSpec uses. An option outside the closed Expr fragment
  (unknown operator, a variable other than `:state`/`:input`, a non-data
  literal) fails the transpile with `:hive-domain.proto/inexpressible`, naming
  the service and method. Nothing is approximated.
- A proto without behaviour options generates exactly what it did before.

Run: `clojure -M:generate domain-gen.edn` as for any proto. The worked examples
are `test/fixtures/proto/behaviour/{outbound,parcela,caixa}.proto`;
`clojure -M:test -n hive-domain.proto-behaviour-test` checks each yields the
hand-written machine with the same spec hash.

### buf lint and the behaviour style

The behaviour style is not the one buf's `STANDARD` rules assume, and a
repository whose CI runs `buf lint` cannot satisfy both. Six rules are the
whole difference; `clojure -M:domain new` scaffolds a `buf.yaml` that turns off
exactly those and keeps every other `STANDARD` rule:

| rule | why the style breaks it |
|---|---|
| `SERVICE_SUFFIX` | the service **is** the machine (`Machine`), its RPCs its transitions, so it is named for the machine |
| `RPC_REQUEST_STANDARD_NAME`, `RPC_RESPONSE_STANDARD_NAME`, `RPC_REQUEST_RESPONSE_UNIQUE` | one shared `NoInput` and `State` stand in for every RPC's own request and response, so neither is unique to an RPC nor named `<Rpc>Request` |
| `ENUM_ZERO_VALUE_SUFFIX` | a status enum's zero is a real state (`STATUS_PENDING`), not `_UNSPECIFIED` |
| `PACKAGE_VERSION_SUFFIX` | the package version is the module's `VERSION`, which the spec already carries as `:domain-version` |

The rules that stay on decide the layout, and the scaffolded repository
satisfies them: a package must match its directory (`PACKAGE_DIRECTORY_MATCH`),
so a file under `proto/<module>/v1/` is packaged `<module>.v1`, and each
`proto` directory is a module of its own.

A repository that already lints adds the same `except` block to its existing
`buf.yaml`; nothing else in it changes.

The scaffold also vendors the whole hive-domain proto vocabulary, once, in the
repository's `proto` directory (a buf module of its own in a `modules/*`
workspace, and on every module's `:proto-paths`): `options.proto` (the
behaviour options), and the opt-in refinement vocabulary
`refinement_options.proto` with the `refinement.proto` it imports. A spec that
declares an RPC's `refinement_contract` (50206) and `refinement_tree` (50207)
imports `hive/domain/v1/refinement_options.proto`; a spec that does not never
pulls the refinement messages into its descriptor set, so its metadata and
declaration hash are unchanged.

## Repository tasks

A DomainSpec repository needs the same handful of chores whatever it models, so
they ship here rather than being rewritten per repository. Modules are
**discovered, not configured**: any directory holding a `domain-gen.edn` is one,
which makes a single-module repository and a `modules/*` workspace the same
shape.

```bash
clojure -M:domain gen      [module]   # regenerate DomainSpec source
clojure -M:domain typed    [module]   # emit Typed Clojure alias namespaces
clojure -M:domain tla      [module]   # emit TLA+ modules and TLC configs
clojure -M:domain verify              # rule on every emitted spec
clojure -M:domain monotone <base> <candidate> [waivers]   # a bundle may not lose what its base established
clojure -M:domain check               # regenerate, then fail on git drift
clojure -M:domain versions            # each module's released version
clojure -M:domain new <name> [module ...]   # scaffold a new repository
```

```edn
;; the only wiring a repository needs
:aliases
{:domain
 {:extra-deps {io.github.hive-agi/hive-domain {:mvn/version "..."}
               org.clojure/test.check {:mvn/version "1.1.3"}}
  :main-opts ["-m" "hive-domain.workspace"]}

 ;; `prove` alone needs the kernel, the model checker, TLC's writer and a
 ;; class directory. Kept out of :domain so every other task stays cheap; none
 ;; of it enters a published module, which stays dependency-free data.
 :prove
 {:extra-paths ["classes"]
  :extra-deps {io.github.hive-agi/hive-domain    {:mvn/version "..."}
               io.github.hive-agi/hive-ansatz    {:mvn/version "0.1.9"}
               org.replikativ/ansatz             {:mvn/version "0.2.748"}
               io.github.hive-agi/recife         {:mvn/version "0.23.1"}
               io.github.hive-agi/hive-recife    {:mvn/version "0.2.7"
                                                  :exclusions [pfeodrippe/recife]}
               io.github.hive-agi/tla-edn        {:mvn/version "0.33.0"}}
  :main-opts ["-m" "hive-domain.workspace" "prove"]}}
```

`prove` is the one task that does not run on `:domain` alone: the kernel
discharges the obligations, the recife port model-checks a machine and tla-edn
writes the operator classes recife AOT-compiles. So the `:prove` alias declares
them, and `classes/` is a path because recife writes into it — create it before
the JVM starts (`mkdir -p classes`; an alias cannot create a directory). Those
five versions are the ones the tests of this repository run on. An `ansatz`
below 0.2.715 does not decide `Int` laws with numerals. Everything else keeps
running on the bare `:domain` alias, and nothing here reaches a published
module, which stays dependency-free data.

`clojure -M:prove` on a repository with the wiring above is a full run. A tool
absent from the classpath is recorded in the bundle as `:unavailable` with its
reason and exits 1 — never a pass — so the alias is what a green run needs.

`gen` runs in-process — `transpile!` resolves every path against
`:project-dir` — so one JVM regenerates every module with no per-module alias
and no shelling out. It mirrors each module's `VERSION` into its
`:domain-version` first: `VERSION` is the single source of truth, and a bump
that skips the mirror leaves `:domain/version` inside the emitted spec pointing
at the previous release.

`verify` is the gate. Every emitted spec must be well-formed by hive-domain's
own rules, and what its Malli schema *generates* its compiled validator must
*accept*. Published spec modules are dependency-free data that never require
hive-domain; this is where hive-domain rules on that data, so a consumer that
does own hive-domain can call `compile-domain` and trust the result. The
generate-then-validate facet needs `org.clojure/test.check` and skips without
it.

Every task reads a module's spec **from its emitted source file**, or from the
file that `:spec-file` in its `domain-gen.edn` names, rather than requiring its
namespace. That is what keeps the tasks classpath-free: one JVM at
the repository root sees every module, and a module that was never generated
fails loudly instead of resolving something stale.

`typed` is opt-in when it sweeps: the namespace it emits loads
`typed.clj.runtime`, which a repository shipping dependency-free spec data must
choose rather than inherit. Declare `:typed-anns {}` in a module's
`domain-gen.edn` to include it (`{:namespace ...}` to override the default
`<:namespace>.typed-anns`). Naming a module explicitly emits for it regardless.

`new` writes a skeleton — `deps.edn`, `bb.edn`, `buf.yaml`, `.gitignore`, and a
`domain-gen.edn`/`VERSION`/`proto` layout per module — and never overwrites a
file that already exists. The versions it writes are the ones this repository tests
with; they stand in one table, which a test compares with `deps.edn`. The generator
is named by the coordinate it runs from: the Maven version, the sha and URL of a git
dependency, or `:local/root` for a checkout, a path that only your machine has.

### TLA+ export

`clojure -M:domain tla [module]` writes `<Machine>.tla` and `<Machine>.cfg`
under the module's `:output-dir` (default `src-generated`). Name a module to
export it directly, or add `:tla {}` to its `domain-gen.edn` to include it in
an unqualified `tla` run. The export covers finite state schemas, including
ones whose fields name other domain types (resolved before enumeration, as the
derived state domain resolves them), and declarative transitions with explicit
finite domains. Unsupported lowerings fail the task.
The printed module does not know terminal states: its config always sets
`CHECK_DEADLOCK TRUE` and it does not know `:terminal`, so TLC reports every
declared end as a deadlock; no status comes from the printed module. TLC also
counts a step that leaves the state unchanged as a successor, while recife
does not, so the printed module and the recife path can disagree on a state
whose only enabled moves leave it unchanged. Use the recife path for machines
that stop.

Run TLC from the output directory, using the emitted module name for `Machine`:

```bash
java -cp /path/to/tla2tools.jar tlc2.TLC Machine
```

### Ports, records and contracts from proto

A proto `service` is a port, a `message` is a value, and an `rpc` is a Hoare
triple: the request type is the precondition and the response type is the
postcondition. Three tasks emit that reading as plain Clojure forms. Each is
opt-in when it sweeps, and each runs for a module you name explicitly:

```bash
clojure -M:domain protocols [module]  # :protocols {}  one defprotocol per service
clojure -M:domain records   [module]  # :records {}    one defrecord per message
clojure -M:domain contracts [module]  # :contracts {}  checked decorators over the ports
clojure -M:domain protojure [module]  # :protojure {}  run protoc-gen-clojure
```

| Namespace | Holds |
| --- | --- |
| `<ns>.protocols` | One `defprotocol` per service. `:protocols {:backend :protojure}` names the methods the way Protojure's server protocol does. |
| `<ns>.records` | A `DomainMessage` protocol, one `defrecord` per message, an open `->record` multimethod keyed by type id, `->map` and `deep->record`. Required fields form the record basis; optional fields ride in the extension map. |
| `<ns>.contracts` | `rpc-contracts` (method id to `:requires` and `:ensures` types), a `checked-<service>` `reify` decorator per port, a `<Service>Fns` record with a total constructor that refuses a partial function map, and the open multimethods `invoke`, `checked` and `from-fns`. |

The contracts namespace takes its validator as an argument, a
`(fn [type value])` that returns `nil` or a problem, so the emitted code
requires nothing but the ports. `hive-domain.contract` builds that validator
from a spec, and turns the same table into a conformance kit:

```clojure
(require '[hive-domain.contract :as contract])

(def validate (contract/validator spec))

;; decorate an implementation: a bad request or a bad response throws
;; :hive-domain.contract/requires or :hive-domain.contract/ensures
(def catalog (contracts/checked-own-catalog-service impl validate))

;; generate valid requests for every rpc and report what the port returns
(contract/exercise {:contracts contracts/rpc-contracts
                    :invoke contracts/invoke
                    :impl impl
                    :validator validate
                    :generate (contract/generator spec)})
;; => {:calls 29 :methods 29 :violations []}
```

Protojure and the DomainSpec spell the same message differently: Protojure
keeps the whole enum value name (`:publish-status-accepted`, not `:accepted`),
keeps the case of a field's proto name (`:userId`, not `:user-id`), nests the
chosen member of a oneof under the oneof's name, carries an absent
message as `nil` and an empty map field as `[]`, and a map written by hand
leaves out the proto3 scalars that are at their zero value. `hive-domain.protojure/reader`
translates that spelling from the spec's `:wire :proto` facts, and the
validator applies it before the schema rules, so an implementation that speaks
Protojure's vocabulary is still held to the spec's types:

```clojure
(require '[hive-domain.protojure :as protojure])

(def validate
  (contract/validator spec {:read (protojure/reader spec)}))
```

`protojure/writer` goes back. With `allow_alias`, only the number is on the
wire: every name of a number reads as the first declared value the spec admits,
and is written under the last declared name, the only one Protojure's writer
accepts. The writer does not check its input, so rule on a value first: two
members of one oneof have no Protojure form. Under the default `:flatten` policy
the spec does not refuse them; `:oneof-policy :at-most-one` or `:exactly-one`
does. Bytes and the well-known types other than Timestamp are not translated.
Protojure's own writer drops every zero of a repeated scalar (0, 0.0, false, the
empty string, empty bytes), so `[1000 0 500]` arrives as `[1000 500]`; repeated
enums and messages and the entries of a map are written whole. Where a position
or a zero matters, declare a message or a map.

`clojure -M:test:test-protojure -d test-protojure` sends generated values
through a real Protojure runtime and back.

`protojure` runs `protoc` with `protoc-gen-clojure` over the module's protos
and writes the wire namespaces (message serdes, gRPC server and client) under
`:protojure :output-dir`, default `src-protojure`, apart from the
dependency-free spec data. A refusal that is a known limit of the plugin is
reported by name. Upstream `protoc-gen-clojure` v2.1.2 refuses a proto3 file
that declares `optional` fields; the
[hive-agi fork](https://github.com/hive-agi/protoc-plugin) lifts that limit.

### The JSON wire form

`hive-domain.wire` gives the messages of a spec that has `:wire :proto` facts one
JSON form, the same in every language: proto3 JSON, read strictly.

| namespace | what it holds |
|---|---|
| `hive-domain.wire.plan` | the messages, enums and operations of a spec as checked data: each field's json name, wire type, bounds and what its absence means. What has no form in every language is refused by a `:wire/` reason |
| `hive-domain.wire.json` | the reference codec over that plan, JSON data to a value of the spec and back (Clojure and ClojureScript); its docstring has the rules |
| `hive-domain.wire.text` | the same from and to JSON text |
| `hive-domain.wire.vectors` | the cases a codec in any language must answer alike, as one JSON document |
| `hive-domain.wire.connect` | the codes and HTTP statuses of a failed call, for clients and servers |

```clojure
(require '[hive-domain.wire.plan :as plan]
         '[hive-domain.wire.text :as text])

(def wire (plan/plan spec))
(def decode (text/decoder wire))
(def encode (text/encoder wire))

(decode :shop.v1/money "{\"minorUnits\":\"45900\",\"currency\":\"BRL\"}")
;; => {:ok {:minor-units 45900 :currency "BRL"}}
(decode :shop.v1/money "{\"minor_units\":\"45900\",\"currency\":\"BRL\"}")
;; => {:error :wire/refused :path ["minor_units"] :reason :unknown-field}
```

Two things differ from what a proto library does. The bounds of the spec hold,
and an integer of 64 bits stays within the integers a double holds exactly
(2^53 - 1), so no language needs a second number type. And what a proto library
lets through is refused: a missing message or enum, `UNSPECIFIED`, a field under
its name in the proto file, null, an enum by number, an integer in the wrong
JSON kind, `"NaN"` and `"Infinity"` for a float, text that is no valid Unicode,
and objects and arrays that nest more than 100 deep. Of two equal keys in one
object the last counts, where some proto libraries refuse. What the writer makes is
proto3 JSON.

A level is one of the text. The writer also counts the empty lists and maps it
fills in, so a text of exactly 100 levels that leaves one out may be read and not
written back.

`(vectors/document wire)` is the JSON document for another language's codec, and
`(vectors/wrong cases answer)` names the cases it gets wrong. The answers come
from the plan and not from the reference codec, which is held to them too.

The codec has no limit on the length of a text, a key or a number. **How large a
body may be is the server's business, and it must set a limit in front of the
decoder.** The cost of a map whose keys collide by hash grows with the square of
their number: in the review of this form a map of 16384 such keys, a text of
557 kB, took 4 seconds on the JVM, and an ordinary one of that size 0.1.

The plan refuses a oneof, whether the spec makes it a choice (`:wire/sum`) or
leaves its arms as fields (`:wire/oneof`), an open record, bytes, a float of 32
bits, `Duration` and the wrapper types, an enum field narrowed by `in`, a map
with keys other than text, a pattern, a stream, bounds no value meets, and two
enum members or two fields whose names meet. `plan/refusals` has every reason.

`hive-domain.emit.wire.js` writes a plan as JavaScript or TypeScript, and
`hive-domain.emit.wire.python` as Python: the types, a strict codec and a client for
each service, and in Python a server too. Each is in the jar of its language, see
[modules/emit-js](../modules/emit-js/README.md) and
[modules/emit-python](../modules/emit-python/README.md). There are no Elm contracts.
`(plan/only wire [operation-id ..])` keeps what one program calls. A call crosses HTTP
as a unary call of the Connect protocol with JSON.

## Evidence bundle: `prove`

`clojure -M:domain prove [module]` writes `<module>.evidence.edn` under the
module's output directory. Correctness by construction: every status in it is a
claim about data in the same file, and `audit` recomputes each one.

| part | source | status it can give |
|---|---|---|
| certificates | the Ansatz kernel through hive-ansatz | `:proven` |
| `:model-checks` | TLC: verdict and distinct-state count | `:model-checked` (bounded) |
| `:mutants` | `hive-domain.mutate`: guard mutants no law refutes | none; unjustified survivors are failures |
| `:conformance` | a plain-data result, `hive-domain.conformance/entry` | `:tested`, or `:failed` with its replayable `:failure` |
| `:versions`, `:version-gaps` | pom.properties on the classpath; for `:hive-domain` the place its own code was loaded from: the Maven version of its jar, the sha of a git dependency, `RELEASE` for a checkout | a missing version says why |

Each runner is an injected port (`hive-domain.prove/gather`); the default wiring
resolves the real tool when it is on the classpath. A tool that is absent is
recorded under `:tools` as `{:status :unavailable :reason ...}`: never a pass.
A conformance result is `{:status :tested|:failed :seeds [...] :traces n
:steps n :failure {...}}`; seeds may be empty when traces are positive, a
`:failed` run is never `:tested`, and zero traces is the failure `:no-traces`.

`:failures` lists every failed or refused entry as `{:subject :reason}`. The
subject names a machine, law, transition and input, or a tool; the reason is one
of the set `hive-domain.failure/reasons`, such as `:kernel-refused`,
`:not-lowerable`, `:not-inductive`, `:assumes-unproven`, `:timeout`,
`:tlc-violation`, `:mutant-survived`, `:mutant-error` or `:tool-unavailable`. Neither
contains a run id, path, timestamp or generated name, so the same defect gives
the same pair on every run. A law that no machine lists and that the kernel did not
prove is there too, with the law alone as subject.

Invariants are proven together. Each step of a machine assumes the machine's
invariants, and one of them is `:proven` only when all its obligations are and
every invariant they assume is `:proven` too. When some fail, `prove` proves the
steps of the others again without those, until the ones left assume each other
alone. Each certificate records under `:assumes` what its proof used. At most
1000 obligations per machine are attempted again. `:retry-limit` in the module's
`domain-gen.edn`, or in the options of `proof/prove!`, sets another number; 0 turns
the retry off. An invariant left open by that limit says so under `:inductive`:
`:retry-stopped {:reason :retry-limit :limit .. :spent .. :needed ..}`. One that
fails when it is tried again keeps its earlier report, `:assumes-unproven`.

The retry starts from the invariants whose own obligations are all proven. When one
invariant uses an operator outside the kernel's fragment, such as `:mod`, every step that
assumes it is unsupported. Then nothing is tried again, and no invariant of that
machine is proven.

Every stage of a run has a time limit, in milliseconds, which `:limits` in the
module's `domain-gen.edn` changes (`{:limits {:prove 300000}}`); the names and
defaults are in `hive-domain.stage/default-limits`. An obligation past its limit
is open with reason `:timeout`, a model check past it is `:tlc-error`, and the
mutants of a machine are `:mutant-error`: none of them is a pass, and the bundle
is written with the rest. `prove` prints what timed out.

One model check runs at a time in a process. After one that ran past its limit, the
next starts when the threads of the first have ended. When they do not end in a few
seconds, the next check does not start and is `:tlc-error`, which is no pass. Prove
that module again. A TLC run that your application started itself in the same process
before the check is waited for in the same way, but is not stopped. Do not start one
while a check runs: TLC keeps its state in static fields, so the two disturb each
other, and at its end the check stops every TLC run that still goes on.

### Liveness proofs

A temporal law (`:liveness`, `:leads-to`, `:always-eventually`) is `:proven` only
when it has a `:variant`, an integer expression over the state. The rule is the
ranking rule of Manna and Pnueli, WF1 in TLA+. While the law waits for its
`:assert`, the variant is never below zero, no move raises it, and every helpful
move makes it smaller. So the wait ends.

```clojure
{:kind :liveness :params {:state :tank/state}
 :assert [:= [:get [:var :state] :m] 0]
 :variant [:get [:var :state] :m]
 :targets #{:recife}}
```

- **The kernel checks the steps, not the rule.** It proves one statement about the
  state for each part: the bound, that a helpful move is possible, and two for
  every move. That these give the temporal law is the published rule. It is not
  itself proven here.
- **The proof assumes a fairness, and the entry names it.** `:assumes-fairness` is
  machine id -> `{:strength :weak|:strong :of ..}`. Without `:fairness` in the machine it is
  `{:strength :weak :of :next}`: the machine goes on while it can, and every move
  has to help. With `:fairness`, one fair transition with one input has to help,
  and `:of` names it. `:helpful #{id}` chooses it. An entry that names no fairness
  is not `:proven`, and one that names another than the spec gives is
  `:unsupported`. A proof stamp carries the name too.
- The state must be a closed map of bounded integers, with every combination of
  values allowed. Another state leaves the law at `:model-checked`, and so does a
  variant that a state of the model refutes.
- A law whose `:when` never holds is not `:proven`.

`verify` rechecks the stored certificates through the kernel without search,
and fails on a spec-hash mismatch (`:stale`), an unsupported status, a bad
certificate or a recorded conformance failure. `evidence/run-verdict` checks no
certificate. For a bundle with a `:proven` entry that this process did not build it
answers `:replay-required`: call `verify`. A bundle written by 0.5.3 or older has
`:bundle/version` 1 and is `:stale`: run `prove` again.

What a certificate's artifact must pass (`hive-domain.tools/artifact-verdict`):
the CBOR file exists under its `sha256:` address and hashes to it, holds the
named theorem, that theorem's type is exactly the term the kernel elaborates
the certificate's `:params` and `:prop` to (binder names count), and the
kernel re-checks its proof. Beside the theorem the artifact may carry what
the kernel checks itself (definitions, inductive types with their
constructors and recursors, lemmas: a rules certificate defines the language
its rules are stated over), but no axiom, quotient primitive, or declaration
that is not safe (unsafe or partial). Every carried declaration's kernel Name
must be the one its printed form reads back to; a one-component dotted Name
or a numeric component is refused as `:artifact-name-not-canonical`. The
closure is walked by kernel Name, never through the printed form. A carried
declaration whose name the kernel environment
already holds must be identical to the resident one (kind, level params,
type, value, every record of an inductive block); otherwise the artifact
is refused, so a first artifact cannot squat a name a later one's statement
uses. The axiom closure of EVERY carried declaration, not only the theorem,
must stay within `propext`, `Quot.sound` and `Classical.choice`, because
all of them are installed. No two carried declarations may share a kernel
Name (`:artifact-duplicate-declaration`: a theorem named like an inductive
would otherwise ride in its block unchecked), and an inductive block holds
only its types, constructors and recursors (`:artifact-malformed-block`).
Nothing is installed unless the verdict is TRUE: every check is decided on a
copy of the kernel environment into which the kernel admitted the artifact,
and only then is that copy swapped in for the live environment it was taken
from (compare-and-set; `:artifact-env-changed` when the live environment
moved meanwhile). A refused artifact leaves the live environment exactly as
it was. The named theorem is always re-checked by the kernel from its own
proof term, as a copy under a fresh probe Name that must be absent from the
environment, whatever its level params and even when the environment
already holds it; a proof that reaches the theorem's own name (directly or
through another declaration) is refused.

**Trusted base.** Every other constant the kernel environment already holds
is trusted as it stands: a carried declaration identical to a resident one,
and any resident constant the proof cites, is not re-checked. So nothing may
install unchecked constants into the kernel environment of the JVM that runs
this gate. The `:test-kernel` alias pins hive-ansatz 0.1.9, whose
`persistence/import!` kernel-checks every declaration of a snapshot into a
scratch copy and installs all of them or none (a refusal names its reason
under `:refused` and leaves the environment unchanged), so it is no longer
such a channel. hive-ansatz 0.1.6 `import!` installs before it verifies:
do not put 0.1.6 on the gate's classpath.
The channels that remain are `ports/add-decl!` and any other direct write
to the kernel environment; nothing in the gate's JVM may call them on
untrusted bytes. Each failure is a named reason
(`:artifact-missing :artifact-hash-mismatch :artifact-unreadable
:artifact-theorem-absent :artifact-statement-unreadable
:artifact-statement-mismatch :artifact-duplicate-declaration
:artifact-name-not-canonical :artifact-extra-declarations
:artifact-theorem-unverified :artifact-redeclares-resident
:artifact-malformed-block :artifact-axiom-not-allowed :artifact-env-changed`),
never a pass.

**Without hive-ansatz and the Ansatz kernel on the classpath no artifact is
checked at all**: `tools/ansatz-ports` is nil, so `prove` refuses to run and
exits 1, and the `:ansatz` checker answers unavailable. Nothing is stamped
`:proven` on that path, and nothing about a stored artifact is verified.
Add the `:test-kernel` alias (or the two dependencies) to check them.

Refinement side-condition theorems are named
`refine_<12 hex of the decision>_<condition>`, so two decisions never share a
theorem name; bundles proven before that naming are stale and must be
re-proven.

Exit status. `prove` exits 0 only when every module's bundle passes the rule
`verify` applies (`evidence/run-verdict` answers `:verified`): no audit
finding, no failed conformance run, no failure other than an open obligation
(`:not-inductive`, `:assumes-unproven`, `:kernel-refused`, `:not-lowerable`),
and at least one entry `:proven`, `:model-checked` or `:tested`. A refuted law,
a TLC violation or a TLC run with no verdict, an absent tool and an unjustified
surviving mutant each exit 1; the last line printed names every failed module
with its verdict and failure reasons
(`FAILED caixa: failures {:tlc-violation 1}`), or reads `OK n module(s)
verified`. That line also says how many machine invariants are not `:proven`
(`; 20 of 27 machine invariants not proven`): a verified run may hold open
ones. When there are any, it ends with the number of laws whose premise never
holds and of premises that could not be judged (`; 1 laws are empty, 0 premises
not judged`). Declare `:assurance :proven` on a law to fail the run while it is open.

After that line, one line names each law without evidence, with the machines on
which it is open and the reason:

```text
NO EVIDENCE caixa: :caixa/total :nonlinear-product
```

The reason is why the law could not be stated to the kernel (`:nonlinear-product`
is a product of two variables), why the kernel did not prove it
(`:kernel-refused`, `:timeout`), `:vacuous-premise`, or `:nothing-checked-it` when
no tool was asked. For a temporal law `:variant-refuted` means that a state
refutes its `:variant`. An open law does not change the exit status. A law that a
tool refuted does: it is a failure, not an open law.

An invariant that machines list has an entry under each of these machines and one
under `:laws`. The one under a machine is `:proven` when the invariant holds in the
initial state and every step keeps it. The one under `:laws` has the weakest status
of those entries, and is `:failed` when a model check refuted the law on any
machine. So `:assurance :proven` accepts an invariant that is proven by induction on
every machine that lists it, also when it is false for a value that no machine
reaches. When the law is also proven for every value of its type, its entry names
that proof under `:certificate`. Only this proof counts for an operation that names
the law. The entry of an invariant that no machine lists is `:proven` by its own
certificate alone.

Monotone gate. `clojure -M:domain monotone <base> <candidate> [waivers]`
compares two revisions of one module's bundle
(`hive-domain.evidence.monotone/compare-bundles`) and exits 1 when a subject
established at the base (a law, a machine invariant or liveness law, or a
transition row reached `:tested` or stronger) is absent or weaker at the
candidate, by the order `evidence/strength` declares (`:proven` >
`:model-checked` > `:tested`). Adding a law or strengthening a status always
passes. A regression passes only when a waiver names it: an EDN vector of
`{:law id :reason "..."}` (or `{:subject {...} :reason "..."}`) rows that the
caller reads AT THE BASE revision and passes as the third file. A waiver is
never read from the candidate. Limit: the first run has no base, so there is
nothing to compare; the caller names the base explicitly (for example the
bundle at `origin/staging`), and the task has no default.

Surviving mutants. A guard mutant no law refutes is classified by
`mutate/classify`. It is `:equivalent` (class `:stutter-only`) when (1) the
explorations of the machine and of the mutant are both exhaustive within
`deadlock/exploration-limit`, (2) they reach the same states, (3) they have the
same moves between distinct states (self-loops ignored), and (4) no move of
either leaves the state domain; the two machines then behave the same up to
stuttering, so the bundle lists the mutant under `:equivalent` and it is no
failure. A guard that is the constant `true` has nothing to drop: its mutant is
the machine itself. It is `:equivalent` too, with class `:constant-true-guard`.
Any other survivor is `:unjustified`, a `:mutant-survived` failure, and fails
the run.

`prove` also makes one negate mutant for each transition with a guard: the guard
`g` becomes `[:not g]`. They are reported under `:negated`, classified the same
way (`:stutter-only` is the only `:equivalent` class there), and an unjustified
one is a `:mutant-survived` failure as well.

The mutant checker evaluates state invariants, liveness goals, dead ends,
domain exits, and the step laws (`:checked-on`) at every move the mutation adds.

```bash
# run the kernel, TLC and packaging tests instead of skipping them (3g heap)
clojure -J-Xmx3g -M:test:test-tla:test-kernel:test-build
```

The tests of `start!` for agents need the optional autonomous library, which the
main suite runs without: `scripts/autonomous-tests.sh`.

That whole run does not finish cold in one JVM in reasonable time. Run it in
two halves, `:kernel-fast` and `:kernel-slow` (`scripts/kernel-suite.sh`, one
cold JVM each, 3 GB of heap for the fast half and 2 GB for the slow one); their
measured wall time and heap are in
[doc/kernel-suite.md](kernel-suite.md).

To ship the bundle, list the module's output directory in `:src-dirs` of its
`version.edn` (`:src-dirs ["src-generated" "resources"]`); `clojure -T:build jar`
(hive-build) copies it to the jar root, where `<module>.evidence.edn` is a
resource. `evidence-package-test` checks that.

Published artifacts: `hive-ansatz` 0.1.9, `ansatz` 0.2.748 and `tla-edn` 0.33.0
are on Clojars.

## Prototype

The first fixture models the installments of a shop: `Money`, `ParcelaStatus`,
`Parcela`, `apply-payment`, its conservation law, and a `Parcela` state machine.
`examples/hive_domain/examples/todo.cljc` is a todo list (limit 2, ids never
reused) with generated invariants, step laws, defective twins and a TLC check
through recife.

The todo machine has 96 step laws. Each is a `:relation` law with
`:checked-on {:transition t}`. Its `:when` is every machine invariant and the
guard of `t`. A law's own preconditions sit in the claim:
`:assert [:implies precondition claim]`. Because each law carries
`:checked-on`, `check` tests its premise against the guard of `t` at every
state of the domain. A premise narrower than the guard is refused with
`:law-premise-narrower-than-guard` and a witness state. Before 0.3 the step
laws were `:invariant` laws with the preconditions in `:when`, so `check`
never compared them with the guard. The kernel statement is equivalent:
`(H ∧ G ∧ P) → C` before, `(H ∧ G) → (P → C)` now.

```clojure
(require '[hive-domain.core :as domain]
         '[hive-domain.examples.bazaar :as bazaar])

(def compiled (domain/compile-domain bazaar/spec))

((get-in compiled [:types :bazaar/parcela :runtime :validate])
 {:bazaar.parcela/due-cents 10000
  :bazaar.parcela/paid-cents 2500
  :bazaar.parcela/status :parcialmente-pago})
;; => true

(:report compiled)
;; Explicitly separates ready tests/proof obligations/model plans from proofs.
```

Run the JVM suite, including schema-generated property and contract facets:

```bash
clojure -J-Xmx3g -M:test
scripts/cljs-check.sh
```

`scripts/cljs-check.sh` compiles the ClojureScript smoke target (the
`:cljs-check` alias) cold, with its output directory removed and a fresh AOT
cache, because the compiler exits 0 on "Use of undeclared Var" and a namespace
it does not recompile prints no warning at all. It compiles with `:simple`
optimizations, so the Closure compiler reads the code too. A warning in this repository's
sources fails it, and a dependency warning fails it unless it is listed in
`scripts/cljs-known-dependency-warnings.txt` with the issue that tracks it. A
listed entry that no longer appears fails it too, so the list cannot rot.

**Heap.** Run the suite and any long-lived test REPL with `-Xmx3g`. A 2 GB
heap fills after several kernel suites (proof, evidence and lowering tests keep
compiled domains alive), so give a REPL at least 3 GB and run one REPL per
worktree. To run only one namespace, pass the test runner's `-n` flag:
`clojure -J-Xmx3g -M:test -n hive-domain.machine-test`; in a REPL started on
the `:test` alias, call `(clojure.test/run-tests 'hive-domain.machine-test)`.

Use sibling worktrees while co-developing Hive dependencies. The `:local` alias
lives in an untracked `local.deps.edn` (committed `deps.edn` stays
`:mvn/version`-only):

```clojure
{:aliases
 {:local
  {:extra-paths ["../hive-schemas/synth"]
   :override-deps
   {io.github.hive-agi/hive-spi     {:local/root "../hive-spi"}
    io.github.hive-agi/hive-schemas {:local/root "../hive-schemas"}
    io.github.hive-agi/hive-test    {:local/root "../hive-test"}}}}}
```

```bash
clojure -Sdeps "$(cat local.deps.edn)" -M:test:local
```

