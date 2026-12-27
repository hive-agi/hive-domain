# Changelog

All notable changes to hive-domain are recorded here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/). Versions are minted
by `.github/workflows/release.yml`: `VERSION` is a floor, and a push to main that
changes the library publishes patch+1 of the newest tag. So a version can exist
here that nobody wrote into `VERSION` by hand. Each entry below is dated by its
tag.

**Generated output.** Every release states whether code generated from an
**unchanged** proto changes, and lists the kinds of change. If your check
compares generated files with checked-in ones, upgrading means pin,
regenerate, then run the gates. Pinning alone is not enough.

## [0.5.3] - 2026-12-27

Code generated from an unchanged proto does not change.

### Breaking
- **A certificate counts only for the row it was made for.** Bundles that
  `prove` wrote need no new run. What is refused now:
  - `audit`, and with it `run-verdict`, `verify` and a proof stamp, supports a
    `:proven` law only by the certificate under the law's own id, and a
    `:proven` machine invariant only by obligations of that invariant on that
    machine.
  - Given the spec, `run-verdict`, `verify` and a proof stamp also state the
    theorem of every `:proven` law again. A certificate that states another one
    is `:unsupported`; `verify` used to answer `:certificate-failed` for it and
    still lists it under `:failed`.
  - A bundle has exactly the rows of its spec, each of the declared kind. A
    missing, an extra or a relabelled row is `:unsupported`. `:kind` is
    optional in the schema, and the row of a plain law without one is never
    `:proven`: a liveness law whose row lost its kind was proven by a
    certificate under its own id.
  - `evidence/bundle` and `proof/certificate-index` read a proof result only
    under the id it names as `:law`. A hand-made result needs that key.
- **A law id in a namespace that starts with `hive-domain.obligation.` is
  refused** by `check` as `:reserved-law-id`: the ids of generated obligations
  live there. A proof run refuses such a law too when an obligation has its id,
  whatever the `:targets` of the law. Rewrite: rename the law.

### Added
- **`examples/order`**: one `.proto` file with rules, and the code made from it in Go,
  TypeScript, Elm, Python and Clojure. `hive-domain.examples.order` writes the code, and
  a test compares it with the files in Git.
- `doc/tutorial.md`: hive-domain from Clojure, without a `.proto` file. This was the main
  part of the README.

### Changed
- **The README is shorter and starts from the `.proto` file.** It shows the generated
  code, safety and liveness laws, how hive-domain works with `protoc` and with our fork of
  `protoc-gen-clojure`, and a comparison with other tools.

### Documentation
- `evidence/run-verdict` is for a bundle the same process has just built. It
  checks no certificate, so an imported bundle needs `evidence/verify`. Without
  a spec it believes what a certificate states (`:prop`, `:assumes`), the
  `:obligations` an entry lists and the `:kind` of a plain law; a liveness law
  relabelled as an invariant is seen only against the spec.

## [0.5.2] - 2026-12-27

The first public version, on Clojars and GitHub. The versions below were
published in a private registry, and their history is not public. The code is that
of 0.5.1. Code generated from an unchanged proto does not change.

### Changed
- **The licence is MIT + No Capture License 1.1** (`LicenseRef-MITNC-1.1`). The
  source is available; it is not an OSI open source licence.
- The `deps.edn` files that `init` writes name no private registry.
- The jar holds the sources, not compiled classes.
- `hive-domain-emit-js`, `hive-domain-emit-elm` and `hive-domain-emit-python` are
  public too, from version 0.1.1.

## [0.5.1] - 2026-12-27

### Added
- **`io.github.hive-agi/hive-domain-emit-elm`**, a jar of its own from
  `modules/emit-elm`: an Elm 0.19 module that imports nothing, compiled with elm
  and run with node.
- **`io.github.hive-agi/hive-domain-emit-python`**, a jar of its own from
  `modules/emit-python`: one compiled machine as a Python module that imports the
  standard library only, frozen slotted dataclasses and enums, for Python 3.10 or
  later. The gate runs the text on `python3` against every exported case, the
  drawn cases outside the check scope, each invariant on its own and steps out of
  the state type, and the answer carries `:drawn`, `:exits` and `:checks`.

### Breaking
- **A transition whose `:state` is not its machine's type is refused, also
  without a law checked on it**. An invariant is
  proven over the machine's type. Through a transition with a wider type and a
  `:state-domain` of its own the machine reached states outside it, so an
  invariant false there kept `:proven`, and `run-verdict` on evidence without a
  model check answered `:verified`. `check` now answers
  `:transition-state-differs` at `[machine :transition id :state]`, with the
  `:transition`, the `:expected` type (the machine's) and the `:declared` one,
  and `compile-domain` and `prove` refuse the spec. A law `:checked-on` such a
  transition is still named too, at `[machine :law id :checked-on]`. The type
  ids are compared: a narrower type, and an alias of the machine's type, are
  refused as well. Rewrite: give the transition the machine's `:state`. If the
  machine does reach the wider states, widen the machine's type; if the
  transition was narrower, put that part in its `:guard`. Then run `prove`
  again. `compile-unchecked` runs no check and still lowers such a machine: do
  not rule on evidence made from it. A bundle that 0.4.11 stored for such a spec
  is not made stale: `run-verdict` on that bundle still answers what it did, so
  `check` the spec first.

  This closes the first known limit of 0.4.11. Code generated from an unchanged
  proto does not change: its machines and transitions have one type.

## [0.5.0] - 2026-12-26

**One breaking change**, in `hive-domain.compat`: it refuses pairs of contracts it
called compatible before. If you do not call it, upgrading is a change of the
version alone.

### Breaking
- **`hive-domain.compat` compares what passes between the two sides, not only
  their assertions**. It answered `:compatible?
  true`, with kernel proofs, for contracts that are not compatible: a caller
  that gives x in 0..3 to a provider that takes 0..1, or two required names
  mapped onto one provided name. Now
  - every parameter the caller gives must be a value of the provider's type.
    Where the caller's type is the wider one, the pre obligation has to show the
    difference from the caller's precondition; what no obligation can state
    (`:string` for an enum, a field that becomes required) is `:unsupported`
    with `:type-not-contained`. A provider parameter without a type takes any
    value; a caller's without one meets only such a parameter.
  - a contract may name the type of its result under `:output`, and the state it
    may change under `:frame`. A caller that names one asks the same of the
    provider (`:type-not-contained`, `:frame-not-contained`,
    `:frame-not-declared`).
  - a half is refused with its reason when two names are mapped onto one
    (`:names-mapped-together`), a parameter is on one side only
    (`:parameter-not-given`, `:parameter-not-taken`), the result shares its name
    with a parameter or has two names (`:parameter-named-like-the-result`,
    `:two-names-for-the-result`), or the result, an old value or a state
    variable is mapped onto something else (`:mapped-onto-another-kind`).
  - a name in the `:frame` of either side, or mapped onto one, and a name whose
    old value is read, is state and never the result. A state variable called
    `:result` is refused (`:state-named-like-the-result`): give it another name.
  - the names of a `:frame` are compared like all others, so two names mapped
    onto one are refused also when only the frame has them. Map each name to one
    of its own. An entry of the map that sends the result to something else is
    no longer ignored (`:mapped-onto-another-kind`): remove it.
  - a parameter that is also state is refused (`:parameter-is-state`): one in a
    `:frame`, or whose old value `:old/x` is read, on either side. The call may
    leave a value in it that the caller's type does not have. This also refuses
    pairs that fit, namely those where both sides give x one and the same type.
    The way out is to give the state a name of its own beside the parameter.
  - a parameter the caller does not type meets only one the provider does not
    type either, not even one of type `:any` (`:type-not-contained`). Declare the
    caller's type, `:any` if it is that.
  - two Malli forms are not read, so a pair that depends on them is refused with
    `:type-not-contained` unless both sides write the same form: `[:enum nil :a]`,
    where Malli takes the `nil` for missing properties and not for a member
    (write `[:enum :a nil]` or `[:maybe [:enum :a]]`), and a `:map` with a
    `:malli.core/default` entry (name its keys, or use one type on both sides).
  What has no type is read as an integer: a parameter neither side types, a
  result without `:output`, and every state variable, before the call and after
  it, because a contract has no place for its type. A type id that no `:types`
  table defines is read as an integer too. Such a pair is not refused, and its
  answer can be wrong when the values are not integers; the report now lists the
  ids under `:undefined-types`. Define them under `:types`. No evidence bundle or
  stamp of hive-domain holds a compatibility result.
  Migration: ask again for every pair you relied on; give the parameters of both
  sides the same names or a `:param-map`, and types under `:types`.

### Added
- **Core emitters by language.** `hive-domain.emit.web/render` and `emit!` write
  one compiled machine as a file of the language named by a keyword. A language is
  a value of `hive-domain.emit.web.port/ICoreEmitter`, and its jar names it in the
  resource `hive_domain/emitters.edn`. See `doc/core-emitters.md`.
- **`:cljc`** in this library: a namespace that requires nothing. Before a file is
  written, this JVM runs the text against every exported case, a sample of cases
  outside the check scope, each invariant on its own, steps out of the state type
  and values outside every type. The guide says what such a sample misses.
- **`io.github.hive-agi/hive-domain-emit-js`**, a jar of its own from
  `modules/emit-js`: an ES module as JavaScript with JSDoc types or as TypeScript,
  run with node and deno, and with bun where there is one.

Generated output of the existing emitters: unchanged.

## [0.4.11] - 2026-12-25

**A patch by its number only: this version breaks callers.** Several faults let a
FALSE law end as `:proven`, `:model-checked` or `:verified`. They are fixed, and
evidence made by an earlier version no longer counts. To upgrade:

1. Pin the version, regenerate, and expect a one-line diff in each generated
   native `protocols.cljc`.
2. Run the `prove` task of every module again and commit the new
   `*.evidence.edn`. Until then a bundle reads `:stale`, `run-verdict` answers
   `:assurance-stale`, and a stamp is `:unproven`.
3. A law that is refused now is not thereby false. Each entry under Breaking
   names its reason and the rewrite.

**Known limits.** These can still give a wrong answer, and a later patch closes
them:

- An invariant that is false at a reachable state keeps `:proven` when a
  transition declares a wider `:state` than its machine. `prove` exits 1, but
  `run-verdict`, called as a library on evidence without a model check, answers
  `:verified`. Until then give every transition the `:state` of its machine.
- A law `:checked-on` a transition of one machine and also listed under the
  `:invariants` or `:liveness` of another machine keeps `:proven` although it is
  false there, with the same two answers. Until then do not list such a law at a
  second machine.
- `hive-domain.compat` answers `:compatible? true`, with kernel proofs, for some
  pairs of contracts that do not fit, because it does not compare the types of
  the two sides. Do not read its answer as a proof.

### Breaking
- **The name of a law's parameter no longer decides its verdict.** The
  model-check source bound a law's state only as `:state`. Under any other
  name (`:params {:s :door/state}`) it read nil in every state, so a FALSE
  liveness law, or a false invariant whose premise is not met at the initial
  state, passed TLC and was stamped `:model-checked`. A parameter is now bound
  by its role, at each use of the law, and one that has no single role is
  refused at `[machine :law id :params]` with its `:parameters` and `:roles`:
  - An invariant or liveness law of any kind has one role, the state. Its one
    parameter of the machine's state type may have any name; `normalize` calls
    it `:state`. Two of them, or one beside a `:state` the law reads
    undeclared, is `:law-parameter-ambiguous`. Rewrite: keep one parameter.
  - A law `:checked-on` a transition has two roles, the state and the input.
    When their types differ, one parameter of each type may have any name; two
    of one type is `:law-parameter-ambiguous`. When the state and the input
    have ONE type, only the names `:state` and `:input` tell them apart, and
    any other name is `:law-parameter-ambiguous`: such a parameter used to
    read the state, so a false law about the input could be certified.
    Rewrite: call them `:state` and `:input`.
  - The type a law declares for a role must be the type at its use: the
    machine's state, the transition's input, the method's argument or output.
    Another one is `:law-param-type-differs`, with the `:law`, the `:role`, the
    `:expected` and the `:declared` type (`:expected` is nil for an argument the
    method does not have). A law declared over a narrower type was proven for
    those values alone and stamped `:proven` where others occur. The two must
    be the same type id: a subtype, a type with an equal schema under another
    id and an alias of the type are refused too. Rewrite: declare the type of
    the use, and state a law about a part of the values as `[:implies p q]` in
    its `:assert`. A `:when` serves too, but not in a law `:checked-on` a
    transition when it is narrower than the guard: that is still
    `:law-premise-narrower-than-guard`.
  - Four kinds of TRUE law are refused by these rules as well:
    - An invariant or liveness law that machines of different state types list
      cannot declare its state: whichever type it names is
      `:law-param-type-differs` at the other machine. Rewrite: `:params {}`,
      and read the state as `:state`. An invariant written so reaches only
      `:model-checked`, so with `:assurance :proven` the `prove` run exits 1.
      Give each machine a law of its own there: each is `:proven`.
    - A law `:checked-on` a transition id that machines of different state types
      share cannot declare its state either, for the same reason. Rewrite:
      `:params {}`, which is `:proven` for a law over integers. A law over an
      enum field stays `:unproven` that way. Give each machine a law and a
      transition id of its own there: each is `:proven`.
    - A law `:checked-on` a transition with a further parameter, such as
      `{:k :door/level}`, meant for every value of its type. A step binds no
      such name, so it is `:unknown-variable`. Rewrite: bind it in the
      `:assert`, for the integers 0 to 3 as `[:every [:k 0 4] ...]` (the end is
      not included). A type without an upper bound, such as `[:int {:min 0}]`,
      has no end to write there. Such a law can be `:proven` as a plain law
      without `:checked-on`, but then it is no longer tied to the step.
    - A law `:checked-on` a transition whose `:state` is narrower than the
      machine's, although the law is true at each step of that transition. It is
      `:transition-state-differs`; the rule and the rewrite are below.
  - A name the law reads and does not declare has the type of each use, and the
    theorem covers the values of all of them: every method that names the law
    and the transition in every machine that declares it. Before, the methods
    alone gave the bounds, so a law false at a step could be `:proven`. Such a
    law is now `:unproven`. The kernel is asked about every value of those
    types, so a law that holds at each step only because of the guard stays
    `:unproven` too, unless its `:assert` says so: `[:implies guard ...]`.
  - A law `:checked-on` a transition whose `:state` is not the machine's type is
    refused at `[machine :law id :checked-on]` with `:transition-state-differs`,
    the `:transition`, the `:expected` type (the machine's) and the `:declared`
    one. The transition fires at every state of the machine, so with a narrower
    type a law false at a reachable step could be `:proven`. The same type id is
    asked for, as above. Rewrite: give the transition the machine's `:state`,
    put the narrower part in its `:guard`, and write the law's `:assert` as
    `[:implies guard ...]`. The guard alone leaves the law `:unproven`. The
    guard-redundancy obligations of such a transition are `:unsupported` with
    the same reason. Without a law checked on it the transition is accepted as
    before, and no step of an invariant is proven over it.
  - A transition whose `:state` names no declared type is `:unknown-type` at
    `[machine :transition id :state]`, as its `:input` already was. It passed
    `check`, also with a misspelt field in a law.
  - A law a method names may read only what the method binds: `:input`,
    `:output`, `:args` and its `:argN`. Another name, the `:state` of a machine
    included, is `:unknown-variable` at `[:law id :when]` or `[:law id
    :assert]`, with the `:operation`. The method's relation was false of every
    call of such a law, which could be `:proven` all the same. Rewrite: give
    the operation a law of its own.
  - A law that an operation names and a machine uses is kept as written, for
    the method reads its own names. `:output`, `:args` and `:argN` mean nothing
    on a transition, so a law that reads one there is `:unknown-variable`, and
    an alias of `:state` or `:input` is `:law-parameter-shared`. Rewrite: split
    the law in two, or use the names of the roles.
  - A variable nothing binds is refused: by `check` as `:unknown-variable`,
    naming the law, and by the model-check source as `:unbound-variable`.
    A law that reads `:input` outside a transition is one. Rewrite: read the
    state as `:state`, or declare the parameter with the state type.
  A proto machine whose state domain is `:invariant-states` reads its
  invariants the same way. The spec hash changes for a spec whose state
  parameter had another name, so its evidence reads `:stale` until `prove` runs
  again: re-check such laws, their old stamp may be wrong. Code generated from
  an unchanged proto does not change.
- **A machine invariant is `:proven` only together with every invariant its
  step assumes**. Each step is proven with all
  invariants of the machine as hypotheses. The report never asked whether those
  were proven themselves, so a FALSE invariant could be stamped `:proven` beside
  one that is not inductive. An invariant whose own obligations are all proven
  but which rests on an unproven one is now `:open` with `:assumes-unproven`
  naming the cause. Every inductive certificate records the invariants it
  `:assumes`. `audit` recomputes the rule from that record and believes it;
  `verify`, `run-verdict` with a spec, and the `defmachine` stamp compare the
  record with the theorem the spec declares. `audit` alone, and `run-verdict`
  without a spec, still accept a bundle whose record was edited: rule on a
  bundle read from a file with `verify`. Siblings are not dropped and tried
  again, so an invariant that is provable without its open sibling is `:open`
  too, one the solver ran out of budget on included: every machine invariant of
  the todo example is open for that reason. A `prove` run prints why each one
  is; its entry and its row under `:failures` have the reason
  `:assumes-unproven`, the entry with the siblings beside it, where they had
  none and `:not-inductive`. Open invariants leave a run verified, so its last
  line counts them: `OK 1 module(s) verified; 27 of 27 machine invariants not
  proven`. An invariant whose premise can never hold (`:vacuous-premises`) is not
  assumed at all, so it keeps no sibling open; one whose premise is unknown is.
- **Evidence made by another lowering is stale, and every module has to be
  proven again**. The lowering below could prove false laws, so a
  stored `:proven` of the old one means nothing. A bundle now records
  `:lowering/version` (4), and so does a `defmachine` or `defproven` stamp.
  Versions 2 and 3 were never released, and both could prove a false law. A
  bundle with another version or none still reads and conforms, but is `:stale`
  for `status` and `verify`, `:assurance-stale` for `run-verdict` with or
  without a spec, gives an `:unproven` stamp, and is refused by `defrefined`
  with `:stamps-stale`. This holds for machine invariants, plain laws and
  functions alike. Migration: run the `prove` task of each module again and
  commit the new `*.evidence.edn`. A law that is no longer `:proven` is not
  thereby false: it may also be one the lowering now refuses, or a true
  invariant beside an open one. `evidence.monotone/compare-bundles` lists every
  such law under `:justified` with the reason `monotone/older-lowering`
  ("made under an older lowering version"),
  whatever the cause, and asks for no waiver: read that list once. A
  `:model-checked` status of an older lowering is set aside in the same way,
  also when the law is `:failed` now, for the model checker was given the same
  wrong laws. What was `:tested` must still hold; a law that is gone, or that
  was `:proven` and is `:failed` now, is still a loss, and so is a transition
  that fails for a surviving mutant.
- **Obligation ids changed**. They joined other ids with dots, so
  two transitions, invariants or machines could share one, the later replaced
  the earlier, and a failing step never reached the kernel. An id is now
  `:hive-domain.obligation.inductive.<machine>.<invariant>/<step>` with each
  part escaped, and two obligations under one id throw. Do not build these ids
  by hand; `lower.inductive/obligation-id` gives them.
- **An obligation the kernel would read as a statement about other values is
  refused**. The lowering quantifies every path over the integers,
  inside the bounds of the machine's state type. A transition declared over
  another `:state` type is now `:unsupported` with `:transition-state-differs`.
  A law, step, refinement, compatibility or guard-redundancy obligation is
  `:unsupported` with `:path-not-an-integer` when it reads a path whose type is
  not known to hold integers alone, or members of an enum the law is lowered
  with: a float, an `:any`, an optional or undeclared field, `:args`, an input
  whose transition declares a float, or an enum of doubles. Such laws could be
  stamped `:proven` while false.
- **A type with a Malli `:registry` of its own is refused**.
  `check` answers `{:kind :type :subject [:type id] :reason
  :type-with-own-registry :path [...]}` for a `:registry` at any depth of any
  domain type, so `compile-domain` refuses the spec. Under a local registry a
  name such as `:s/small` or `:nat-int` may mean another type than the domain's
  or Malli's, and the lowering read it as theirs: a false invariant could be
  `:proven`, with `verify` ok. The hole is older than this release: evidence made
  before lowering version 2 may be false for such types. An obligation over one
  that comes without `check` (`compile-unchecked`, a compatibility contract, a
  refinement triple) is `:unsupported` with the same reason. Migration: declare
  the local types under `:types` with ids of their own.
- **The `:ansatz` checker says what its answer rests on**. A
  request for a part of a machine could answer `:ok? true` for a false
  invariant. When a proven step assumes an invariant that the same request does
  not prove whole, the answer is `:not-proven`, `:ok? false`, and names it
  under `:assumes-unproven`.
- **A law premise that can never hold is no longer accepted in silence**
  (#178). It applies to every law kind with a `:when`: invariant, liveness,
  relation (with or without `:checked-on`), leads-to, always-eventually.
  - `check` refuses a `:when` that is `nil`, `false`, `[:literal nil]` or
    `[:literal false]`: `{:kind :law :subject [:law id :when] :reason
    :premise-never-holds}`. Before, a spec with one could compile.
  - A premise that evaluation finds true under no valuation of its finite
    types, such as `[:and p [:not p]]`, is named under the new key
    `:vacuous-premises` of `check` and of the compile report, and under the
    machine's. The check stays valid, but the law's proof obligations are
    refused with `:vacuous-premise` and a test or model check of it is not
    counted, so its evidence stays `:unproven`.
  - A premise not seen to hold where not every valuation could be evaluated
    (no finite enumeration, a variable without a type, a valuation that
    raises) is named under `:unknown-premises` with the reason, and keeps its
    evidence. All premises of one spec share 100000 valuations per call, the
    smallest asked first; what is left over is unknown with `:budget`.
  - A law that is not `:checked-on` is judged at every state its machine can
    be in: the machine's `:state-domain`, every transition's, and `:initial`.
  - A law vacuous on one machine gets no `:tested` on that machine.
  Migration: write the premise you meant, or drop the `:when` to enforce the
  law everywhere.
- **An undeclared dead end of an exhaustive exploration fails `check`**.
  `check` now answers `:errors` with one
  `{:kind :undeclared-dead-end :subject [machine :dead-end] :states [...]
  :exhaustive? true :explored n :limit n}` per machine whose reachable dead
  ends are not covered by `:terminal`, so `:valid?` is false and
  `compile-domain` refuses the spec. One found by an exploration
  `:exploration-limit` cut short is the same entry with `:exhaustive? false`
  under the new `:warnings` key, and does not fail the check. `:valid?` is
  still true exactly when `:errors` is empty. Migration: declare `:terminal`
  on a machine that may stop, or explore it with a bound it fits in.
- **A kernel refusal is `:rejected`, no longer `:error`** (#149). When the
  prover refuses a proof, the obligation is `:status :rejected :reason
  :kernel-refused`, and the prover's message stays as a top-level `:error`
  string. On the raw `:prove` path it is `:refused`. `:status :error` now means
  only that a resource stopped the run, and `:reason` names which one:
  `:kernel-error`, `:solver-budget` or `:timeout`. The new namespace
  `hive-domain.resource` classifies a throw or a prover message as
  `{:cause :failure :resource :limit :raise :message}`. Its text patterns are
  anchored to the prover's own phrasing, so a law whose name contains
  "timeout" is not read as a timeout. In evidence, an errored obligation is
  `:unproven` with its `:reason`, never `:failed`. Migration: a consumer that
  matched `:error` for a false or unclosable law must match `:rejected`.
- `tools/artifact-verdict` no longer reads an OutOfMemoryError or a
  StackOverflowError in the re-check as "the proof does not re-check" (#149).
  It answers `:artifact-resource-exhausted`, a map with `:cause`, `:resource`,
  `:limit` and `:raise`. That is still a refusal, and the verdict never becomes
  TRUE. A real kernel refusal still answers `:artifact-theorem-unverified`.

### Added
- Guard-mutant classification (narrowed
  2026-12-19):
  - `mutate/conjuncts` and `mutate/without-conjunct` are public, pinned by
    `hive-domain.mutate-negate-test`.
  - `hive-domain.mutate.negate`: `negate-mutants` disables each transition
    (`[:not guard]`), and `classify` names a drop of a constant-`true` guard
    `:equivalent :constant-true-guard` instead of a stutter verdict.
    `prove/mutants` reports the negate half under `:negated`, and a negate
    survivor is a `:mutant-survived` failure beside the drop survivors.
  - `hive-domain.mutate.redundancy`: the `:guard-redundancy` kernel obligation
    (form 1), `forall state, input: Inv AND rest IMPLIES c` for conjunct `c` of
    a guard, `:kind :guard-redundancy`, subject `[machine transition index]`;
    `obligations` and `discharge` through any `proof/attempt` backend. The
    invariant set used is recorded on the obligation.
  - `hive-domain.mutate.domain`: each guard mutant is judged over its OWN
    reachable domain, explored on the finite domain of the state type
    (`state-domain/finite-domain`) and re-homed to the states it reaches; a
    truncated own exploration is `:unproven`. A type with no finite domain
    keeps the declared domain.
  - A machine stamp carries the mutant mark (`machine/proof-stamp` :mutants:
    `{:killed n :survived [{:transition :dropped :class}]}` plus `:negated`)
    beside its proven laws, so a law entry is never read `:proven` beside an
    unmentioned survivor.
- `hive-domain.evidence.monotone` (#159). `compare-bundles` takes a base
  bundle, a candidate bundle and waivers, and answers `{:ok? :lost
  :justified}`. A law, invariant, liveness entry or transition row that the
  base established (`:tested` or stronger) must not weaken or disappear in the
  candidate, unless a waiver read AT THE BASE names it with a reason. A waiver
  typed inside the candidate is ignored. The task is
  `clojure -M:domain monotone <base> <candidate> [waivers]`, which exits 1 on
  an unwaived loss. `evidence/strength` declares the status order once. No
  CI workflow calls the task yet.
- The mutant checker reads step laws (#158). A compiled machine carries
  `:relations` when a `:relation` law is `:checked-on` one of its transitions;
  machines with no step law are unchanged. `mutate/check-mutant` reads every
  move the mutation ADDED against those laws. A broken law kills the mutant,
  with the witness `{:kind :relation :law :state :step}` that the certificate
  writes. `mutate/unjustified` uses this check by default.
- `check-machine` (#155):
  - The new `:terminal-coverage` row refuses a `:terminal` that holds at every
    reachable state of a machine that moves (`:terminal-covers-every-state`).
  - A `:steps` unit that raises an Error is a `:check-raised-error` refusal
    naming the check, the error class and the message, so the domain fails
    closed. A VirtualMachineError still propagates.
- `emit.recife` refuses a domain above `chunk-def-limit` (1200 chunk defs;
  1237 was measured to compile) with `:reason :domain-too-large` and the
  machine's name (#156). Before, the emitted namespace failed to compile.
- Strict mode for `check-machine` (#161), opt in with `core/check`'s closed
  boolean option `:strict?` (or `check-machine/strict`). The row
  `:next-in-state-type` requires every enabled step from a reachable state, or
  from a state that keeps every invariant, to land in the machine's state
  type. Without it, `transition/step` disables such a step silently and
  `check` only counts it under `:implicitly-disabled`. In strict mode the first
  such step of each transition is refused as `:next-state-outside-type`, naming
  the transition, state, input, offending next state, whether the state is
  reachable, and the type's explanation. The default table is unchanged.
- A valid `core/check` result carries `:exploration` (#161): `{:status
  :complete}`, or `{:status :partial}` naming the machines the exploration
  limit cut short (`:incomplete`) and the machines with transitions that could
  not be explored (`:not-explored`). A bounded check never reads as a full
  pass. `:valid?` is unchanged.
- Expected violations (#162). A machine may declare under `:expect` a law of
  its own that the model violates on purpose, `{law-id {:verdict :violated
  :reason "..."}}`. A found violation stays `:failed`, and is reported as
  `:expected-violation`, which `verify` does not count against the module. A
  declared violation that is not found is `:expected-violation-missing` and
  fails it. `verify` and `run-verdict` re-derive every `:expected` record from
  the spec, so a bundle cannot add or drop one by hand. `core/check` refuses an
  `:expect` naming a law the machine does not check.
- `protojure/reader` and `writer` translate the members of a oneof, which
  Protojure nests under the oneof's name, and enum aliases. Every name of an
  aliased number reads as the first declared value the spec admits and is
  written under the last declared name, the only one Protojure's writer accepts.
  Before, a oneof passed through and the schema refused it. **Values change for
  an aliased enum**: with `ROUTE_ROAD = 1; ROUTE_TRUCK = 1;`, `:route-road` read
  as `:truck` and now reads as `:road`; `:route-truck` passed through and was
  refused, and now reads as `:road` too. The new alias `:test-protojure` sends
  generated values through a real Protojure runtime. Generated output is
  unchanged.

### Fixed
- `hive-domain.values/values` refuses a `:multi` with a `:malli.core/default`
  branch (`:reason :multi-default`). It listed the values of that branch with
  the key `:malli.core/default` as their dispatch value, which the type does
  not hold (#178).
- A law's `:when` and `:assert` and a transition's `:guard` are present when
  the key is there, whatever the value (#178). `nil` and `false` are
  expressions that never hold, not missing ones. The new namespace
  `hive-domain.declared` decides it once and every reader asks there:
  - `check` refuses a `:checked-on` law whose `:when` is `nil`
    (`:law-premise-narrower-than-guard`) and an invariant whose `:assert` is
    `nil` (`:initial-violates-invariant`). Both passed before.
  - The certificate reads `:when nil` as compilation does, and a transition
    without a guard is written without one.
  - `certificate/regenerate!`, `check!` and `compare!` run `core/check` on the
    spec first and throw `:hive-domain/invalid` with its `:errors`. Before, a
    spec `check` refuses could get a certificate and pass the gate.
  - `case-export/refusal-of` names the refusal of a guard that is `false` or
    `nil`, and `state-validity` reads a declared invariant under its `:when`.
  - The negate mutant of a `nil` guard is enabled; a transition that declares
    no guard has no negate mutant.
  - The `:invariant-states` state domain of a proto machine honours `:when`,
    and an invariant that faults at a state no longer keeps it.
  - An inductive step over a `nil` guard is `:unsupported`; the guard was
    dropped from its hypotheses before.
  - A refinement contract or triple whose `:result` is `false` or `nil` has
    that result.
- `protojure/reader` reads a map field without entries, which Protojure decodes
  as `[]`, as `{}`. Before, the schema refused every message whose map field was
  empty.
- `protojure/reader` and `writer` translate a field whose proto name is not
  lower_snake_case. Protojure keeps the case and every underscore (`userId` is
  `:userId`, `a__b` is `:a--b`), the DomainSpec's key is kebab-case. Before, a
  message with such a field was refused.
- `[:in v coll]` searches a sequential collection for an element (#157).
  Before, `contains?` read a vector's integer indexes, so a law guarded by
  membership in a vector was vacuous. The lowerings still accept only a set
  literal for `:in`.
- An invariant's `:when` is honoured at `:initial` too (#155):
  `:initial-violates-invariant` fires only where `:when` holds, and the refusal
  carries the `:when`.
- protovalidate (#153):
  - Every record of a `buf.validate` option is merged, as protobuf merges a
    message field. protoc 22.5 and older write one record per dotted option, and
    the second one was dropped. `refinement_contract` is merged the same way.
  - uint64 length rules read unsigned.
  - float and double `in`, `not_in` and `example` read every value, and
    bytes rules have their own readers.
- `emit.tla` resolves the named domain types a state schema references before
  it enumerates the schema (#156). caixa renders, and TLC checks it.
  `state-domain/resolve-state-schema` is now public.
- Generated protocols (#156): `class-name?` reads Clojure's default imports, so
  `Type`, `Method`, `Array` and `Writer` are ordinary service names again. A
  blank name, a literal name (`nil`, `true`, `false`) and an `ns` or `in-ns`
  service name are refused with a typed reason instead of failing at load.

### Deprecated
- `domain_schema` prints ONE line to stderr per descriptor->domain run (#153).
  The line names every `Message.field` that carries the option and says where
  the constraint goes instead. 0.5.0 refuses the option. Generated output is
  unchanged.

### Performance
- An exploration builds each transition's domain index once (#152). On the
  1600-state grid, undeclared-dead-ends went from 9.7 s to 1.0 s, and
  compile-domain of outbound from 2.5 s to 1.4 s. `compile-predicate`
  validates the expression once, so a call went from 16-20 µs to 8-11 µs.
- `lower.ansatz` closes a goal that is syntactically equal to a hypothesis in
  its scope with `exact hN` instead of `omega` (#151), and the kernel still
  re-checks the term. Outbound's 56 framed obligations went from 58.7 s to
  14.1 s in total.

### Documentation
- The README is new, for a reader who has never seen hive. Its long text is now
  `doc/reference.md`, and its release notes are in this file, under the version
  they belong to. Five small examples are new under `examples/`. A test compares
  every source and output the README shows with the examples.

### Changed
- `prove` claims less from what it did not check (#162). A bundle built by a
  previous version may now read weaker:
  - `prove/gather` bounds supplied data to the ids the artifact declares:
    model-check, mutant and conformance entries of declared machines only,
    tests of declared laws only, and a model check claims only its machine's
    own laws. When a `:model-check` port runs, supplied `:model-checks` are
    dropped, so a run with no verdict is never covered by supplied data.
  - A run cut by `:tlc-args` (`-simulate`, `-depth`, `-generate`) is recorded
    as bounded, and a bounded run no longer stamps `:model-checked`.
  - A re-check that gives no verdict, throws, or finds a violation no law owns
    leaves a failure pair (`:tlc-error` or `:tlc-violation`) instead of
    vanishing.
  - An unattributed violation keeps only the component name, so a bundle reads
    the same on a re-run, and the lowered ModelSpec names its machine.
- The outbound example (#150) gains the law
  `:outbound/ended-reserves-no-attempt` and the state field
  `:attempts-at-status`. The law kills the retry guard mutant, its one
  `:unjustified` survivor, and `retry-after-end-spec` is the defect twin. Both
  laws are stated positively over the live statuses, so the kernel proves them:
  all 98 obligations prove, and retry.1's proof term went from 194 MB to
  488 KB. Kernel certificates went from 84 to 98.
- **Generated output changes.** The ns form of a generated native
  `protocols.cljc` closes on its last clause again: `")` on the docstring line,
  or after the `(:refer-clojure :exclude [...])` line. Since b59f521 (0.4.0) it
  had closed with a `)` alone on the next line. The source is reformatted, the
  behaviour is the same. Every consumer sees a one-line diff in each
  generated `protocols.cljc`.
- The case-export header's `:hive-domain-version` is read from the running
  jar's own `pom.properties` (new `hive-domain.version`), not a hand-pinned
  literal. A patch the release run mints by itself now names itself. The
  literal said `0.4.0` from 0.4.0 through 0.4.10. From a source checkout
  (`:local/root`) the header says `"RELEASE"`.
- `certificate/check!` docstring: one waiver (`:require-mutants? false`) turns
  off two checks, the mutant evidence and the count pin. An explicit `:expect`
  beside it is still compared.

### CI
- The `^:kernel` tests (`scripts/kernel-tests.sh`, one list) now run in all three
  gates: `test.yml` (pull requests), `staging-gate.yml` (push to staging) and
  `release.yml` (before Deploy).
- A kernel test that finds no kernel calls `hive-domain.kernel-skip/skip!`.
  When the kernel jars are on the classpath, or `-Dhive.domain.kernel=required`
  is set, that call reports a test FAILURE. A skip can no longer get past a
  text grep (the old guard missed an indented `SKIP` line, or one glued to
  earlier output).

## [0.4.10] - 2026-12-15
### Added
- Certificates read declared step laws (`:relation :checked-on`) and kill
  guard mutants that break them.
- Complexity ratchet gate (`clojure -M:ratchet`): no new function over budget,
  and no listed number moves without a baseline update.

## [0.4.9] - 2026-12-14
### Changed
- The evidence `MutantReport` carries `mutate/classify`'s `:refusal`.

## [0.4.8] - 2026-12-14
### Changed
- hive-ansatz 0.1.6 -> 0.1.7 (`import!` verifies before it installs).
- `tools/artifact-verdict` is tighter. It always re-checks the main theorem.
  It refuses duplicate or non-canonical declaration names, partial
  declarations, and a carried declaration that redeclares a resident name or
  rests on a foreign axiom. It walks the axiom closure by kernel Name. It
  allows kernel-checked definitions and inductives beside the theorem, but
  still refuses any axiom. It installs only after a TRUE verdict.

## [0.4.7] - 2026-12-14
### Added
- Typed refinement trees carried from proto; the handover operation is proven.
### Changed
- The proto refinement vocabulary is opt-in and vendored in the scaffold.
- `hive/domain/v1` files stay in the metadata, out of the types.
- `mutate/classify` explores a certificate view over its machine-level state
  domain, and refuses a vacuous original.

## [0.4.6] - 2026-12-14
### Added
- Bootstrap: stamp and bundle currency decisions through `defrefined`.
### Fixed
- `emit.recife` keeps machine state under `:hive-domain/state` without fairness.
- Bootstrap bundles and certificates are kept out of the library jar.
- `checker/ansatz` filters obligations by machine and property before discharge.

## [0.4.5] - 2026-12-10
### Changed
- `tools/artifact-verdict` refuses an artifact that has extra declarations, or
  a theorem resting on an axiom outside the allowlist.

## [0.4.4] - 2026-12-10
### Breaking
- `certificate/check!` requires `:expect` (the pinned mutant counts). A
  certificate that otherwise checks but carries no `:expect` fails the gate as
  `expect-absent`, and the failure prints the counts to pin. A partial
  `:expect` such as `{:killed k}` is compared on the key it names.
  `:require-mutants? false` waives both the mutant evidence and the pin.
### Added
- **Constants past `Long`.** A law may fold past `Long/MAX_VALUE`
  (`[:+ Long/MAX_VALUE 1]` is `2^63`), and a schema may bound a path past it.
  Such a constant lowers to an exact integer and proves: the kernel reads the
  `N`-suffixed numeral on its digits, while a constant a `Long` holds stays a
  plain numeral. `hive-domain.expr/evaluate` still folds with overflowing
  operators, so a law that folds two `Long`s past the range lowers and proves
  even though the host predicate raises.
- The `:size` of an `:enumeration-limit` refusal is counted in arbitrary
  precision: a product past `Long/MAX_VALUE` is reported as a BigInt, never
  wrapped.
### Changed
- `expr/evaluate` and `lower.tla/expression*` dispatch through operator tables.
  The evaluator, TLA+ and Ansatz tables answer every operator.
- `lower.ansatz` states a constant past Long as an exact numeral.
### CI
- The `^:kernel` artifact statement tests run with hive-ansatz and Ansatz.

## [0.4.3] - 2026-12-10
### Fixed
- A proof artifact is bound to its statement, not its theorem name. `:params`
  are bound too. `artifact-verdict` never throws.
- Malformed certificate and value check input answers a named reason instead
  of throwing.
- A rules proof counts only when it is hive-ansatz's certificate. Stamps name
  the trusted function.

## [0.4.2] - 2026-12-09
### Changed
- The certificate gate requires mutant evidence, compares the machine id and
  pins every soundness guard.
- Refine: a lowered call applies its contract's frame writes. The check domain
  must be adequate, and a proven tree needs proven rules.
### Fixed
- `check` reads a bare `:map` child as the type it names.

## [0.4.1] - 2026-12-09
### Added
- Checkable certificate for the finite model check of one machine, with gate
  and nightly entry points.
- Go emitter: a standard-library Go gate (parse, gofmt, type-check, run the
  generated test) runs before writing. 33 named refusals.
### Fixed
- case-export explores the closure over every input of every transition.

## [0.4.0] - 2026-12-07
### Changed
- **Generated output changes** against 0.3.3 for an unchanged proto, in two
  kinds:
  - A (DomainSpec maps): `:proto/services []` is no longer emitted when a
    module has no service (29a5a85, "services metadata stays additive"). An
    absent key reads as the empty vector.
  - B (native `protocols.cljc`): `(defprotocol` is emitted as
    `(clojure.core/defprotocol` (b59f521, "qualify defprotocol"). In the same
    files the ns form's closing `)` moved onto a line of its own. Fixed in
    [Unreleased].
- protovalidate rules: string `min_len`/`max_len` are read as uint64, and a
  length past a long is refused. sint values are read as zigzag and uint64 as
  unsigned. `required` on a held oneof arm is checked only where the oneof is
  a sum.
### Fixed
- `hive-domain.examples.refine` moved under `src`, so the published jar
  compiles.

## [0.3.0] - 2026-12-04

The section names in quotes are in `doc/reference.md`.

### Breaking
- `:terminates?` is removed. A spec that carries it is refused by name
  (`:terminates-removed`). Declare `:terminal` instead.
- The deadlock check is always on. The model spec the recife lowering emits
  carries `:opts {:no-deadlock false}`, which overrides the port default
  `:no-deadlock true`. The hive-test stateful invariant
  `:hive-domain/no-undeclared-dead-end` fails a machine that has an undeclared
  dead end.
- The spec hash of a spec that declares `:terminal` changes.
- Emitted recife components are named `<ns>++<name>`, and a `component-laws`
  def is added. `emit.recife/forms` and `render` refuse two laws that munge to
  one identifier (`:identifier-collision`).
- `evidence/verify` answers `:failures` or `:nothing-established` where 0.2
  answered verified.
- A `:model-checks` entry may hold `:options`, `:bounded?`, `:unattributed`
  and `:recheck`. A model-check port may be called with a third argument (the
  laws to exclude in a re-check).
- `(:hive/proof (meta layer-var))` of a machine layer is now a reference. Read
  the stamp with `hive-domain.machine/layer-stamp`.
- A machine or transition whose declared `:state-domain` holds a value
  outside its state type is refused with `:state-domain-outside-type`.
  `check` reports it as a `:kind :machine` error with the value and its Malli
  errors. `compile-domain` and `defmachine` throw `:hive-domain/invalid` with
  that error. `hive-domain.transition-build/validate-transition` reports it as
  `{:kind :state-domain-outside-type}`. In the 0.2 line such a machine
  compiled when its state type could not be enumerated, and the TLA rendering
  answered `:unsupported`.
- **A bad `:terminal` gets another error** (against staging before 0.3.0). The
  interim errors
  `{:kind :terminal-not-boolean :path .. :state .. :value ..}` and
  `{:kind :terminal-reads-non-state :reads ..}` are gone. Match on
  `:kind :machine`, `:subject [machine-id :terminal]` and `:reason`.

### Added and changed
- **Declared end states, deadlock always checked.** A machine declares `:terminal`
  (a state predicate). `hive-domain.core/check` lists, under
  `:undeclared-dead-ends`, every reachable state with no move where `:terminal`
  does not hold. Each machine gets one entry with `:status`: `:explored`,
  `:incomplete` (cut short by the bound; `(check spec {:exploration-limit n})`,
  default `hive-domain.deadlock/exploration-limit` 10000) or `:not-explored`
  with a `:reason`. See "Terminal states and deadlock".
- **`hive-domain.values`.** `values/values` enumerates the Clojure values of a
  finite Malli schema. A schema over `enumeration-limit` (10000) values is
  refused as `:enumeration-limit` with `:size`.
- **`prove` task and evidence bundle.** `clojure -M:domain prove` writes
  `<module>.evidence.edn`. Entry statuses: `:proven` (an Ansatz certificate),
  `:model-checked` (a TLC run with verdict `:ok` on that machine, possibly
  bounded), `:tested` (a recorded conformance run), `:failed` (refuted, with
  its stable `{:subject :reason}` failure pair), `:unproven` (nothing
  established, an open obligation included). `evidence/verify` answers
  `:verified` only when something is established and no failure is recorded.
  `prove` exits nonzero unless every bundle meets that rule; a surviving guard
  mutant equivalent modulo stuttering is reported under `:equivalent`, not
  failed.
- **Wider kernel fragment.** Laws using `:if`, `:min`, `:max`, chained
  comparisons (`[:< 0 x 5]`) and `:in` over integer literals now lower to Ansatz
  (`hive-domain.lower.cases`). An atom holding more than
  `hive-domain.expr/case-limit` (6) conditional terms is refused
  (`:too-many-cases`); `:in` over non-integers stays `:non-integer-literal`.
- **Domain index.** `hive-domain.transition/domain-index` builds hash sets of a
  transition's domains once, so membership is a lookup decided by Clojure
  equality, sorted-set domains included.
- **Machine stamps held once.** `defmachine` holds one stamp per machine in a
  private var. Each layer carries a reference to it, read with
  `hive-domain.machine/layer-stamp`. The stamp is established when the namespace
  loads, so an AOT-compiled machine reads `:current` in a fresh JVM.
- **`doc/composition.md`**: a design note for derived composition of declared
  systems. It is a design, not built.

Not in 0.3: composition (a design note only). Open: classifying mutants beyond
stutter-equivalence, selecting hypotheses for the kernel, and solver budgets.

