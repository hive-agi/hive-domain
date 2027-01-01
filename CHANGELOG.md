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

## [Unreleased]

## [0.6.0] - 2026-12-31

**Generated output:** from an unchanged proto, four things can change: the code of a
module with a `:glue` table, the Recife components of every machine and the exported
TLA+ module of a machine. The generated core of a machine changes in every language
but Elm. Nothing else generated from it changes. `defrefined` expands to other code
for the same trees. Kinds of change:
- For a module with a `:glue` table, the manifest and the table show the failure
  routes, `:binding-hash` is new, and the host functions follow.
- In the Recife components and in `defrefined`, what the code calls is a qualified
  symbol: `clojure.core/=`, `clojure.core/get`, `clojure.core/let`.
- In the same two, `:and` and `:or` are `clojure.core/and` and `clojure.core/or`
  where no operand can be nil. For values inside the declared types the meaning is
  the same.
- In the same two, the local of a quantifier is named after its place in the law,
  `element__0_1`, not with a new number on every run.
- In the Recife components of a machine with `:fairness`, each fair move has a
  component of its own for its fairness, and no process has `:fair` or `:fair+`.
- In a TLA+ module, the generated names `expr_q<n>` are numbered differently when an
  expression has more than one quantifier or membership.
- In a TLA+ module, `:quot` is written as a `LET` instead of `a \div b`.
- In a TLA+ module, a `:not` that is an operand of `:in`, a comparison, arithmetic,
  `:min` or `:max`, or the index of `:nth`, is written `(~(a))` instead of `~(a)`.
- In a generated Clojure, JavaScript, TypeScript, Python or Go core, the guard
  function of each transition (`t-enabled`, `tEnabled`, `t_enabled`, `TEnabled`) asks
  the types of the state and the input first. The generated Go test asks it for values
  outside the types too.

### Breaking
- **`check` tests the laws of a machine at every state it reaches.** An invariant
  that a reachable state breaks is an error, `:reachable-violates-invariant`, with
  the first such `:state`. A step law (`:checked-on`) that an enabled step breaks is
  `:step-violates-law`. When the `:exploration-limit` (10000 states) ends the walk
  and no visited state broke the law, the answer is `:law-not-decided`: not valid. A
  law under `:expect` is left to the model check. A machine without finite states, such
  as one with an `:int` without limits and no `:state-domain`, is not walked: `:valid?`
  can be true, and `:exploration` is `:partial` and names the machine.
  - `compile-domain` and `validate!` refuse all of these but the broken invariant,
    so that `prove` still writes its counterexample. New public surface: the key
    `[:report :broken-invariants]` of `compile-domain`, the key `:broken-invariants`
    in the answer of `transpile!`, and the same errors in the metadata of what
    `validate!` answers. Each is absent when no invariant is broken. Code that
    generates from a machine should read it.
  - `compile-domain` takes `:exploration-limit`, for a machine with more states.
- **A law of an operation that reads a field its types do not have is refused** as
  `:unknown-field`, with the `:law`, the `:operation` and the `:field`.
- `finite-domain` answers `:unknown-type` for a type the domain does not have, no
  longer `:invalid-schema`. It also reads a type written as a bare schema.
- **The failure route of an effect is part of the reviewed `:glue` table** and of
  `:binding-hash`. The driver refuses `:failure-paths` in its runtime config.
  Rewrite: move each route into its row as `:failure {:transition .. :input ..}`,
  or leave it out when the machine has exactly one internal pure transition with
  one input. Then regenerate. Several candidates are refused by name.
- **A failure route that can end in the same state as success is refused.** Give
  the failure its own state, or write the reason in the route as
  `:same-as-success`.
- Journal rows name the driver `:hive-domain.glue/driver-v2`. There is a new row
  outcome, `:unreported`: a leaf returned an outcome and had not called `done!`.
- A leaf that is a var is refused as `:leaf-is-a-var`, no longer as
  `:missing-leaf`.
- **`check` refuses a law that a machine lists under the wrong kind.** The reason
  is `:law-kind-mismatch` at `[machine :invariants id]` or `[machine :liveness id]`,
  with the `:actual` kind and the `:expected` ones. `:invariants` takes
  `:invariant` laws; `:liveness` takes `:liveness`, `:leads-to` and
  `:always-eventually`. In 0.5.3 and older a step law proven on a transition of one
  machine could be listed by another machine where it is false: without a model
  check, `run-verdict` said `:verified`.
  - A bundle of this version with such a row is `:unsupported`, with and without its
    spec. One written by 0.5.3 or older is `:stale` in any case, as said below. The
    version of the lowering is still 4.
  - Rewrite: take the step law out of the list. When it must hold in every state of
    the machine, declare an `:invariant` law of its own. The machine loses its row for
    the step law. When that row was `:model-checked`, the monotone gate reports it as
    lost, and the base needs a waiver for it.
- `emit.protocols` refuses a service or an RPC whose name is no proto identifier, as
  `:hive-domain.emit.protocols/invalid-name`. A name from a `.proto` file always is
  one. Rewrite: give the service or RPC of a hand-written spec such a name.
- **`check` refuses a Float where a Double belongs**, as `:float-not-double`, with the
  `:value` and the Float `:found` in it. `(float 0.5)` equals `0.5` but has another
  hash, so the check and the exploration could disagree on one state. Rewrite: write
  the number as a Double.
- **`check` refuses a list where a vector belongs**, as `:list-not-vector`, with the
  `:value` and the list `:found` in it. The places are the initial state, a
  `:state-domain`, an `:input-domain`, a value an update writes and the `:input` a
  law is checked on. `(1)` equals `[1]`, so one was looked up as the other, but
  `[:get xs 0]` is nil in the list. A machine could pass `check` although a
  transition fires where the premise of its law is false. A lazy sequence, such as
  the answer of `map`, is a list here. Rewrite: write a vector, or call `vec`, in the
  declared domain and in every `:enum` and `:literal` that names the same value.
- **The TLA+ export refuses `:count` of a source it does not know to be a
  sequence**, as `:unsupported-count-source`. TLC's `Len` also accepts a string,
  so a law with `:count` of a string field passed TLC where the evaluator faults
  `:not-a-collection`. Known sequences are a vector literal, a substituted input
  that is sequential, a state field declared `:vector`, and an `:if` between two
  of them. A field declared as an `:enum` of vectors, a quantifier's binder and an
  `:nth` are refused too, also where they hold a vector. Rewrite: declare the
  field `:vector` with a `:max`. The state type must be a `:map`, with any
  properties: the fields of a `:multi` state are not read, so `:count` and `:in`
  of such a field are refused also where every branch declares it `:vector`. A
  refused machine writes no TLA+ module for its whole domain module, and with
  `:tla` enabled the run answers `:tla-refused`.
- **`defrefined` needs `:vars` with a bundle, and could stamp `:proven` a function
  that returns a wrong value or nil in five more cases.** All five hold for 0.5.3
  and every older version.
  - **A bundle did not say for which types of the variables it was proven.** Proven
    with `a` in 0..1, it still counted with `a` in 0..3. A changed tree or contract
    kept the `:proven` of the one before it, too. Now every certificate must state
    the theorem that the tree, its contracts and `:vars` give. If not, the bundle is
    refused with `:refine-lower/stamps-stale`. The `:problem` is `:other-types`,
    `:other-tree`, `:other-statement` or `:no-theorem`, and the `:obligation` is
    named.
  - **A write outside the type of its variable.** With `a` in 0..3 and `x` in 0..1,
    `x := a` was proven to return at most 1 and returned 3. A write that the types
    do not already keep inside has a condition of its own now,
    `:refine/s.<path>.inside`, for an assignment, for the effect, the result and the
    arguments of a call, and in the body of a loop. A value that cannot be compared
    with the type is refused with `:refine-lower/refused-condition`.
  - **An argument named like something the generated code calls**, such as `:min`,
    `:not`, `:assoc` or `:let`. It took the place of the function. The code calls
    qualified symbols now, and such names are right.
  - **A value read from a place that can be empty.** With `[:status {:optional true}
    ..]`, `x := [:get a :status]` was proven to return a member of the enum and
    returned nil for `{}`. The same holds for a field below an optional one, for a
    field of the `:malli.core/default` entry, for an element that can be nil, also
    in a collection written in place as `[:literal [nil 1]]`, and for a result that
    reads one of them. Such a write is refused with
    `:refine-lower/refused-condition`, `:value-not-comparable-with-type`; such a
    result, when there is a bundle, with `:result-can-be-nil`. An operator that
    computes with such a value, as `:<`, `:+` or `:count`, is refused too: it threw.
    To compare the value with `:=`, `:not=` or `:in` is still accepted.
  - **A type whose name means something else where it is read.** A type with a
    `:registry` of its own can give a name of the domain another meaning. A field
    or an `:nth` read below it was proven for the type of the domain. It is refused
    as above. A type of the domain with the name of a Malli schema, as `:boolean`,
    is refused under `:refine-lower/vars-refused`, `:type-named-as-in-malli`.

  Rewrite:
  - Give `defrefined` the `:vars` you gave `all-obligations`: every variable of the
    tree -> its type. Without them a bundle is refused with
    `:refine-lower/vars-required`. `defrefined` is a macro and does not evaluate its
    arguments: write the values in place, or build the form with them.

    ```clojure
    (eval (list `defrefined 'f tree {:domain spec :bundle bundle
                                     :vars {:a :my/small :x :my/small}}))
    ```
  - `:vars` that cannot be right are refused with `:refine-lower/vars-refused`: a
    variable the tree does not have or one left out, a variable that is not a
    keyword, an unknown type, a type without a value, and a value of `:values`
    outside its type.
  - Make a field that the tree reads required, or give the function the value itself
    as an argument. A guard that tests for the field is not enough. Move the types of
    a local `:registry` into the domain, under names of their own.
  - A string, or another value that is no integer, Boolean or enum, can be written
    from a variable of the same type or as a literal, not from a field: give it as
    an argument, or read the field in `:result`.
  - An `:nth` of an `:nth` is refused where its value is written, computed with or
    returned: the type of the inner vector is not read.
  - An `:nth` past the end of its vector is not refused. The function throws there,
    as before, also when it is stamped `:proven`.
  - Make bundles from `all-obligations`. It states the conditions of the writes;
    `obligations` does not.
  - A tree with a narrowing write needs a proof of the new condition. When there is
    none, widen the type of the variable, or say in P, a guard or the midpoint what
    keeps the value inside.
  - A bundle of 0.5.3 needs no new proof when the tree, the contracts and the types
    are the ones it was proven for and no write is narrowing.
- **`defrefined` could stamp `:proven` a function that returns a wrong value, in
  two cases.** This holds for 0.5.3 and every older version. Both are refused now.
  - **A call that writes a variable with a namespace**, in its `:frame` or by
    `:into`. The value of `:order/count` before the call was named `:old/count` and
    had the type of the variable `:count`, when there was one. With a narrower
    `:count`, a function that returns 4 was proven to return at most 2. The old
    value is now `:old.order/count`. A contract that says `:old/count` for it is
    refused as a `:reserved-name`. Rewrite: write `(old-var :order/count)`, or
    `:old.order/count`. The old value of `:count` is still `:old/count`.
  - **A variable that is read before the tree writes it**, such as one that only
    one arm of a `:case` writes. The function returned nil for it, or computed with
    nil. Such a tree is refused with `:refine-lower/read-before-write`, naming the
    `:vars` and the paths of the `:reads`. After a `:case` a variable is written
    when every arm writes it, and what a loop body writes is not written after the
    loop, because the body may run no time. Rewrite: write the variable on every
    way to the read, or take the input under another name, as in `:x := :x0`.

  What to check: compile every `defrefined` again.
  - A tree of the second case, and a contract with an old name written by hand, are
    refused as said above.
  - A bundle of 0.5.3 or older whose condition reads the old value of a variable with
    a namespace is refused with `:refine-lower/stamps-stale`: it states that
    condition under another name. Prove it again.
  - The version of the lowering is still 4.
  - A function compiled by 0.5.3 or older keeps its stamps until it is compiled
    again.
  - A `:tested` row does not say for which tree or types it was tested. It is not
    compared.
- **`defrefined` refuses an argument whose variable has a namespace.** The
  generated function took `:m/a` as the parameter `a` and then read `:m/a`, so it
  computed with nil. Such a tree is refused with
  `:refine-lower/namespaced-argument`, naming the `:vars`. This holds for every
  variable the tree names and does not write, one that only P or Q reads
  included. A variable the tree writes may have a namespace, and so may one that
  the `:effect` of a called contract writes before anything reads it. Rewrite:
  rename the argument to a variable without one.
- **`defrefined` does not guess a function for two operations of one name.** Two
  operations called with `:into` that differ only in the namespace, such as `:a/f`
  and `:b/f`, both ran the function `f` when their contracts had no `:impl`. They
  are refused with `:refine-lower/unknown-implementation`. Rewrite: give each
  contract its `:impl`.
- Names that begin with `:old.`, such as `:old.order/count`, belong to old values
  now, in a refinement tree and in `hive-domain.compat`. Rewrite: rename a variable
  of your own that has such a namespace. The refusal `:old-name-collision` is gone:
  no two variables have one old name.
- **`check` refuses a step law that has no value at a step the machine takes.** A
  `:relation` law `:checked-on` a transition that compares a field that is nil
  there, optional or `[:maybe ...]`, such as `[:<= [:get [:var :state] :n] 2]`,
  passed `check`, and so did one that divides by zero. The certificate then ended
  in a NullPointerException or an ArithmeticException. So did `prove`, unless the
  guard is `true`: then it ran to the end and left the law `:unproven`.
  - The refusal is `:law-not-evaluable` at `[machine :law id :checked-on]`, for a
    step from a reachable state. It has the `:transition`, the `:state`, the
    `:input` and the `:nil-paths`, the paths the law reads that are nil there;
    they are empty for a division by zero. A `:when` without a value is refused in
    the same way, at every state that keeps the invariants.
  - This is on the JVM. In ClojureScript a comparison with nil has a value, and
    `check` does not refuse it.
  - The certificate and the mutant check throw `:hive-domain/law-not-evaluable`
    with the same data and the `:law`. They can meet a step that `check` accepts:
    a mutant without a guard conjunct takes steps the machine does not.

  Rewrite: say in the `:assert` what holds without the field.
  `[:implies [:not= n nil] ...]` allows the step without the field.
  `[:and [:not= n nil] ...]` forbids it. When the guard already rules out the absent
  field, use `:and`: with `:implies` the mutant without that conjunct of the guard
  breaks no law, and `prove` reports it as unjustified.
- **A law whose premise never holds can lose the status it had.** The premises
  of one spec shared 100000 evaluations, so a large premise could leave none for
  another law: that law was `:unknown-premises` and kept its evidence, though its
  premise holds nowhere. Each distinct premise now has 100000 evaluations of its
  own. Such a law is now under `:vacuous-premises`, gets no proof, test or model
  check, and is `:unproven`. A bundle of this version that calls it `:proven` is
  `:unsupported` when it is read with its spec. One written by 0.5.3 or older is
  `:stale` in any case, as said below. Against a base that called the law `:proven`,
  the monotone gate reports it as lost. Rewrite: repair the premise or remove the
  `:when`, and run `prove` again.
- **An invariant that machines list has one status in a bundle.** Its entry under
  `:laws` has the weakest status it reaches on those machines, and `:failed` when a
  model check refuted it on any. Before, that entry was `:proven` only when the law was
  true for every value of its type, so `:assurance :proven` failed an invariant that
  induction had proven.
  - Such an entry can now be `:proven` without a `:certificate`. With one, the law is
    also proven for every value. `[:report :assurance :proven]` still lists only laws
    with a proof of their own.
  - It can also be weaker than before: when the law is proven for every value or
    checked on one machine, and open on another that lists it. The monotone gate then
    reports the law as lost, and the base needs a waiver. The version of the lowering
    is still 4.
  - A bundle of this version written before this change is `:unsupported` where the two
    rules differ. Run `prove` again.
  - An operation or a transition reaches only what is proven or checked for its law
    itself, never a proof by induction on a machine.
- A law that no machine lists and that the kernel did not prove is now in `:failures`
  and has a `:reason`. An open one changes no verdict. One that the backend refuted has
  the new reason `:refuted`, and its run fails.
- `check` puts each law under `:unknown-premises` into `:warnings` too, as
  `{:kind :law :subject [:law id :when] :reason :unknown-premise :why ..}`. A
  caller that fails on any warning now fails on these.
- **A bundle written by 0.5.3 or older is `:stale`: run `prove` again.** The format
  is `:bundle/version` 2. `evidence/read` still reads version 1, and
  `evidence/status` and `evidence/verify` answer `:stale` for it,
  `evidence/run-verdict` `:assurance-stale`, and a proof stamp gives every law
  `:unproven`. `defrefined` alone still takes one, by the rules above.
- **`evidence/run-verdict` answers `:replay-required`** instead of `:verified` for a
  bundle with a `:proven` row that this process did not build with
  `proof/prove!` and `evidence/bundle`: one read from a file, copied or edited.
  `evidence/run-verdict-report` does the same. Rewrite: call `evidence/verify`,
  which checks the certificates again. `prove` is not affected.
- `proof/certificate-index` and `evidence/bundle` drop a proof result that does not
  agree with the obligation its id names: its `:law`, machine, transition, input,
  and the `:law-id` of its certificate. Every new certificate has that `:law-id`.
- hive-domain 0.5.3 and older refuse a bundle this version writes, because of its
  version. There `evidence/read` throws, `evidence/status` and `evidence/verify`
  say `:stale`, and a proof stamp gives every law `:unproven`. Upgrade whatever
  reads the bundles before, or with, whatever writes them.
- The last line of a verified `prove` run ends with `; n laws are empty, m
  premises not judged` when there are any. A script that compares the whole line
  needs the new text then.
- **The compatibility check of two contracts answers `:compatible? true` only
  for a proof** over every value of the declared types. If you do not call it,
  nothing changes.
  - `{:lower true}` answered `:compatible? true` for a pair it had only lowered,
    and so did `{:lower false}`. Now `:compatible?` is false, both halves are
    under `:open`, and `:lowerable?` says whether both can be put to a proof
    backend. `{:lower false}` is no backend (`:no-backend`). Migration: read
    `:lowerable?` where you asked for the lowering, or pass a proof backend.
  - `{:lower true}` runs the lowering that a proof runs. It made a weaker check of
    the expression alone, so a half that was `:lowered` can now be `:unsupported`,
    for example for `:encoded-path-outside-equality`. Migration: rewrite the
    assertion that the `:refusal` names; a proof backend refused it before too.
  - `{:model domain}` answered `:compatible? true` and `:proven` for the values
    of the domain alone. A half that no state of the domain breaks is now
    `:status :checked`, never `:proven`, and stays under `:open`; `:compatible?`
    is false. Migration: to ask whether the domain refutes a pair, look at
    `:counterexamples`, and at `:results` for a half that is `:unsupported`.
  - The report says under `:checked` how it was judged: `:proof`, `:model` or
    `:lower`.
  - A type id that no `:types` table defines is refused (`:undefined-type`, with
    the id under `:type`), also one inside another type, in every Malli form that
    is written as data, with properties or without. It was read as an integer, or
    not seen. A schema object, such as the value of `m/schema`, is not searched.
    Migration: define the ids listed under `:undefined-types`.
  - A caller whose precondition holds for no value of its types is refused with
    `:no-possible-call`. It was accepted, or refused for another reason. This is
    found by enumeration, first of each part of an `:and` alone and then of all
    together, so not for types without finite bounds, and not where it takes more
    than 10000 combinations of values.
  - A parameter with a namespace, such as `:a/n`, is refused with
    `:parameter-is-state` when a contract reads its value before the call,
    `:old.a/n` or `:old/n`, also when the contract has a state variable `:n`. The
    call may change such a parameter. A parameter without a namespace was refused
    already. Migration: give the parameter and the state names that differ in more
    than the namespace.
  - A parameter in the namespace `old`, `old.<ns>` or `refine` is refused with
    `:parameter-in-a-reserved-namespace`. Migration: rename it.
  - A state variable with a namespace is no longer taken for the result. A provider
    that promised `:a/n` of its state, and read `:old/n`, met a caller that asks
    something of `:result`. A name is state when it is in the `:frame` or the
    `:effect`, or when its value before the call appears in the contract in either
    spelling. A postcondition that does not say `:result` is read as speaking of it
    only by the one name that is no parameter and no state, and that the other side
    does not use for something else. Any other case is refused with
    `:result-not-clear`, the `:side` and the `:names`. Migration: write `:result`.
  - `:old/n` in a contract with two variables called `n`, such as `:a/n` and `:b/n`,
    is refused with `:old-value-not-clear`. Migration: write `:old.a/n`.
  - A provider whose promise holds for no values of its types is refused with
    `:no-possible-end`: everything a caller asks would follow from it. This
    includes a promise that contradicts what the caller gives for a parameter. It
    is found by the same enumeration as `:no-possible-call`, within the same limits.
    Parameters and result are tried together, so a promise that joins them, such as
    result = n + 5 with both in 0..3, is refused too; the 10000 combinations are
    those of both. One possible end is enough not to be refused. With n in 0..3, a
    caller that gives n >= 1 and wants n >= 1 is met by a provider that promises
    n <= 1, though that promise can hold for the call n = 1 alone and not for n = 2
    or n = 3.
  - A field of something without a type, such as `[:get x :n]` where neither side
    types `x`, is refused with `:path-not-an-integer` and the `:paths`. It was read
    as an integer, so a pair could be accepted that does not fit when the field
    holds 0.5. This holds for a parameter, for a result without an `:output`, and
    for every state variable: a contract has no place for the type of one, so no
    pair that reads a field of the state is accepted any more. Migration: give the
    parameter or the result a type that has the field; for the state, name the
    field as a state variable of its own.
  - A field under a key that a quantifier binds, as in
    `[:every [:k 0 2] [:>= [:get x :k] 1]]` with `[:var :k]` as the key, is held to
    the type of `x` for every such key, and refused in the same way when the type
    does not say that the field is an integer. It was read as an integer when `x`
    had an `:int` or an `:enum` type. When the type says that all these fields are
    integers the pair is judged, with their bounds; it was refused.
    `:no-possible-call` and `:no-possible-end` are looked for in the assertion with
    its quantifiers written out, for as long as it has at most 64 instances.
  - The type id `:hive-domain/untyped` is reserved. A contract whose `:types` define
    it is refused with `:reserved-type-id`. The definition was not read, so a
    provider that takes 0 or 1 under that id met a caller that gives any double.
    Migration: give the type another id.
  - A name that the provider's `:effect` assigns counts as changed, also when the
    provider's own `:frame` leaves it out. A pair whose caller holds that name
    unchanged is refused with `:frame-not-contained`; it was accepted. Migration:
    correct the `:effect`, or add the name to the `:frame` of both sides.
  - An `:effect` that is not a map is refused with `:effect-not-a-map` and the
    `:side`. It was ignored. Migration: write it as a map from name to value.
  - `{:model domain}` answers `:unsupported` with `:assertion-not-evaluated`, the
    `:state` and the `:paths`, when no state of the domain breaks a half and one
    lacks a field that the half compares. It threw a NullPointerException, also
    where another state of the domain breaks the half.
  - A type id whose entry has no `:schema` is refused with `:undefined-type`, as one
    without an entry is. With such an entry on both sides the pair was accepted
    whatever the two entries said. Migration: write the type under `:schema`.
  - A parameter or a result whose own bounds exclude each other, as in
    `[:int {:min 9 :max 0}]`, is refused with `:no-possible-call` or
    `:no-possible-end`. Known and not changed: it is not seen when the type of a
    field has no values.
  - A field that a map declares twice, and one named by an unqualified keyword alone
    as in `[:map :int]`, is refused with `:path-not-an-integer` when an assertion
    reads it, in a law too. Malli takes neither form.
  - Known and not changed: `compatible?` trusts the `:frame`. A `:post` that changes a
    name neither the `:frame` nor the `:effect` of the provider has makes a true
    answer wrong for a caller that holds the name unchanged. To see it, put every
    name the `:post` changes into the provider's `:frame`: the pair is then refused
    with `:frame-not-contained`.
  - Known and not changed: some pairs that fit are refused. They read a `:boolean`
    field, a field of an `:enum` whose members are not all integers, an optional
    field behind a guard such as `[:not= x.n nil]`, or a field of a map under
    `[:schema ...]`; or a type changed, for example from a required field to an
    optional one in a map with a `:title`.
- The `run-verdict` of 0.5.3 can accept any bundle of this version whose data skipped
  `evidence/read`: it answers `:assurance-stale` with the spec, but `:verified`
  without it.

### Added
- `hive-domain.autonomous`: `(start! {:domain spec})` lets AI agents operate a
  domain through the autonomous protocol. Every declared transition is a tool
  whose refusals name the guard conjuncts that do not hold and the transitions
  enabled instead; every machine that offers a transition also has a tool
  answering its state and a resource answering its evidence; every operation
  whose methods all name a handler is a tool whose result is checked against the
  output type and the `:relation` law. No machine guard applies to an operation
  tool, so one that a machine names in `:commands` is offered only when
  `:operations` names it. An input field that names the caller (`:actor` or
  `:machine/actor`), and `:read-only? true` for a transition, are refused at the
  start. The application's own atom, or a path in it, holds the state. A start that
  fails leaves agents what they had, starting a domain again replaces its earlier
  start, and nothing the application registered itself is replaced. `stop!` takes only
  what its start still owns: not what a later start or the application has registered
  since under the same id, name or URI, and nothing when it is called again. It acts on
  the registry of its start, also when another one is bound. The namespace needs `io.github.hive-agi/autonomous` 0.3.7 or later on the application's
  classpath; hive-domain does not depend on it, and no other namespace loads it. Generated output is unchanged.
- The JSON wire form (`hive-domain.wire.plan`, `.json`, `.text`, `.vectors`):
  one strict proto3 JSON for the messages of a spec with `:wire :proto` facts.
  `plan` joins the neutral types with the wire facts and refuses by a `:wire/`
  reason what not every language can say; `json` is the reference codec, for
  Clojure and ClojureScript; `vectors` makes the cases a codec in any language
  must answer alike. Generated output does not change.
  - Text and the keys of a map are valid Unicode (`:not-unicode`); objects and
    arrays nest at most 100 deep (`:too-deep`); nothing is refused for its
    length; the last of two equal keys counts; a zero has no sign.
  - The plan refuses two enum members or two fields whose names meet, a field
    without a json name, a name no proto file can hold (`:wire/invalid-name`), two
    types of one proto name, two operations of one path (`:wire/duplicate-path`), an
    arm of a oneof (`:wire/oneof`) and bounds no text, list or map meets.
    `plan/refusals` and `json/reasons` are complete.
  - What the writer makes, the reader takes: the empty lists and maps the writer
    fills in count for the depth too.
  - Known limit: `vectors/cases` makes a value one past each size bound, so with a
    bound near 2^53 on a text, list or map it does not end, and neither does `emit!`.
  - Known limit: under a Turkish default locale the plan and the emitted texts have
    other names. Run the JVM with `-Duser.language=en`.
- Contracts in Python (`hive-domain.emit.wire.python`, in
  `hive-domain-emit-python`): a wire plan, or the part of one `wire.plan/only`
  keeps, as one standard-library module with dataclasses, enums, a strict codec,
  and a client and a server for each service over a transport function. python3
  answers every case of `wire.vectors` before the file is written. The output of
  the other emitters does not change.
- Contracts in JavaScript and TypeScript (`hive-domain.emit.wire.js`, in
  `hive-domain-emit-js`): the same as one ES module without imports, with a strict
  codec and a client for each service. node answers every case before the file is
  written; for the TypeScript form deno does so too and checks the types.
- `hive-domain.wire.connect` holds the codes and HTTP statuses of a failed call.
- A transition may leave out its `:id`, which is its key, and its `:state`, which is
  the machine's.
- `validate!` examines one spec value once: it keeps its last four answers, so a
  namespace with many `defmachine` forms over one spec validates it once. The key is
  the value with the kind of each part, so a changed spec, or one with a list for a
  vector, is examined again. A refused spec is examined every time.
- `compile-expression` compiles an expression into a function of its environment. It
  validates the expression once, and answers what `evaluate` answers. The index of a
  transition now holds its guard and updates compiled, so an exploration validates
  each of them once instead of at every step.
- **The kernel lowering takes a Boolean operator as a value**: `:not`, `:and`, `:or`,
  `:implies`, `:in` or a comparison as an operand of `:=` and `:not=`, or as the
  element of `:in`, as in `[:= y [:not x]]`. An `:assign` of `[:not x]` in a
  refinement tree can be proven. Such a law was refused as `:unsupported-operator`
  at `:position :term`. An ordering or arithmetic over such a value is still
  refused, and no law that was lowered before lowers to another theorem.
- **A law that something happens in the end can be `:proven`.** Give a `:liveness`,
  `:leads-to` or `:always-eventually` law a `:variant`, an integer expression over
  the state that is never below zero and gets smaller until the law holds
  ([doc/reference.md](doc/reference.md#liveness-proofs)). Without one nothing
  changes. The law is still model-checked, and a violation found there wins.
  - The kernel checks one statement for the first state, two for the waiting
    states and two for every move. That these give the temporal law is the ranking
    rule of Manna and Pnueli (WF1 in TLA+), which is not itself proven here.
  - The entry names what the proof assumes under `:assumes-fairness`, machine id ->
    `{:strength :weak|:strong :of ..}`: `:next` when every move helps, else the one
    fair transition with one input that `:helpful` or `:fairness` names. An entry
    that names none is not `:proven`, and one that names another than its spec
    gives is `:unsupported`. A proof stamp and the example that prints a bundle
    show it too.
  - The state must be a closed map of bounded integers. Otherwise, or when a state
    refutes the variant, the law stays `:model-checked` or `:unproven`.
  - The bundle records under `:ranking` how many moves each such law has on each
    machine. A list of `:obligations` that is shorter, longer or in another order
    is `:unsupported`.
- **`prove!` tries again without the invariants that fail.** Every step of a
  machine assumes all its invariants, so one that could not be proven kept all the
  others open with `:assumes-unproven`. `prove!` now proves the steps of the others
  again without it, until the ones left assume each other alone. The rule for
  `:proven` is the same: every invariant that is assumed must be proven itself.
  - A certificate records under `:assumes` the invariants its proof really used.
    `verify`, `run-verdict` with a spec and a proof stamp state the theorem again
    under exactly those and compare.
  - Nothing is proven twice when no invariant fails. Otherwise `prove!` attempts at
    most 1000 more obligations per machine; `(proof/prove! artifact backend
    {:retry-limit n})` changes that, and for the `prove` task `:retry-limit n` in
    `domain-gen.edn`. 0 turns the retry off. A round that would pass the limit is
    not started. The invariants it was for stay `:open` with
    `:retry-stopped {:reason :retry-limit :limit .. :spent .. :needed ..}` under
    `:inductive` in the bundle, and `prove` prints it.
  - The retry starts from the invariants whose own obligations are all proven. An
    invariant with an operator outside the kernel's fragment, such as `:mod`, makes every
    step unsupported, so nothing is tried again and no invariant of that machine
    is proven.
  - The `:ansatz` checker does not try again: it answers for the obligations it
    was asked.
- **A generated host** for a module with a `:glue` table: `host-config` with one
  named leaf per effect, `host`, and one function per transition.
  `hive-domain.glue.host` runs the worker and the deadline, and keeps observations
  that arrive while an effect is in flight. An accepted effect is run, settled,
  reported or returned by `:stop!`, also when one of the two threads ends; the host
  then refuses every step as `:loop-ended`. See `doc/glue.md`.
- `hive-domain.glue.journal/check` checks a driver journal against the spec and
  the reviewed table.
- The snapshot of the driver's port shows `:in-flight` and `:last-settled`.
- Driver options `:report` and `:redact-refused`.
- **Every stage of a `prove` run has a time limit** (`hive-domain.stage`): the compile,
  the lowering, the proof, the storing and the re-check of each obligation, each model
  check, the mutants of each machine, the bundle, and all obligations together. What
  passes its limit has no verdict and the rest of the run goes on: an obligation is
  open with reason `:timeout`, a model check is `:tlc-error`, and the mutants of a
  machine are the new failure `:mutant-error`. Only a compile or a bundle past its
  limit writes nothing, and its verdict is `:timeout`. `prove` prints what timed out
  and the slowest obligations.
  - `:limits` in `domain-gen.edn` changes them, in milliseconds:
    `{:limits {:prove 300000}}`. `hive-domain.stage/default-limits` has the names and
    the defaults, such as 2 minutes for one proof, 15 for a model check and 60 for all
    obligations of a module, the ones attempted again included. A module that needs
    more raises them.
  - This does not make a proof faster.
  - One model check runs at a time in a process, and it starts only when the threads of
    the one before have ended. When they do not end in a few seconds, the check does not
    start and is `:tlc-error`, never a pass. Prove that module again. A TLC run that
    your application started itself in the same process before the check is waited for
    in the same way, and is not stopped. Do not start one while a check runs: TLC
    keeps its state in static fields, so the two disturb each other, and at its end the
    check stops every TLC run that still goes on.
  - `hive-weave` 0.5.2 is a new dependency. It needs Java 9 or newer and logs through
    `System.Logger`, so it brings no logging library.
- **An example proven for any number of entries**: `examples/hive_domain/examples/todo_n.cljc`.
  The todo machine keeps its limit and its counters right for every limit from 0 up,
  any number of entries and runs of any length, by one induction theorem that the
  kernel checks. The proof is written for this machine. A DomainSpec still needs a
  largest size for every field, and `prove` and the evidence bundle say nothing of any
  number of entries. Two things are tested, not proven: that the function `step` in
  Clojure takes the steps of the theorem, and that the example takes the same steps as
  the three-slot DomainSpec.
- `hive-domain.counterexample/counterexamples` lists the inputs for which a
  function breaks a law ([doc/first-use.md](doc/first-use.md)).
- `:spec-file` in `domain-gen.edn` names the file of a spec written by hand. It is
  optional.
- **The evidence bundle names the laws whose premise says nothing**:
  `:vacuous-premises` and `:unknown-premises`, law id -> `{:reason ..}`. `prove`
  prints both. A law in a list does not change the verdict. A bundle made from an
  artifact without a compile `:report` has no lists: nothing judged its premises.
- `evidence/run-verdict-report` answers the verdict and both lists. In a bundle
  without the lists each is `:not-judged`, never empty, and the missing lists do
  not change its verdict. `evidence/verify` answers both lists too, by the same rule.
- Given the spec, the lists are computed from it and not believed. A recorded
  list that differs is in `evidence/declaration-mismatches`, makes the verdict of
  `run-verdict` and `verify` `:unsupported`, and makes a proof stamp `:stale`.
- A proof stamp marks a law whose premise is unknown with `:unknown-premise` and
  the reason, `{:reason :not-judged}` when the bundle has no list.
- The example that prints a bundle, the last command under "Run it" in the
  README, says `premise not judged` and the reason on the line of such a law. It
  prints one more line when the premise of a law never holds, or when the bundle
  lacks a premise list.
- `defrefined` takes `:vars`, variable -> type, a type id of `:domain` or a Malli
  form. Every stamp names the `:vars` it was made under. An argument declared a
  Boolean that cannot be nil is read by plain `and` and `or`. The caller must keep
  to the types: they are not checked when the function runs.

### Changed
- **The last lines of `prove` name every law without evidence**, with the reason, such
  as `NO EVIDENCE caixa: :caixa/total :nonlinear-product`. The exit status does not
  change. A script that reads only the last line needs the line that begins with `OK`
  or `FAILED`.
- `new` writes the versions this repository tests with, Clojure 1.12.8 among them. It
  names hive-domain by the coordinate it runs from: from a checkout it writes
  `:local/root`, no longer the version `RELEASE`. It never writes `RELEASE`: from a
  jar that does not say its version, such as one packed again without its
  pom.properties, it writes nothing and throws with
  `:error :hive-domain.workspace/unknown-version`.
- When some transition of a machine has no finite states, `check` asks only the
  `:when` of a step law and not its `:assert`. It now says so: the law is under
  `:skipped`, with the check `:law-premises`.
- `check` and `compile-domain` are faster, most of all for a spec with many
  types and step laws, and so is a mutant suite that checks the spec again for
  every mutant. `check` raised every type of the spec for each field a law
  reads; it raises only the type of that field. It evaluated the invariants at
  every state for each step law; the step laws that read the same states now share
  one evaluation. `check` and `compile-domain` answer as before.
- `case-export` hashes faster; the digests and the case ids are the same.
- **Under a git dependency the bundle records the sha of hive-domain** as its version,
  no longer `RELEASE`. A jar still gives its Maven version and a checkout `RELEASE`. The
  version is read from the code that runs, never from another hive-domain jar on the
  classpath, also when that code is a jar of compiled classes without sources. The
  version that `case-export` writes is read in the same way. A certificate made as
  `RELEASE` under a git dependency is stale: make it again.
  - An application jar that holds compiled classes of hive-domain and not its
    `META-INF/maven/io.github.hive-agi/hive-domain/pom.properties` does not say a
    version, so it is `RELEASE`, also with a hive-domain jar beside it. There
    `certificate/check` answers `:stale` for a certificate made with a version, such as
    `"0.6.0"`. Keep that file in the jar, or give `check` the `:version`.
- `hive-domain.transition/domain-exits` validates the guard once, when it is called.
  A malformed guard throws there, also for an empty domain; it used to throw only
  when the guard was evaluated.
- `THIRD-PARTY-NOTICES.md` names the two files of the repository that contain work
  of other people, and the text of the Apache License 2.0 stands beside
  `validate.proto`. The jar `hive-domain` has both under `META-INF/hive-domain/`, and
  the licence of hive-domain beside them as `LICENSE`.
- The line that reports the deprecated option `domain_schema` says that a later
  version refuses it. It named 0.5.0, but the option still works.
- A model check through recife prints nothing. What the run printed is shown only
  when it throws.
- When `protoc` fails, the message ends with the first line of its output that is
  not a warning, in the form of protoc or of libprotobuf. The whole output stays
  under `:output`.
- The status of a law no longer depends on the size of an unrelated law. Premises
  that read the same over the same values are evaluated once. `[:= 1 2]` and the
  list `(:= 1 2)` do not read the same, though Clojure calls them equal.
- A law over a type such as `[:enum (1 2) [1 2]]` can now earn evidence. The
  vector was dropped as a copy of the list, so a premise that holds only for the
  vector was called vacuous.
- The cost of checking premises changed. `check` makes one pass over the premises
  and `prove` two.
  - A premise that is false at 100000 values takes about 0.25 s in each pass.
    Before, all premises of a spec shared one such budget.
  - Each pass works out how every value of a type reads, once for a type and once
    for a list of states a machine or a transition declares. Many laws over one
    large type are checked faster than before. Many different large types are
    slower and need more memory: 40 types of 10000 values with 12 fields fit in
    2 GB, 100 do not.
- An emitted `:and` or `:or` is plain Clojure and does not call the library when
  every operand is a comparison, a membership, a negation, a Boolean literal, a
  declared Boolean argument, or an `:if`, `:implies`, `:and` or `:or` of those. An
  operand that can be nil keeps the three-valued call, and so does a form too large
  for one JVM method.
- Input nested more than 256 collections deep is refused by the glue driver as
  `:invalid-input`, with a journal row.
- The refusals `:failure-looks-like-success`, `:manifest-mismatch` and
  `:bad-runtime` for `:failure-paths` say what to do.

### Fixed
- **A generated guard answers false for a value outside its type.** In a generated
  Clojure, JavaScript, TypeScript, Python or Go core, the function that says whether a
  step may be taken (`close-enabled`, `closeEnabled`, `close_enabled`,
  `CounterCloseEnabled`) read only what the guard reads. So it said true for a missing
  input that the guard does not read, for a state with a field outside its limits, and
  threw for others. The step itself always checked both. Now the guard answers true
  exactly where the step is taken or its next state would leave the type. The Elm core
  does not change: its types take no value outside.
  - What to do: emit the core again. A caller that passed `nil` or `null` for an input
    without fields hears false now: pass `{}`, in Python the empty record.
- **0.5.3 and older could report a false temporal law as `:model-checked` when the
  machine declares `:fairness`.** When two moves lead from one state to the same next
  state, TLC could leave out an endless run that breaks the law. So a `:liveness`,
  `:leads-to` or `:always-eventually` law that is false could pass, in `prove` and in
  the TLC checker. Whether it did changed with the names in the spec. Invariants are
  not affected. Each fair move now has a fairness condition of its own, which reads
  only the state of the machine.
  - What to do: run `prove` again for every machine with `:fairness` and a temporal
    law. A bundle written by 0.5.3 or older is `:stale` in any case.
  - A `defmachine` compiled by 0.5.3 or older keeps its stamps until it is compiled
    again. Compile it again with the new bundle.
- **The `:tlc` checker answered `:holds`, with `:ok? true`, for a law that TLC never
  saw**: a misspelt id under `:properties`, or a law that the machine does not list as
  an invariant or a liveness law, such as a step law. Such an id is `:not-proven` now,
  with the detail `no such law in the plan of the machine`, as the `:ansatz` checker
  answers for an id it does not know. What to do: ask again, and correct the ids that
  are named so.
- An endless run that TLC reports without the name of a law now refutes the laws that
  are false on it. A failed model check that names no law is no evidence for any law.
- A law or a contract that reads a field of a map with an entry that is a type id
  alone, as in `[:map :t/n [:m :int]]`, gets an answer: the entry is the field
  `:t/n` of the type `:t/n`. It threw an IllegalArgumentException.
- A leaf that throws an `Error` settles its effect as `:ambiguous`. An error of
  the virtual machine is thrown again after that.
- Input that overflows the stack while it is read is refused with a row. It used to
  throw to the caller.
- `:bad-runtime` names the key.
- A glue preview returns no metadata on its states.
- **A machine that another one replaced no longer reads `:current`.** When a second
  `defmachine` in a namespace takes a method name of the first, the first can take no
  step any more, but `layer-stamp` of its protocol and constructors still said
  `:current`. It says `:missing` now, and so does a var that was removed from its
  namespace and defined again. Give two machines of one namespace different
  transition names, or a namespace each.
- `layer-stamp` of a value that is not a var, or of a var without a namespace, answers
  `:missing` when it carries a reference. It threw.
- **0.5.3 and older could report a false law as model-checked clean in the exported
  TLA+ module.** `[:in [:not a] s]` was written `~(a) \in S`, which TLA+ reads as
  `~(a \in S)`. So TLC could answer "No error has been found" for a law that is
  false in a reachable state, and could report a violation of a law that holds.
  A `:not` to the left of a comparison had the same defect when its argument is not
  a boolean: with a string field `s`, TLC passed `[:= [:not s] "b"]`, which is
  false. Such a `:not` now has parentheses of its own. What to do: if
  a law, a guard or an update has a `:not` directly under `:in`, a comparison,
  arithmetic, `:min`, `:max` or `:nth`, export the module again and run TLC again;
  do not rely on the earlier result.
- **The gate of a core emitter could pass a text with a wrong constant** in two cases:
  behind another threshold (`5000 <= a and 7000 <= b`) and on a field with a factor
  (`3 * a <= 30000`), also a negative one or in a sum of fields. The gate now asks
  cases on both sides of such a comparison. The cases beside the starting points are
  always all asked. The search on from them stops at
  `hive-domain.emit.web.probe/near-cases-limit` (6000) cases, and `:capped?` in the
  answer of the CLJC, JavaScript, Elm and Python gates says whether it did. What to do: emit again, with these gates, a core whose guards or
  invariants have such a comparison. The generated text of no language changes.
- The refusal `:web/no-directory` has the `:emitter`, like every other refusal.
- **An exported TLA+ module stated another law for `:quot` of a negative dividend.**
  It wrote `\div`, which rounds down: `-7 \div 2` is -4, where `[:quot -7 2]` is -3.
  The module now truncates toward zero for every sign of the dividend and the
  divisor. What to do: if a law, a guard or an update has a `:quot` whose dividend
  can be negative, export the module again and run TLC again. `prove` does not read
  this text, so this fault did not change its results.
- **A ClojureScript build with `:simple` or `:advanced` optimizations failed** with
  `JSC_EVAL_DECLARATION` as soon as it loaded the collection operators, which
  generated functions call: six functions had a parameter named `eval`. The compile
  gate of this repository now builds with `:simple`.
- `:in` of a field declared `:vector` was refused as `:unsupported-membership-source`
  when the state `:map` had a property besides `:closed`, such as `:description`.
- A quantifier inside the collection of another quantifier bound `expr_q1` twice
  in the exported TLA+, and SANY rejected the module. Each quantifier and each
  membership of an expression now has a name of its own.
- A TLA+ module that extends `Sequences` refuses the state fields `Seq`, `Len`,
  `Append`, `Head`, `Tail`, `SubSeq` and `SelectSeq` as
  `:invalid-field-identifiers`, and a machine named `sequences` is exported as
  `Machine_Sequences`. SANY and TLC cannot load either under the name it had.
- The compatibility check accepts pairs that fit and were refused:
  - The post half assumes what the caller's precondition says of the parameters.
    A caller that gives x >= 2 and wants a result >= 2 is met by a provider that
    returns x. Nothing is assumed of a state variable, since the call may change it.
  - The bounds of a field, as in `[:map [:n [:int {:min 2}]]]`, are used, not only
    those of a whole parameter.
  - `[:map]` is read like `:map`.
- Two of its refusals say more. `:type-not-contained` has `:detail
  :recursive-type` when a type names itself: such a type meets only one of the
  same form. The report lists under `:not-assumed-unchanged` the state the
  caller's postcondition reads and the provider's `:frame` leaves out: write
  `n = old/n` in the provider's `:post` to have it used.
- Two renders of one machine whose law has a quantifier are now equal.
- A type with the key `:registry` inside a property value (`:default`,
  `:json-schema/example`) or among the values of an `:enum` was refused with
  `:type-with-own-registry`. Only a `:registry` where Malli reads properties
  counts now.
- The search for a local registry visits a type that several fields share once.
  Its cost doubled with every level of such types.
- The kernel names of the conditions of a refinement tree no longer depend on
  `*print-namespace-maps*` or `*print-length*`, so what is proven at a REPL counts
  in a build.
- A state variable or an argument named like an operator does not change what a
  generated function or a Recife component computes.

### Documentation
- [doc/from-0.5.3.md](doc/from-0.5.3.md) says which answers of 0.5.3 and older could
  be wrong, which were right, and what to run again.
- [doc/ports.md](doc/ports.md) is a design note: how one machine can serve a browser,
  HTTP, MCP and other Clojure dialects, and what may then be called proven. Nothing of
  it is implemented.
- The tutorial shows, with the output of a run, that `OK` can leave invariants open
  and what a required proof then answers. It also says that a law that reads a
  `:double` gets no proof.
- `examples/README.md` says what is only tested in the example for any number of
  entries.
- `doc/first-use.md` says that the JSON Schema of a type has the names of the
  Clojure value (`order-id`), and the Proto facts have those of the wire
  (`orderId`).
- `doc/reference.md` says how the parameters of a law may be named, which fields
  the prover can read, and what `:assurance :proven` asks of an invariant.
- The README links a running example app, <https://todo-cbc.hive-mcp.com>.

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

### Documentation
- The README is new, for a reader who has never seen hive. Its long text is now
  `doc/reference.md`, and its release notes are in this file, under the version
  they belong to. Five small examples are new under `examples/`. A test compares
  every source and output the README shows with the examples.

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
  the constraint goes instead. A later version refuses the option. (This entry
  and the line named 0.5.0, but 0.5.0 to 0.5.3 accept it.) Generated output is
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

