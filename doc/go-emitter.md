# Go core emitter (`:go/core`)

`hive-domain.emit.go` writes a dependency-free Go package (Go 1.21 or later:
it uses the builtin `min` and `max`) from ONE compiled DomainSpec machine:

```clojure
(go/render (domain/compile-domain spec) :horizon/follower
           {:package "horizon" :refusals {:horizon/save [:horizon/pass-still-reading
                                                          :horizon/last-read-behind-watermark]}})
;; => {:status :rendered :emitter :go/core
;;     :files {"follower.go" core "follower_test.go" replay} :order-clauses [...] ...}
(go/emit! compiled machine-id opts dir) ; gates, then writes the same two files
```

`render` takes the output of `hive-domain.core/compile-domain` and nothing
else: it trusts compile-domain for the closure of `:state-domain` under enabled
steps and does not re-check it, so a compiled map edited after compilation is
outside its contract. `:refusals` is the table
`hive-domain.case-export/export-cases` takes (see `named-guard`). `:file-stem`
names the files (default: the machine name). `:limit` is the export's
exploration limit.

`render` is pure. `emit!` first runs the Go gate in two steps, then writes:
step `:gate` (`resources/hive_domain/emit/go/gate/main.go`, standard library
only: parse with all errors, a byte compare against `go/format`, and
`go/types` over the core together with its test), then step `:test`, which
runs the generated test (`go test -count=1`, standard library only, so no
network) in a module `hive-domain.gate.invalid/<package>`, a dotted path that
never collides with a standard-library package (`sync`, `fmt`, `time` are legal
package names). A package either step rejects is refused and nothing is written.
Each step is bounded by `hive-domain.emit.go.gate/*timeout-ms*` (120 s by
default); past it the step's process group is killed and the answer is
`:go/gate-timeout`. It needs `go` on PATH (or `gate/*go*` bound to a path).
Measured on the horizon package: about 2.5 s for the gate step and 0.5 to
0.8 s for the test step.

## What it writes

- One struct per record, with `Validate()` and a checked constructor `NewX(...)`
  that answers an error for a value outside the TYPE.
- One string type per enum, with constants and `Valid()`.
- Per transition `T`: `TRefusal(s, in) Refusal` (first false conjunct, in
  declaration order), `TEnabled`, one `T<Field>(s, in)` per update, and the step
  `T(s, in) (State, Refusal, error)`.
- Per invariant, `Invariant<Id>(s) bool`, usable as a run-time assertion.
- A table-driven `_test.go` replaying EVERY exported case, plus the state
  validity table against the invariants. A Go function that disagrees with the
  model on any case turns it red (`hive-domain.emit.go-live-test`). It also
  feeds every record each out-of-type value (one past each finite bound, a
  non-member of each enum) and expects `Validate`, `NewX` and the step to
  answer an error.

## What the header claims

The claims are decided as data (`hive-domain.emit.go.claims/decide`) and the
header only prints them. Every claim needs an EXHAUSTIVE export: otherwise the
machine is refused (`:go/export-not-exhaustive`). The header names the model by
`model-hash` (a hash of the types, initial state, state domain, transitions,
refusals and invariants the emitter read); the `case-table hash` beside it is
case-export's spec-hash, which leaves out the types and the initial state.
Then exactly this, and nothing more:

1. The cases are exhaustive over the CHECK SCOPE: the states reachable from
   `:initial` times the declared `:input-domain`. Each field's values are
   printed: `a..b` only for a dense range, else the values (`{0, 3}`).
2. Each Go function is the model's expression for every value of the TYPE; the
   types are the run-time contract, enforced by `Validate` and `New...`.
3. No int64 operation overflows for any value of the type: every `+ - *` has
   its interval computed over the type bounds; otherwise the machine is refused.
4. "exhaustive up to order", per transition, only when every guard and update
   uses reads, boolean or enum literals, `min max if`, comparisons and the
   connectives (no integer literal, no `+ - *`), every int update provably stays
   in its field type, and the cases realise every weak order pattern of the ints
   read times every boolean and enum combination. Such an expression commutes
   with every strictly increasing map of the integers, so those cases decide it
   for every value of the type.

A next state inside the type but outside the check scope is NOT refused: the
type is the contract, the check scope is where the cases come from.

## What it refuses, by name

A refusal is `{:status :unsupported :reason ...}` with no text. Reached through
`compile-domain` output:

- the export: `:go/export-not-exhaustive` (no claim is ever derived from a
  prefix of the cases), `:go/case-export-refused` (a refusal of case-export,
  e.g. a `:refusals` table naming an unknown transition or repeating an id;
  its own reason is under `:case-export-error`);
- expressions: `:go/division-not-in-the-slice` (`quot`, `mod`),
  `:go/int64-overflow`, `:go/unsupported-read`, `:go/unsupported-literal`,
  `:go/untyped-enum-literal`, `:go/expression-inside-a-literal-set` (a vector
  member of an `:in` set, e.g. `#{[:get [:var :input] :b]}`: the model reads
  every member as a literal value and never evaluates it, so Go could only
  agree with the model by comparing against a vector; refused instead);
- types: `:go/unbounded-int`, `:go/optional-field`, `:go/inline-enum`,
  `:go/reference-to-non-enum`, `:go/enum-members-not-keywords`,
  `:go/unsupported-field-type` (strings, sets, nested maps, floats),
  `:go/open-record`, `:go/empty-record`, `:go/field-key-not-a-keyword`;
- names: `:go/field-name-collision` (two fields, or a field named like the
  generated `Validate` / `Valid`), `:go/parameter-name-collision` (two
  constructor parameters equal after the `Arg` suffix),
  `:go/identifier-collision`, `:go/invalid-package-name` (also a Go keyword or
  predeclared identifier), `:go/package-main` (`main` names a command, not the
  library the emitter writes; refused by render and by the gate before any
  process runs);
- the machine: `:go/refusal-arity-mismatch`, `:go/transition-state-differs`,
  `:go/unknown-update-field`, `:go/unknown-machine`;
- `emit!` only: `:go/gate-refused` (`:step` `:gate` or `:test`, the lines
  under `:lines`), `:go/gate-timeout` (a step past `*timeout-ms*`),
  `:go/gate-unavailable` (no `go` on PATH).

Kept as a second line of defence, but PRE-EMPTED by `compile-domain`, which
refuses these inputs first: `:go/empty-int-range`,
`:go/state-or-input-not-a-record`, `:go/unknown-field`, `:go/type-mismatch`,
`:go/not-an-enum-member`, `:go/membership-outside-a-literal-set` (an `:in`
over a non-literal throws inside compile-domain), `:go/unsupported-operator`.

## Worked example

`test/hive_domain/emit/go_fixtures.clj`, the horizon watermark decision of
a job that follows a journal, and its golden package under `test/hive_domain/golden/go/horizon/`;
the counter (an enum, an integer literal, `+`, an invariant, three refusals)
under `test/hive_domain/golden/go/counter/`.
