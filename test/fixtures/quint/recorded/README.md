# Recorded Quint 0.35.0 answers

Real runs of `quint` 0.35.0 (npm `@informalsystems/quint`, Apalache 0.62.4,
TLC 2026.12.06) on the fixtures beside this directory. Each case holds the
argv (`command.txt`), the exit status (`exit.txt`), the wall time in
milliseconds (`wall-ms.txt`), and the untouched stdout and stderr.

The unit tests read these instead of running the tool, so the parser and the
judge are pinned to what the tool really says. Wall times are one real
measurement each; the tests never compare them exactly.

## Cases

| case | fixture | command | exit | answer |
|---|---|---|---|---|
| `typecheck-ok` | `counter_behaviour.qnt` | `typecheck` | 0 | silent, no output at all |
| `typecheck-error` | `type_error.qnt` | `typecheck` | 1 | stderr `Error [QNT000]: Couldn't unify int and str`, tail `error: typechecking failed` |
| `invariant-holds` | `counter_behaviour.qnt` | `verify … --invariant bounded` | 0 | stdout `Model checking completed. No error has been found.`, tail `[ok] No violation found (…ms).` |
| `invariant-violated` | `counter_behaviour.qnt` | `verify … --invariant tooLow` | 1 | stdout `Error: Invariant q_inv is violated.` plus the state trace; stderr `error: found a counterexample` |
| `temporal-holds` | `counter_behaviour.qnt` | `verify … --no-invariant --temporal settles` | 0 | stdout `No error has been found.`, tail `[ok] No violation found (…ms).` |
| `temporal-violated` | `counter_broken_liveness.qnt` | `verify … --no-invariant --temporal settles` | 1 | stdout `State 5: Stuttering` plus `[violation] Found an issue (…ms).`; stderr `error: found a counterexample` |
| `unknown-name` | `counter_behaviour.qnt` | `verify … --invariant noSuchInvariant` | 1 | stderr `error: [QNT404] Name 'noSuchInvariant' not found (given with --invariant)`, then `error: Argument error` |

## Markers the parser keys on

- An invariant has held when the exit is 0 and the stdout tail carries
  `No violation found`.
- An invariant has been violated when the exit is 1 and the stdout carries
  `Invariant q_inv is violated`, or the exit is 1 and the temporal run shows a
  `Stuttering` state, or stderr carries `found a counterexample`.
- Anything else with a non-zero exit is an error, not a violation: a refused
  flag name is an error even though its exit status is the same 1 a violation
  reports, which is exactly why the exit status alone cannot decide.

## Known limit: deadlock

The `behaviour` task does not check for deadlock. A model whose only action is
disabled at a reachable state is reported as holding: `deadlock.qnt` (the
`deadlock-holds` case above) exits 0 with `[ok] No violation found`, because
`quint verify` on the TLC path has no deadlock check. The live test
`the-known-gap-a-deadlocking-model-still-comes-out-holding` pins that answer so
a later fix has to change it deliberately.

Note the reserved names: Quint refuses a module-level `action next` because
`next` is a builtin, so the fixture's composed action is `advance`.
