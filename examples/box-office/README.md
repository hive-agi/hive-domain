# Box office: laws with evidence

A box office sells five seats, one at a time. The spec is
[src/box_office.cljc](src/box_office.cljc). It has three laws, and each one ends
with a different kind of evidence.

- `seats-add-up` is an **invariant**: it must hold in every state.
- `sold-out-in-the-end` is a **liveness** law: it must become true at some point.
- `total-is-seats-times-price` is a **relation** between the input and the
  output of the operation `charge`.

## Run it

You need a checkout of this repository, Java 21 or later and the Clojure CLI. The
command gives Java 3 GB of memory. The first run also downloads the prover and
the model checker. Run these commands from the root of the repository:

```bash
mkdir -p classes
clojure -J-Xmx3g -M:dev:test-tla:test-kernel:recife-test \
  -m hive-domain.workspace prove box-office
```

`prove` prints some technical lines and ends with these two:

<!-- prove: the end of the run -->
```text
OK 1 module(s) verified
NO EVIDENCE box-office: :tickets/total-is-seats-times-price :nonlinear-product
```

The second line names the law that nothing could prove or check, and why. `prove` also
writes `src/box-office.evidence.edn` (the evidence bundle) and
`src/certificates/` (the proofs). The bundle is long. This prints a short view
of it:

```bash
clojure -M:dev -m hive-domain.examples.evidence \
  examples/box-office/src/box-office.evidence.edn
```

<!-- prove: the summary -->
```text
seats-add-up: proven, 2 proofs checked by the kernel
sold-out-in-the-end: model-checked, holds in the model, 6 states visited
total-is-seats-times-price: unproven, no evidence
```

## How to read it

| Status | What happened | What it does not say |
|---|---|---|
| `proven` | The prover found a proof, and its kernel (a small program that checks proofs) accepted it. For an invariant there is one proof for the first state and one for each step. | It speaks about the spec, not about code you write by hand. |
| `model-checked` | The model checker TLC visited every state the machine can reach. The law held. | It speaks about this model, with its small numbers. Five seats say nothing about five hundred. |
| `tested` | Your function ran on examples, and the law held each time. | It says nothing about the inputs that were not tried. |
| `unproven` | There is no evidence. | It does not say that the law is false. |
| `failed` | The model checker found a way to break the law. The bundle keeps the way. | |

`total-is-seats-times-price` is `unproven` because it multiplies two values.
hive-domain does not give such a law to the prover. `prove` still says `OK`:
it fails when the machine breaks a law, or when no law at all has evidence. One open
law beside others does not make it fail. If a law must have evidence, write
`:assurance :proven` (or `:model-checked`, or `:tested`) in the law. Then `prove`
fails until the law has it. An invariant has it when it is proven on every machine that
lists it, also when it is false for a value that no machine reaches.

`prove` never answers `tested`, because it does not run your code. The example
[evidence.clj](../hive_domain/examples/evidence.clj) shows how to run a test and
record it.

## Break it

Add this law to `:laws`, and its name to the `:invariants` of the machine:

<!-- prove: the false law -->
```clojure
    :tickets/never-sold-out
    {:kind   :invariant
     :params {:state :tickets/hall}
     :assert [:> [:get [:var :state] :free] 0]}
```

Run `prove` again. Now it says `FAILED box-office`, with exit code 1. The
short view shows where the law breaks:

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
