# Stage-one self-bootstrap

Two finite decision leaves are specified in
`dev-resources/hive_domain/bootstrap/trees.edn` and compiled through
`hive-domain.refine.lower/defrefined`:

| Decision | Complete input domain | Kernel certificates |
|---|---|---:|
| `stamp-below?` | reached and required ranks, each -1..3 (25 pairs) | 3 |
| `bundle-currency` | bundle present, schema valid, spec hash equal (8 triples) | 4 |

The committed runtime namespace is
`src/hive_domain/bootstrap/decisions.clj`. Both refinement stamp checks and
the evidence assurance rank comparison use `stamp-below?`.
`evidence/status` uses `bundle-currency`; its adapter keeps the previous
short-circuit behavior (no spec hash for a missing/invalid bundle).

The build is staged: the compiler depends on evidence, so these leaves are
emitted before the next kit loads them. The generated namespace has no
compiler or kernel dependency. The source is generated, not a second
handwritten decision implementation. A kernel-enabled test checks exact
regeneration (only generated local names are normalized), compiles both
functions at `:proven`, and compares them against the old decisions on
**every** finite input. A defective twin for each tree must be refused at
macro compilation with an obligation and a counterexample. Missing,
stale and unsupported bundles refuse too.

## Reproduce

Run in the repository root with the optional kernel dependencies:

```clojure
(require '[clojure.java.io :as io]
         '[hive-domain.bootstrap :as boot]
         '[hive-domain.proof :as proof]
         '[hive-domain.tools :as tools])
(def backend (proof/ansatz-backend (tools/ansatz-ports (io/file boot/certificate-dir))))
(boot/prove! backend)
(boot/emit!)
```

Use the `:dev:test-kernel` aliases for this REPL. Check the committed artifacts
without proof search with `(boot/check-certificates backend id)` for each
id in `(boot/trees)`. The test gate is:

```sh
clojure -J-Xmx2g -J-Dhive.kg.backend=datascript -M:dev:test:test-kernel
```

The kernel test checks each stored artifact against today's full theorem
(name, binders and proposition), and requires seven distinct theorem names
and artifact addresses. Compiling a tree checks the rules certificate and that
each certificate of its bundle states what the tree and its `:vars` give; it does
**not** run the kernel. The kernel-enabled gate must
pass before accepting regenerated output. A source edit to the committed
output alone is caught by that gate, not by an ordinary consumer require.

## Limits and trusted base

This is not a proof of the compiler or the whole kit. The certificates cover
only the finite leaf inputs listed above. In particular:

- Reading a bundle, checking its arbitrary EDN schema, normalizing a spec,
  traversing it canonically, hashing bytes and comparing hash strings remain
  handwritten adapters. Their full implementation is outside the present
  Expr/Ansatz fragment. No language extension is introduced here.
- Converting stamp keywords to ranks remains handwritten. The two existing
  ladders keep their distinct unknown defaults (-1 for refinement, 0 for
  assurance); tests exercise both adapters.
- The Ansatz kernel, its allowed axioms, hive-ansatz's refinement-rules
  certificate, the finite encoding, and the term-to-Clojure/JVM lowering
  remain trusted. Exhaustive equivalence is a test of the lowering, not a
  kernel proof of Clojure.
- All seven certificates were checked again with the verifier that follows the
  closure of the axioms. `tools/artifact-verdict` was assessed last and left
  unchanged: its ordered
  I/O, exception handling, declaration searches, string prefixes, kernel
  term elaboration, axiom-closure traversal and conditional import cannot
  be expressed in the present finite Expr fragment. Eager boolean inputs
  would change effect order and failure precedence, not prove that verifier.
  Stage one therefore remains partial, with these two leaves established.
- Stages 2 (per-projection checking) and 3 (proto transition equivalence) are
  not implemented.
