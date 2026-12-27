# Generate glue for a proto machine

From the hive-domain checkout, with `protoc` on PATH, regenerate the nine-RPC fixture and run its JVM preview:

```sh
clojure -J-Xmx3g -M -e '(require (quote [hive-domain.workspace :as w])) (w/run "test/fixtures/glue/uci" ["gen"])'
clojure -J-Xmx3g -M -e '
(load-file "test/fixtures/glue/uci/src-generated/example/uci.cljc")
(let [{:keys [initial fire]} (example.uci/preview)
      steps (reductions (fn [{:keys [ok]} id] (fire ok id {}))
                        {:ok initial} [:uci/launch :uci/ready :uci/set-position :uci/go])]
  (prn (last steps))
  (prn (fire (:ok (nth steps 2)) :uci/go {})))'
```

The first result proposes `[:wire/go]` and `{:phase :searching :positioned true}` under `:ok`. The second tries Go before SetPosition and returns `{:error :refused :transition :uci/go :effects []}`. `fire` delegates to `transition/step` on the same finite domains as `defmachine`. An out-of-domain step result, including an update fault, is `:refused` with `:effects []`. Preview checks shape and model behavior, not whether the mapping is semantically correct or whether a leaf does what the name suggests. **Do not authorize dispatch from preview.** Its callers can reuse old state; `:effects` are proposals, not I/O.

## Opt in and check drift

Add `:glue` to a module's `domain-gen.edn` as in [the fixture](../test/fixtures/glue/uci/domain-gen.edn). In a workspace with the `:domain` alias, use `clojure -M:domain gen` and `clojure -M:domain check` as usual. No separate generator or generated directory is required. Without the key, neither the spec nor its namespace changes.

* Select one `:machine` and supply a **vector** of `:bindings`, one row per qualified transition, including observations and pure steps. A row has exactly `:transition`, `:direction` (`:command`, `:observation` or `:internal`) and `:effect` (`:pure` or one qualified name). No guards, updates, schemas or callbacks. The descriptor provides the request and response schema ids, even when the RPC response is not the machine state. Neither direction nor transport can be inferred from `NoInput`.
* Start with `:spec-hash "pending"`. Generation refuses with the expected `machine/declaration-hash` of the normalized spec, including `:metadata :proto/transition-outputs`. Review the proto, bindings and reported change before pinning it and regenerating. Enabling glue changes the spec hash; regenerate model evidence separately if used. The separate `:binding-hash` identifies the selected machine and its sorted transition/direction/effect rows. Reordering rows doesn't affect it. It does not identify leaf code or prove wiring.
* The trusted mapping is the reviewed `:glue` table, either passed directly to `hive-domain.glue/preview` or `hive-domain.glue.driver/driver`, or embedded by the build in the generated namespace. Generated `(preview)` and `(driver runtime)` derive from that table; they compare any presented manifest against all derived fields and discard it, including its metadata. The direct GLUE-1 call `(preview spec manifest)` is no longer accepted: pass the reviewed table as the second argument, optionally followed by the manifest. A manifest and the digest it carries are not a trust root. Review changes to the table and commit the generated diff, even for a mapping-only edit. This assumes the build artifact itself is trusted. No proof or model-check stamp passes from the spec, table or manifest to a leaf or journal row; independently observed conformance earns at most `:tested`.
* `(hive-domain.glue/defglue name <literal-compiled-spec> <literal-table>)` checks data during macro expansion. Pass literal maps, not vars or expressions. In `.cljc`, the stock reader selects a branch before the macro sees it; the macro checks the resulting literal and cannot reject discarded reader syntax. Ordinary `.edn` does not admit reader conditionals; malformed config errors include the path and reader line.

```sh
clojure -J-Xmx3g -M -e '(require (quote [hive-domain.workspace :as w])) (System/exit (:exit (w/run "test/fixtures/glue/uci" ["check"])))'
clojure -J-Xmx3g -M:test -n hive-domain.glue-test -n hive-domain.glue-driver-test
```

## Drive one owner (JVM)

Create one driver per session/resource. The result is a pair of capability maps. Hand callers only `:port` (`:description` with operation ids, `:snapshot`, `:submit!`), in the spirit of MachinePort's description/atomic invocation split without an adapter dependency or caller-supplied decision function. Give trusted integration code `:runtime`: `:observe!` and `:internal!` use the same owner but have different direction authority. The host independently services `:dispatch!` on a worker and `:tick!` on a timer. All submission functions take `[expected-version transition input]`, use the current state, and return a journal row. Version starts at zero. Finite plain EDN input is copied without metadata before the serialized decision (unsupported opaque input is refused). Pure success commits immediately; an effectful command returns `:reserved`, **not success**.

The runtime config supplies:

| Key | Contract |
| --- | --- |
| `:leaves` | `{effect (fn [intent done!] ...)}`. A leaf gets the input, effect, correlation and deadline, not the candidate state. It calls its own `done!` with `:ack` (operation confirmed), `:failure` (definitely not applied), or `:ambiguous`, now or asynchronously. Returning without calling `done!` does not count as an ack. Unknown reports and exceptions before settlement are ambiguous. Never ack a write merely because it was attempted. |
| `:failure-paths` | One `{transition {:transition internal-pure-id :input edn}}` route per effectful transition. Construction checks it is internal, pure and valid against every model-enabled pre-effect state. A failed, ambiguous, or expired intent applies that step to the **pre-effect** state, not to the speculative success state. |
| `:timeout-ns`, `:clock` | Positive relative timeout, and an optional fast monotonic nanosecond clock (default `System/nanoTime`). The deadline is fixed upon reservation. Inject the clock and manually invoke `:tick!` to exercise deadlines deterministically. |

There is one in-flight intent, no pipelining and zero automatic retries. Reservation, dispatch claim, and settlement are serialized; the leaf runs outside the owner lock. Only its correlated callback can settle that intent and only once. One worker may stall without preventing the separately serviced tick from settling the obligation. Ambiguity or expiry quarantines the owner; subsequent submissions return `:refused` with `:reason :quarantined`, and the pump claims nothing new. Late or duplicate callbacks cannot commit or clear quarantine. A claimed worker might already have issued I/O, or could be descheduled between claim and invocation. Expiry is a logical fence, not cancellation or rollback of physical I/O. Reconcile/replace the resource and owner before resuming after quarantine. The contract assumes the scheduler services the worker and tick, the clock advances, the host routes observations to the correct session, and trusted leaves report honestly and do not use side channels to write. It is not distributed exactly-once and does not establish external progress. The law-to-scheduler link is not enabled.

## Journal contract for independent replay

`((get-in driver [:runtime :journal]))` returns an immutable, append-only in-memory EDN vector in serialization order. Export its snapshot with `pr-str` (use unbounded `*print-length*` and `*print-level*`). Each decision row contains `:spec-hash`, `:binding-hash`, `:driver` (driver contract revision), `:intent-id` (owner-local), `:base-version`, `:transition`, `:input`, `:effects`, `:direction`, `:outcome` and resulting `:state-version`. Refusals name their `:reason`. `:deadline-ns` on an effectful row is a process-local clock reading, not a wall-clock timestamp. A failure outcome includes `:failure-step` with its own transition and input. An idle pump or no-op tick adds no row.

For replay from the spec's initial state, apply independent `transition/step` to the submitted transition on `:ack`, or to `:failure-step` on `:failure`, `:ambiguous`, or `:expired`. These rows increment state version. `:reserved`, `:dispatched`, `:refused` and `:fenced-late` do not advance it. `:dispatched` denotes authorization to invoke the leaf, not independently observed bytes. Replay can compare the binding/effects with an independent reviewed mapping and compare wire evidence from an external observer; a journal by itself is not that observer. This journal is not durable and does not bound retention; the pilot host should scope owner lifetime and handle exports as potentially sensitive input data.
