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

* Select one `:machine` and supply a **vector** of `:bindings`, one row per qualified transition, including observations and pure steps. A row has `:transition`, `:direction` (`:command`, `:observation` or `:internal`) and `:effect` (`:pure` or one qualified name). Effectful rows may include `:failure {:transition <internal-pure-id> :input <edn>}`. If omitted, exactly one internal pure transition and one input for that transition must exist; otherwise generation refuses and names the candidates. The generated table writes out the selected routes for review. No guards, updates, schemas or callbacks. The descriptor provides the request and response schema ids, even when the RPC response is not the machine state. Neither direction nor transport can be inferred from `NoInput`.
* Start with `:spec-hash "pending"`. Generation refuses with the expected `machine/declaration-hash` of the normalized spec, including `:metadata :proto/transition-outputs`. Review the proto, bindings and reported change before pinning it and regenerating. Enabling glue changes the spec hash; regenerate model evidence separately if used. The separate `:binding-hash` identifies the selected machine and its sorted transition/direction/effect/failure rows. Reordering rows doesn't affect it. It does not identify leaf code or prove wiring.
* The trusted mapping is the reviewed `:glue` table, either passed directly to `hive-domain.glue/preview` or `hive-domain.glue.driver/driver`, or embedded by the build in the generated namespace. Generated `(preview)` and `(driver runtime)` derive from that table; they compare any presented manifest against all derived fields and discard it, including its metadata. The direct GLUE-1 call `(preview spec manifest)` is no longer accepted: pass the reviewed table as the second argument, optionally followed by the manifest. A manifest and the digest it carries are not a trust root. Review changes to the table and commit the generated diff, even for a mapping-only edit. This assumes the build artifact itself is trusted. No proof or model-check stamp passes from the spec, table or manifest to a leaf or journal row; independently observed conformance earns at most `:tested`.
* `(hive-domain.glue/defglue name <literal-compiled-spec> <literal-table>)` checks data during macro expansion. Pass literal maps, not vars or expressions. In `.cljc`, the stock reader selects a branch before the macro sees it; the macro checks the resulting literal and cannot reject discarded reader syntax. Ordinary `.edn` does not admit reader conditionals; malformed config errors include the path and reader line.

```sh
clojure -J-Xmx3g -M -e '(require (quote [hive-domain.workspace :as w])) (System/exit (:exit (w/run "test/fixtures/glue/uci" ["check"])))'
clojure -J-Xmx3g -M:test -n hive-domain.glue-test -n hive-domain.glue-driver-test
```

## Write a host (JVM)

The generated namespace also holds the host side. A person writes one leaf per effect and the timeout; [the fixture's host](../test/fixtures/glue/uci/src/example/uci_host.clj) is the whole of it for the nine RPCs.

```clojure
(def engine (uci/host {:timeout-ns 2000000000 :leaves {:engine/start start-leaf ...}}))
(uci/request-launch! engine {})      ; {:outcome :reserved ...}: accepted, not done yet
(uci/observe-ready! engine {})       ; :ack, or :buffered while Launch is in flight
((get-in engine [:port :snapshot]))  ; :state :version :in-flight :last-settled :quarantined? :buffered
((get-in engine [:runtime :stop!]))  ; the steps that were never delivered
```

* `(host-config)` returns the config to fill in, with every leaf named and `nil`. A host does not start until each leaf is a function and `:timeout-ns` is set. Errors name the key or the effect.
* There is one function per transition: `request-x!` for a command, `observe-x!` for an observation, `internal-x!` for an internal step. Two transitions that would share a name are refused at generation. The version is read for you. A command takes an optional third argument, the version its caller decided on, and is refused as `:stale-version` when the owner has moved, or when steps are buffered and it names a version that the owner has not reached.
* `(host config)` runs a worker and a tick on daemon threads. An observation or internal step that arrives while an effect is in flight answers `:buffered` and is delivered in order once the effect settles. A command is never queued: it is refused as `:busy`. The buffer holds `:buffer-limit` steps (default 1024); one more is refused as `:buffer-full`.
* **`:reserved` and `:buffered` are not success.** `:last-settled` in the snapshot tells how the last effect ended.
* `:report` gets the rows that need attention: `:failure`, `:ambiguous`, `:expired`, `:unreported` (a leaf returned an outcome and had not called `done!`; the row names the transition and the effect), a refused observation or internal step that was buffered or found the buffer full, `:undelivered` and `:loop-failed`. Without the hook the host prints one line to `*err*`, without the input. The hook runs on the thread that found the row, after the host is unlocked, so it may use the host; a slow hook still delays that thread, which can be the worker or the tick. `:clock` and `:redact-refused` do run while the host is locked and must not wait for another thread that uses it.
* **A buffered step leaves the buffer with a journal row or a report.** When its delivery throws, for example because the clock does, it stays first and the worker tries again. After the third failure it is given up and reported as `:undelivered`, with the transition, the direction and the error. Nothing overtakes it meanwhile: later observations wait behind it, and a command is refused as `:undelivered-step`.
* A fault in a loop is reported as `:loop-failed` and the loop goes on. Only an error of the virtual machine (not a `StackOverflowError`), or an interrupt of a loop's thread from outside a leaf, ends the service. So does such an error in the `:report` hook itself. The report has `:ended? true`; a hook that throws again can miss it, so do not rely on the report alone: every further step is refused as `:loop-ended` in any case.
* **A caller can get an error for a step that was accepted.** A caller's `observe-x!` can deliver an earlier buffered step first. When that step is refused and `:report` throws an error of the virtual machine for it, the caller gets that error although its own effect may be `:reserved`. After such an error look at the journal; do not send the step again.
* **Every accepted effect ends in exactly one of four ways**: its leaf is run, a journal row settles it without a run, it is reported as refused or `:undelivered`, or `:stop!` returns it. As soon as one of the two loops has ended, whatever the way, nothing more is reserved. What is buffered stays there for `:stop!`. The effect in flight keeps its deadline: it is settled by its leaf or expires, and is reported as usual, also when both loops have ended. An effect that was reserved and not yet begun expires without a run, unless the worker was already about to begin it: its leaf can then start just after the loop ended or `:stop!` returned. The threads leave when nothing is in flight and no leaf runs. While `:clock` keeps throwing, nothing can expire: they stay and report `:loop-failed` at every tick. Call `:stop!` for what is buffered, then replace the host.
* An interrupt that arises while a leaf runs is that leaf's own: the next leaf does not see it.
* `:tick-ms` defaults to a tenth of the timeout, between 1 and 100. After `:stop!` the deadline is kept until nothing is in flight.
* `hive-domain.glue.host/open` builds the same host without threads around the generated `driver`; the caller runs `:step!` and `:tick!`. Use it in tests, with an injected `:clock`. `:step!` throws the fault of a buffered step that it could not deliver, and leaves an interrupt set on the thread that called it. After `:stop!` it delivers nothing, but **it still runs the leaf of an intent that was reserved before the stop**; do not call it again when that effect must not happen. The intent then expires at the next `:tick!` after its deadline. The worker of a threaded host does not begin another leaf once it sees the stop.

What the author still has to know:

1. A leaf must call `done!`.
2. `:failure` means definitely not applied. When that is not certain, the answer is `:ambiguous`.
3. After `:ambiguous` or `:expired` the owner is quarantined: replace the resource and the host.
4. The timeout must be longer than the slowest honest leaf, including the time it waits for the worker.
5. A leaf that blocks stops the worker, not the deadline.

## Drive one owner (JVM)

The generated host runs this driver. Use the driver directly when you need another scheduler.

Create one driver per session/resource. The result is a pair of capability maps. Hand callers only `:port` (`:description` with operation ids, `:snapshot`, `:submit!`), in the spirit of MachinePort's description/atomic invocation split without an adapter dependency or caller-supplied decision function. Give trusted integration code `:runtime`: `:observe!` and `:internal!` use the same owner but have different direction authority. The host independently services `:dispatch!` on a worker and `:tick!` on a timer. All submission functions take `[expected-version transition input]`, use the current state, and return a journal row. Version starts at zero. Finite plain EDN input is copied without metadata before the serialized decision (unsupported opaque input, and input nested more than 256 collections deep, is refused as `:invalid-input` with a row that does not hold it). Pure success commits immediately; an effectful command returns `:reserved`, **not success**.

The runtime config supplies:

| Key | Contract |
| --- | --- |
| `:leaves` | `{effect (fn [intent done!] ...)}`. A leaf gets the input, effect, correlation and deadline, not the candidate state. It calls its own `done!` with `:ack` (operation confirmed), `:failure` (definitely not applied), or `:ambiguous`, now or asynchronously. Returning without calling `done!` does not count as an ack. Unknown reports and exceptions before settlement are ambiguous. Never ack a write merely because it was attempted. |
| `:report` | Optional fast callback for failures, expiry, ambiguity and a leaf returning an outcome instead of using `done!`. The `:unreported` row names the effect and settles nothing. |
| `:redact-refused` | The journal keeps refused input too, and without a limit. This optional function from input to plain EDN chooses what a refused row keeps, for example `(constantly nil)`. It is called for every input that can be read, accepted or not, before the decision. When it throws (an assertion or a stack overflow included) or its result is not plain EDN, a refused row keeps the marker `:hive-domain.glue.driver/redacted` instead, and the decision is the same. Only an error of the virtual machine, such as `OutOfMemoryError`, is thrown to the caller. Accepted input is not redacted because replay needs it. |
| `:timeout-ns`, `:clock` | Positive relative timeout, and an optional fast monotonic nanosecond clock (default `System/nanoTime`). The deadline is fixed upon reservation. Inject the clock and manually invoke `:tick!` to exercise deadlines deterministically. |

On failure, ambiguity, or expiry, the reviewed route runs against the **pre-effect** state. It must be enabled in every model-enabled pre-effect state; if it can produce the success state from a reachable pre-effect state, construction refuses unless the row explicitly supplies `:same-as-success` inside `:failure` with a nonblank reason. UCI Crash goes to `:failed` on failed release instead of `:down`; Launch cannot start a new engine there. The port's `:last-settled` reports the latest effect's intent id, transition, outcome and resulting version; pure steps do not replace it. `:in-flight` means an effect still has no settled outcome.

There is one in-flight intent, no pipelining and zero automatic retries. Reservation, dispatch claim, and settlement are serialized; the leaf runs outside the owner lock. Only its correlated callback can settle that intent and only once. One worker may stall without preventing the separately serviced tick from settling the obligation. Ambiguity or expiry quarantines the owner; subsequent submissions return `:refused` with `:reason :quarantined`, and the pump claims nothing new. Late or duplicate callbacks cannot commit or clear quarantine. A claimed worker might already have issued I/O, or could be descheduled between claim and invocation. Expiry is a logical fence, not cancellation or rollback of physical I/O. Reconcile/replace the resource and owner before resuming after quarantine. The contract assumes the scheduler services the worker and tick, the clock advances, the host routes observations to the correct session, and trusted leaves report honestly and do not use side channels to write. It is not distributed exactly-once and does not establish external progress. The law-to-scheduler link is not enabled.

## Journal contract for independent replay

`((get-in driver [:runtime :journal]))` returns an immutable, append-only in-memory EDN vector in serialization order. Export its snapshot with `pr-str` (use unbounded `*print-length*` and `*print-level*`). Each decision row contains `:spec-hash`, `:binding-hash`, `:driver` (driver contract revision), `:intent-id` (owner-local), `:base-version`, `:transition`, `:input`, `:effects`, `:direction`, `:outcome` and resulting `:state-version`. Refusals name their `:reason`. `:deadline-ns` on an effectful row is a process-local clock reading, not a wall-clock timestamp. A failure outcome includes `:failure-step` with its own transition and input. An idle pump or no-op tick adds no row.

Check a journal, or an exported one that was read back, with `(hive-domain.glue.journal/check spec table rows)`. It answers `{:ok {:state :version :quarantined?}}`, or the first row that the reviewed table does not allow: `{:error :hive-domain.glue.journal/violation :reason :index :intent-id :transition}`. Besides the replay below it requires that a transition is enabled when it is reserved, that direction and effects are those of the reviewed row, that an intent is dispatched once and settled only after that (only expiry may come before), that a failure takes its reviewed route, that nothing is reserved after quarantine, that each row names this driver revision, and that a row which settles an effect has the right `:quarantined?`.

It does not check the following, and none of it changes the replayed state. An accepted journal is not evidence that a leaf did what it reported.

* Whether a refusal was justified, or its `:reason`.
* Whether the journal is complete: every prefix is accepted, the empty journal and `nil` included. Compare the answer with the snapshot.
* Whether `:deadline-ns` is present.
* `:reported` on a `:fenced-late` row, and whether such rows, or `:unreported` ones, were removed, repeated or moved.
* Keys that do not belong to the row, for example `:failure-step` on an `:ack`.

For your own replay from the spec's initial state, apply independent `transition/step` to the submitted transition on `:ack`, or to `:failure-step` on `:failure`, `:ambiguous`, or `:expired`. These rows increment state version. `:reserved`, `:dispatched`, `:refused`, `:unreported` and `:fenced-late` do not advance it. `:dispatched` denotes authorization to invoke the leaf, not independently observed bytes. Replay can compare the binding/effects with an independent reviewed mapping and compare wire evidence from an external observer; a journal by itself is not that observer. This journal is not durable and does not bound retention; the pilot host should scope owner lifetime and handle exports as potentially sensitive input data.
