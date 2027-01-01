# Composition: deriving the interaction of declared systems

Design note, no code. Branch `docs/composition-design`, cut from staging 1070fd8 (v0.2.24).
Theme: correctness by construction: one declaration is the single source, everything else is
derived from it, a lowering refuses what it cannot express, and a stamp says exactly what was
established. This note is held to the same rule: section 0.1 says which of its own claims are
designed, measured, argued in prose only, or assumed. Provenance (the decisions behind it, in
order) is in appendix B; no fact in the body depends on a source outside this
repository.

> **Status of this note**
>
> - **Designed** (nothing implemented): the `:systems` declaration (2), families (2.2), the
>   product machine with an explicit reachable state domain (1.4), the lifted-move check (4.3),
>   the medium catalogue (5), ghost fields (7), the fault matrix (9), the system bundle (11),
>   the namespaces (13).
> - **Measured** (printed by the babashka model committed under `doc/composition/model/`,
>   commands in 9.3): for the fixed todo x reminder product 45 moves, 2780 reachable states,
>   13986 edges, 8 dead states, 300 cross obligations for the script's read sets, 444 of 990
>   independent move pairs; and the reachable counts of the fault variants listed in 9.3.
>   Nothing was run through the kernel, recife or TLC. Every other number, including every
>   obligation total of 4.4 (2162, 331, 598), is TARGET.
> - **Argued in prose only**: the interference-freedom argument (Owicki-Gries, 4.3), which the
>   lifted-move check of 4.3 turns into a per-move data check but does not itself prove; the
>   exactness of ghost erasure (7); the exactness of the length split (3.2); the safety-only
>   assume-guarantee rule (6.2), cited, not re-proven.
> - **Assumed**: every medium (queue, topic, database row, network). A medium is a named
>   assumption carried in every stamp (5.2), never a proof. Real media are covered only by
>   adapter conformance against the medium model, which is a test (6.1, 9).

Every claim about existing code carries `file:line` on staging 1070fd8, re-checked for this
revision. Words used before they are defined are in the glossary, appendix A; the properties
P1-P6 and failure modes F1-F7 of the toy are defined in section 1.0.

## 0. The idea in one paragraph

A user declares each system once (a DomainSpec, ideally generated from proto). When two systems
touch, the user writes one small `:link`: which message type one side emits, which message type
the other side consumes, and through which **medium** (a queue, a topic, a database row, a lossy
call). Everything else is derived: the product machine, the cross-system laws that follow from the
link, the kernel obligations, the recife processes for model checking, the product machine for
`hive-test.stateful`, and a **fault matrix** that weakens one medium assumption at a time. A medium
is a named assumption, never a proof. A stamp on the composite says "proven, given assumptions
A1..An" and lists them. The cost stays low because a law proven for one component is not proven
again unless the other side writes what it reads (interference freedom), and that condition is
checked per generated move as data (4.3), not argued.

What the fault matrix replaces, stated exactly: the hand-written **single-fault** integration
cases, at the declared bounds, against the catalogue's medium models. Pairwise faults are opt-in
(9). A real broker or database is covered only by adapter conformance against its medium model,
which is a test, not a proof (6.1). The matrix does not cover timing (15).

### 0.1 What each kind of evidence establishes

| evidence | what it ranges over | stamp |
|---|---|---|
| kernel proof (Ansatz, through `lower/inductive` and `proof/prove!`) | every state of the declared state TYPE: induction (init, and every step from any typed state satisfying the invariants its certificate lists under `:assumes`, all of them proven too) | `:proven` |
| model check (TLC run by recife, driven by hive-recife) | the REACHABLE state graph of the Clojure step function, from the declared initial state, at the declared bounds | `:model-checked`, backend `:recife`, with the distinct-state count |
| our explorer (`hive-test.stateful` on the product, or `system/product`'s own search) | the same reachable set, enumerated in Clojure | used for counts, mutants and trace generation; never a stamp stronger than `:tested` |
| adapter conformance (hive-test) | finitely many traces replayed on handwritten code | `:tested`, with seeds |
| medium model | nothing is checked: it is the assumption the other rows are relative to | carried in `:assumptions`, never a status |

A `:model-checked` stamp is not a TLA+ proof, and recife's generated module is not standalone
TLA+: every step and invariant in it is an operator overridden in Java that calls back into
Clojure (recife fork `src/recife/core.clj`, the `reg` and `invariant` operator overrides).

## 1. Derivation: what the user writes and what is generated

### 1.0 The toy, its properties P1-P6 and failure modes F1-F7

The worked example is two machines. Both are written today as flat DomainSpec machines; neither
is in this repository yet (they are the next examples to add, `examples/hive_domain/examples/`).

**`:todo/list`** (todo). Three slots, a limit of 2 live todos, ids allocated in order and never
reused. Fields: `slot-1..3` in `[:enum :free :open :done :gone]`, `next` in `[:int {:min 1
:max 4}]` (next id to allocate; 4 = all used), `live` and `done` in `[:int {:min 0 :max 3}]`
(one above the limit, so an add over the limit lands inside the type). Initial: every slot
`:free`, `next 1`, `live 0`, `done 0`. Transitions, per id r in 1..3 (15 in all): `add-r`
(guard `next = r` and `live < 2`; slot-r `:open`, next+1, live+1), `complete-r` (`:open` to
`:done`, done+1), `reopen-r` (`:done` to `:open`, done-1), `remove-open-r` (`:open` to `:gone`,
live-1), `remove-done-r` (`:done` to `:gone`, live-1, done-1). Its 25 invariants are listed in
4.4.

**`:reminder/outbox`** (reminder). Per id r: `req-r` in `[:enum :none :queued :sent
:cancelled]`, `sent-r` in `[:int {:min 0 :max 2}]` (provider deliveries; 2 is headroom for the
duplicate defect), `ack-r` in `[:enum :none :pending :acked]`. Transitions per r:
`request-r` (consumes a `Requested`; `req-r = :none` to `:queued`); `cancel-r` (consumes a
`Cancelled` while `req-r = :queued` and `sent-r = 0`; to `:cancelled`); `cancel-late-r`
(consumes a `Cancelled` in every other state; changes nothing, see 2.3); `deliver-r` (`req-r =
:queued`, `ack-r = :none`, `sent-r = 0`; sent+1, ack `:pending`); `confirm-r` (the keyed lookup
of an idempotent provider: `req-r = :queued`, `sent-r = 1`, `ack-r = :none`; ack `:pending`);
`ack-r` (`:pending` to `:acked`, `req-r` to `:sent`); `lose-ack-r` (`:pending` to `:none`: the
provider answered and the reply was lost). The provider call inside `deliver`/`confirm`/`ack`/
`lose-ack` is the `provider` link of 9.1, inlined. Initial: every `req-r = :none`, `sent-r = 0`,
`ack-r = :none`.

The component laws named later (4.4), in full: todo's `free-iff-unallocated-r` is the pair
`[:implies [:= slot-r :free] [:<= next r]]` and `[:implies [:<= next r] [:= slot-r :free]]` (an id
at or above `next` is unused, one below it is never free again). The reminder's
`sent-at-most-once-r` is `[:<= sent-r 1]` (P2); `cancelled-sent-nothing-r` is
`[:implies [:= req-r :cancelled] [:= sent-r 0]]`; `sent-only-when-queued-or-sent-r` is
`[:implies [:>= sent-r 1] [:in req-r #{:queued :sent}]]`. (Field reads abbreviated: `slot-r`
stands for `[:get [:var :state] :slot-r]`.)

Properties of the composite (the names are used throughout):

| id | statement | kind | who owns it |
|---|---|---|---|
| P1 | no reminder for a removed todo, restated (9.2): per r, `req-r = :queued` and `sent-r = 0` and `slot-r = :gone` imply a `Cancelled(r)` is in the channel | safety, cross law | written by the user |
| P2 | at most one provider delivery per todo: `sent-r <= 1` | safety | a reminder component law (`sent-at-most-once-r`), not derived |
| P3 | conservation per link and id: emitted = consumed + in flight | safety, cross law | derived from the link (ghost counters, 7) |
| P4 | the channel never overflows: `len <= capacity` | safety, cross law | derived from the medium capacity |
| P5 | eventual delivery: `req-r = :queued` leads to `req-r` in `{:sent :cancelled}`, under WF(consume), WF(deliver), SF(ack) | liveness | derived from medium kind and consumer; model-checked only |
| P6 | no deadlock outside the declared `:terminal` set | deadlock | model-checked only |

Two more derived cross laws per id appear in the counts: **port-r** (a `Requested(r)` at the
head of the channel implies `req-r = :none`: the consumer can accept it) and **allocated-r**
(`req-r ≠ :none` implies `slot-r ≠ :free`: a reminder exists only for an allocated id).

Failure modes, each one broken variant of the composite:

| id | failure | broken variant |
|---|---|---|
| F1 | reminder for a removed todo | consume `Requested(r)` while the todo was already removed (needs F4 or F3 to happen in the fixed design) |
| F2 | duplicate delivery after a lost ack | `deliver-r` without the conjunct `sent-r = 0` (no idempotency key) |
| F3 | lost message on overflow | the producer's back-pressure conjunct `len < capacity` removed, the push dropped when full |
| F4 | reordering | requests and cancels on two channels instead of one FIFO |
| F5 | starvation | SF(ack) weakened to WF(ack) |
| F6 | deadlock at a full channel | consume additionally guarded on `ack-r = :none` |
| F7 | id reuse across machines | the todo component's `id-reuse` twin: `add-r` without `next = r` |

### 1.1 What the user writes for todo x reminder (8 lines)

```clojure
{:systems
 {:pg/todo-reminder
  {:components {:todo :todo/list, :reminder :reminder/outbox}
   :links [{:id :requests  :from [:todo :emits :todo.v1/Requested]
            :to [:reminder :consumes :todo.v1/Requested]
            :medium {:kind :medium/fifo :capacity 2 :fault #{}}}
           {:id :cancels   :from [:todo :emits :todo.v1/Cancelled]
            :to [:reminder :consumes :todo.v1/Cancelled] :medium {:same-as :requests}}]
   :laws [:pg/no-reminder-for-removed]}}}
```

An endpoint names a role and a MESSAGE TYPE, never a transition. The producing transitions are
the role's transitions whose `:emits` names that type; the consuming transitions are the role's
transitions whose `:consumes` names it (2.1). `:same-as` puts both message types in ONE FIFO,
which is the fix for F4 (section 9). The only law the user writes by hand is the one
cross-system property that is about the business (P1). P3, P4, P5, P6 and the port and
allocated laws are derived (table 1.3); P2 is a law of the reminder component.

What each component must already declare, in its own DomainSpec, so that the link can be checked:

- `:emits` on a transition of the producer (`add-r` emits `Requested{id r}`; `remove-open-r` and
  `remove-done-r` emit `Cancelled{id r}`). New optional key on TransitionDef (schema.cljc:62-72 is
  a closed map, so the key must be added there).
- `:consumes` on a transition of the consumer, with the binding of 2.1: `request-r` consumes
  `Requested` and accepts exactly the payloads `{:id r}`. The message payload becomes the
  transition's `:input`; its input domain must contain every payload it is offered (2.1).

### 1.2 Port matching (interface automata)

A **port** is a pair (message type, direction). The derivation reads the output ports of each
component (types named in `:emits`) and the input ports (types named in `:consumes`). The rule:

| case | result |
|---|---|
| a link names an output port and an input port of the same message type | accepted |
| a link is omitted, and exactly one output of A and one input of B share a message type | **candidate**, printed by `system/candidates`; never linked silently |
| several producing transitions emit the same type (todo's `remove-open-r` and `remove-done-r` both emit `Cancelled`) | accepted: each becomes its own producer move pushing onto the one link; a port is the type, not the transition |
| several consuming transitions consume the same type | accepted only when their acceptance is a partition: for every (consumer state, payload) at most one of them is enabled. Checked by enumeration over the consumer's state domain and the payload domain; two enabled at once is refused `:ambiguous-port` naming both transitions and the state; none enabled for a payload the producer can emit is `:uncovered-message` below. `cancel-r` and `cancel-late-r` are such a partition |
| two links name the same (role, direction, type) | refused `:ambiguous-port` naming both links (a message would have two destinations) |
| an output with no consumer in any link | refused `:unconsumed-output` (the message would be lost by construction) unless the link declares `:sink true` |
| an input with no producer | refused `:unmatched-input` naming the consumer transition |
| message types equal by name but not by schema (different field sets or ranges) | refused `:port-type-mismatch` with both Malli forms |
| the consumer's input domain does not cover every value the producer can emit | refused `:uncovered-message` with the first uncovered value (this is interface-automata compatibility: every output the environment can produce must be accepted) |

The shared proto message is the contract: both sides compile it from the same `.proto`, so the
schema comparison is equality of the normalized Malli form. The last row is decidable here because
message domains are finite (as transition input domains are today, schema.cljc:67).

For an operation port (a `:medium/request-reply` link) the derivation emits the two standard
contract-compatibility obligations (the required-versus-provided shape of behavioural
subtyping): the caller's required precondition implies the server's provided precondition, and
the provided postcondition implies the required postcondition. It does not invent a second
shape.

### 1.3 What is generated

| artefact | from | where it lands |
|---|---|---|
| product machine (flat fields, flat transitions) | components + link + medium model | a `MachineDef` under `:machines`, id `<system>/product`, carrying an explicit `:state-domain` = its reachable set (1.4) |
| medium fields and transitions | medium catalogue entry (section 5) | inside the product machine, named by the scheme of 3.2 |
| allocated law per id | `:emits`/`:consumes` (a consumer state exists only for an emitted id) | `:laws`, kind `:invariant`, `:targets #{:ansatz :stateful :recife}` |
| port law per link and id (a head message can be accepted) | link | `:laws`, same kind and targets |
| conservation law per link and id (P3) | ghost counters (section 7) | `:laws`, same kind and targets |
| no-overflow law (P4) | medium capacity | `:laws`, same kind and targets |
| P5 delivery liveness | medium kind + consumer | `:laws`, kind `:leads-to`, `:targets #{:recife}` |
| interference relation | compiled components | data, section 10 |
| kernel obligations | product machine, but only the interfering ones | `inductive/obligations` (inductive.cljc:241) on the product, filtered |
| recife processes | product machine | `emit/recife` (one process per move, recife.clj:157-173) |
| `hive-test.stateful` product machine | product machine | `stateful/machine` (stateful.cljc:62-84) unchanged |
| fault variants | medium fault flags x links | one product machine per cell of the matrix, section 9 |
| system evidence bundle | component bundles + product results | section 11 |

The decisive choice: **the product is lowered to an ordinary flat MachineDef with an explicit
`:state-domain`**. Every existing lowering then applies without change to its code:
`inductive/obligations`, `lower/ansatz`, `transition/step`, `stateful/machine`,
`mutate/unjustified` and `emit/recife`. Composition is a front end, not a new back end. That is
also what keeps core.cljc from growing (section 13). The one thing that does NOT carry over is
deriving the whole-state domain from the type; 1.4 says why and what replaces it.

### 1.4 The product's state domain is its reachable set

**Why the type cannot be used.** Today a machine without `:state-domain` gets one from its state
type: `finite-state-domain` (core.cljc:376-396) calls `state-domain/finite-domain`
(state_domain.cljc:113-132), which refuses any type whose cardinality estimate exceeds
`enumeration-limit` = 10000 (state_domain.cljc:9). The todo type alone has 4·4·4·4·4·4 = 4096
values; the reminder type 4·3·3 = 36 per id, 46656 for three ids; the product type is far over
the limit (TARGET arithmetic, not measured). So `compile-domain` would throw
`:hive-domain/unsupported-state-domain` (core.cljc:390-396), and the step function is useless
without a domain: `transition/step` returns nil unless the next state is a member of
`:state-domain` (transition.cljc:26-38), and `transition/enabled?` is false outside it
(transition.cljc:9-17).

**What the code already accepts.** An explicit domain is taken as is:
`finite-state-domain` returns `(select-keys machine [:state-domain])` when the machine carries
one (core.cljc:378-379) and never consults the type; `compile-machine` merges it into every
transition that has none (core.cljc:398-403); `MachineDef` and `TransitionDef` already allow
`:state-domain` as a non-empty vector (schema.cljc:69, 77); `defmachine` uses an explicit domain
and derives only when there is none (machine.clj:150-155). `compile-domain` does not itself
check that the explicit domain is closed under the transitions; that check exists only in
`transition-build/validate-transition` (`:enabled-transition-leaves-finite-state-domain`,
transition_build.clj:51-58, 94-95), which is the `deftransition` builder's validator, not on the
compile path. It also demands that a transition's `:updates` name every state field
(`:updates-must-cover-state-fields`, transition_build.clj:88-89), which product moves do not
(they rely on the merge frame rule of `transition/step`, 4.2), so the product never goes through
`transition-build`.

**What step 1 adds** (in `system/product`, not in core):

1. A breadth-first search from the product's initial state with the pure product step function
   (the same `expr/evaluate` of guards and updates that `transition/step` uses, run without a
   domain check), collecting every reachable state.
2. If the count of reached states passes 10000 the search stops and `system/product` refuses
   `{:reason :product-too-large :limit 10000 :reached n}`, n being the count when it stopped.
   It never truncates and never emits a partial domain. **Decision:** the limit is the same
   `enumeration-limit` (state_domain.cljc:9) that refuses an over-large state type: ONE limit
   for every enumerated domain (state types, products, mutants, fault variants). It is a budget
   chosen so that every refusal is uniform and predictable, not a theorem about what is
   checkable. A fault cell's expected verdict is valid only for a variant inside it (9).
   Performance requirement: domain membership is a linear scan today (`some` over the domain
   in `transition/enabled?` and `transition/step`, transition.cljc:15, 36), so each step costs
   up to 10000 comparisons; a lookup built once replaces it,
   and the product explorer requires that fix before it runs on a 10000-state domain.
3. Otherwise the reachable set, sorted by the canonical printed form, is emitted as the product
   machine's `:state-domain`. It is closed under every product move by construction (it is the
   closure). `system/product` also checks every reached state against the product's state type
   (a successor outside the type is refused `:product-leaves-type` naming the move and the state,
   the analogue of `:left-domain`), so the domain is a subset of the type, which `defmachine`
   requires (machine.clj:163-164). Two step-1 tests: `compile-domain` accepts the product machine
   and every compiled transition carries this domain; for every domain state and every move,
   `transition/step` is nil or a member of the domain.

**What this costs, and why it does not weaken a kernel proof.**

| law kind | proven by | over |
|---|---|---|
| `:invariant` (component laws, cross laws P1, P3, P4, port, allocated) | kernel induction (`lower/inductive`) | every value of the state TYPE: `inductive/obligations` (inductive.cljc:241-266) reads `:state`, `:initial`, `:invariants`, `:transitions` and the laws; guards and updates; integer bounds come from the type (`next-state-bounds`, inductive.cljc:124-138). It never reads `:state-domain`. |
| the same invariants | model check and our explorer | the REACHABLE set only |
| `:leads-to`, P5; deadlock, P6 | model check only | the reachable set at the declared bounds |

The explicit domain is a statement about execution (which states the interpreter, the stateful
explorer and recife's `advance` will visit), not about proof. The kernel obligation for an
invariant at a move is an implication quantified over all typed states with the machine's
invariants as hypotheses (without those that failed, when it was proven again); the domain appears nowhere in it, so an explicit domain neither drops a state from
the quantifier nor adds a hypothesis, and a kernel proof stays a proof over the type.
Conversely a law can hold on the reachable set and still fail induction (true but not
inductive); then the kernel refuses it, the model check passes, and the stamp is
`:model-checked`, never `:proven`.

One consumer is affected: `mutate/unjustified` explores each guard mutant from the initial state
and counts a step that leaves `:state-domain` as a refutation (`:left-domain`, mutate.cljc:65-89,
`refuted?` mutate.cljc:148-152). With the fixed product's reachable set as domain, any mutant
that reaches a new state would be "refuted" by that alone, which would hide surviving mutants.
So on the product every mutant, and every fault variant of section 9, is given its OWN reachable
domain by the same search, `system/reachable-domain` (with the same refusal at 10000); the fixed
domain is never reused for a variant. Section 12 says who calls it and how `mutate/unjustified`
uses it.

## 2. The declaration

### 2.1 Shape

A new optional top-level key `:systems` in DomainSpec. DomainSpec is a closed map
(schema.cljc:96-104), so the key is added to that schema; nothing else in it changes. A system
names component machines by a local role, lists links, and may name extra laws and a terminal set.
It may also refer to machines of another DomainSpec by spec hash (section 11), which is how two
separately released services are composed.

```clojure
(def Fault        ; the one fault vocabulary (5.1)
  [:enum :lose :duplicate :reorder :delay :crash-restart])

(def MediumModel
  [:map {:closed true}
   [:kind [:enum :medium/call :medium/fifo :medium/topic :medium/request-reply
                 :medium/row :medium/outbox]]
   [:capacity {:optional true} pos-int?]          ; required for :fifo :topic :outbox (5)
   [:order {:optional true} [:enum :fifo :per-key :none]]
   [:isolation {:optional true} [:enum :read-committed :snapshot :serializable]]
   [:fault {:optional true} [:set Fault]]         ; absent: the kind's defaults (5.1)
   [:on-full {:optional true} [:enum :block :drop]]   ; default :block (back-pressure)
   [:fairness {:optional true} [:enum :weak :strong]]])  ; fairness of delivery, default :weak

(def Medium       ; a medium of its own, or the medium of another link of the same system
  [:or MediumModel
       [:map {:closed true} [:same-as :keyword]]])

(def Endpoint     ; [role :emits|:consumes message-type]; never a transition id
  [:tuple :keyword [:enum :emits :consumes] :qualified-keyword])

(def LinkDef
  [:and
   [:map {:closed true}
    [:id :keyword]
    [:from Endpoint]                              ; second element must be :emits
    [:to Endpoint]                                ; second element must be :consumes
    [:medium Medium]
    [:sink {:optional true} :boolean]]
   [:fn (fn [{[_ d1 t1] :from [_ d2 t2] :to}]
          (and (= :emits d1) (= :consumes d2) (= t1 t2)))]])   ; else :port-type-mismatch

(def SystemDef
  [:map {:closed true}
   [:components [:map-of :keyword [:or :qualified-keyword            ; machine in this spec
                                       [:map [:machine :qualified-keyword]
                                             [:spec-hash [:re #"sha256:[0-9a-f]{64}"]]]]]]
   [:links [:vector {:min 1} LinkDef]]
   [:laws {:optional true} [:vector :qualified-keyword]]       ; hand-written cross laws
   [:liveness {:optional true} [:vector :qualified-keyword]]
   [:terminal {:optional true} Expression]
   [:doc {:optional true} :string]])
```

`:same-as` names another link of the same system; the two links then share one medium instance
(one FIFO, one capacity, one fault set). A `:same-as` chain must end at a `MediumModel` within the
system, else `:dangling-same-as`; a cycle is `:cyclic-same-as`. Only links whose media are the
same kind may share, and for `:medium/fifo` the shared channel carries every message type of the
sharing links (its kind field ranges over all of them, 3.2).

New optional keys on existing maps (each a closed map today, so each needs a schema line):

| map | key | schema | meaning | file:line of the closed map |
|---|---|---|---|---|
| TransitionDef | `:emits` | `[:vector {:min 1} [:map {:closed true} [:type :qualified-keyword] [:fields [:map-of :keyword Expression]]]]` | messages this step emits, each field an Expr over the pre-state and input | schema.cljc:62-72 |
| TransitionDef | `:consumes` | `:qualified-keyword` | this step is entered by a message of that type; binding below | schema.cljc:62-72 |
| TransitionDef | `:family` | `[:map {:closed true} [:index :keyword] [:over [:vector {:min 1} :int]]]` | one transition per index value (2.2) | schema.cljc:62-72 |
| LawDef | `:family` | same as on TransitionDef | one law per index value (2.2) | schema.cljc:42-54 |
| state type field (Malli map entry property) | `{:ghost true}` | Malli property | ghost field, section 7 | no schema change |
| state type field | `{:family [1 2 3]}` | Malli property | one field per index value | no schema change |

All of these keys are removed by `family/expand` (families) and `system/product` (`:emits`,
`:consumes`) before `core/normalize` and `compile-domain` see a spec, so the IR that every
existing lowering reads keeps its current closed schema. The schema lines are added to the
*source* schema that `system/check` validates.

**Which hash covers what.** A component's spec hash (`evidence/spec-hash`, 2.2) is computed on
the component's expanded spec with `:emits`, `:consumes` and `:systems` removed (they are
interface declarations, and no component obligation reads them). So declaring or changing a
link, or adding `:emits` to a component, never re-stales a component certificate. They fall
under the **system hash** (11), together with the medium catalogue entries and the component
spec hashes; any change to them re-stales the system entries. A change to a component's guards,
updates, types or laws changes its spec hash and re-stales both.

**Whose `:types` name a message type.** A message type is a key of `:types` in the DomainSpec
that holds the system declaration. For a component given by `{:machine .. :spec-hash ..}` (2.1),
the component's own spec must declare a type with the same keyword, and `system/check` requires
the two normalized Malli forms to be equal (`:port-type-mismatch` otherwise, 1.2). The committed
`doc/composition/model/todo_reminder.edn` omits `:types`: it is the link declaration only, and
the builder adds `:todo.v1/Requested` and `:todo.v1/Cancelled` as `[:map {:closed true} [:id
[:int {:min 1 :max 3}]]]`.

**What the product MachineDef carries.** `system/product` fills the required keys of
`MachineDef` (schema.cljc:74-83) as follows: `:state` a generated type id `<system>/product-state`
(the closed map of 3.2); `:initial` the merge of the components' initial states (renamed) and the
media's empty fields; `:state-domain` the reachable set (1.4); `:transitions` the moves (4.2);
`:commands {}` (commands bind operations to handlers, and a product move has no handler of its
own); `:invariants` every component invariant (renamed) followed by every cross law; `:liveness`
every component liveness law (renamed) followed by the system's `:liveness`; `:terminal` the
system's `:terminal`.

**The message-to-input binding.** A consuming transition `t` with `:consumes T` keeps its
ordinary `:input` type and `:input-domain` (schema.cljc:67-68). The message type T is a named
type of the DomainSpec (the same Malli map both sides compile from the shared proto). The rule:

1. `t`'s `:input` must be T itself (`:input :todo.v1/Requested`), so its guard and updates read
   the payload as `[:var :input]`, exactly as a hand-written transition reads its input today
   (`transition/step` evaluates in `{:state s :input i}`, transition.cljc:31). No new variable
   such as `:msg` exists.
2. The consume move of the product, at a state whose channel head carries payload p, fires `t`
   with input p. It is enabled when the head's type is T and `t` is enabled at the consumer's
   state with input p.
3. **Checked fact** (`system/check`): the set of payloads the producer can emit on the link is a
   subset of `t`'s `:input-domain` (taken over all consuming transitions of T together). The
   emitted set is computed by evaluating each producing transition's `:fields` over that
   transition's own domain; it is finite because the payload schema is (else
   `:non-finite-payload`). A payload outside every consumer's input domain is refused
   `:payload-outside-input-domain` naming the payload and the link. This is the fact that makes
   a consume move a lifted move of `t` (4.3, condition d).

For the toy: `request-r` has `:input :todo.v1/Requested`, `:input-domain [{:id r}]` and guard
`[:and [:= [:get [:var :input] :id] r] [:= [:get [:var :state] :req-r] :none]]`; todo's
`add-r` emits `{:type :todo.v1/Requested :fields {:id r}}` (r a literal after family
expansion), so the emitted payload set `{{:id 1} {:id 2} {:id 3}}` is the union of the three
input domains.

Cross-machine laws use component-qualified variables: `[:get [:var :todo] :slot-1]`,
`[:get [:var :reminder] :req-1]`, `[:get [:var :link.requests] :len]`. `:var` already accepts any
keyword (`expression?`, expr.cljc:43) and `expr/evaluate` reads it from the environment
(expr.cljc:134), so no new operator is needed. The product lowering (section 4) rewrites each
qualified read to a flat state read `[:get [:var :state] :todo.slot-1]`, so `inductive/rewrite`
(inductive.cljc:63-80), which only knows `[:var :state]` (inductive.cljc:31, `field-read` at
46-52), is reused unchanged. A read whose variable is neither `:state`, `:input`, a component
role nor `link.<id>` of this system is refused `:unknown-system-variable`.

### 2.2 Indexed families

Today every example hand-rolls `(for [r ids] ...)` generators (caixa.cljc:160-176 builds the
`apply-r<r>` and `replay-r<r>` transitions this way). A family makes "per id" a declaration:

```clojure
;; state type
[:map {:closed true}
 [:slot {:family [1 2 3]} [:enum :free :open :done :gone]]
 [:next [:int {:min 1 :max 4}]] [:live [:int {:min 0 :max 3}]] [:done [:int {:min 0 :max 3}]]]

;; one transition declaration instead of three
{:id :todo/add :family {:index :r :over [1 2 3]}
 :guard [:and [:= [:get [:var :state] :next] [:var :r]] [:< [:get [:var :state] :live] 2]]
 :updates {[:slot [:var :r]] :open
           :next [:+ [:get [:var :state] :next] 1] :live [:+ [:get [:var :state] :live] 1]}
 :emits [{:type :todo.v1/Requested :fields {:id [:var :r]}}]}
```

Lowering (in `family/expand`, before `core/normalize` sees the spec):

1. A family field `:slot` over `[1 2 3]` becomes three fields `:slot-1 :slot-2 :slot-3` with the
   same schema; the `:family` property is dropped.
2. A family transition `:todo/add` becomes `:todo/add-1 :todo/add-2 :todo/add-3`. In each copy
   `[:var :r]` is replaced by the literal index and `[:get [:var :state] [:slot <literal>]]` and the
   update key `[:slot <literal>]` by the flat field.
3. The index expression must reduce to a literal after substitution; anything else
   (`[:slot [:+ [:var :r] 1]]` whose result is outside the index set, or an index read from state)
   is refused `:family-index-not-static` naming the transition.
4. A law may carry `:family` too (schema line in 2.1), producing one law per index, named
   `<law>-<index>` (`:pg/no-reminder-for-removed-1`). A law that sums over a family
   (`live-counts-slots`, "live equals the number of open or done slots") is not a family law; on
   the staging kernel fragment, which has no `:if`, it is written as 8 implications, one per
   open/done pattern of the three slots, and a generator may produce them; that generator is not
   part of `family/expand`.
5. Generated names: a field `f` over index i becomes `f-i`; a transition or law `ns/t` becomes
   `ns/t-i`. A generated name that equals a declared name is refused `:family-name-collision`.
   A law that is checked at one transition (a step law, or a component law lifted to a product
   move) names that transition with the optional law key `:checked-on {:transition .. :input ..}`
  , never by encoding it in its id; the product renames the `:transition`
   value with the move's name (3.2).

**Spec hash rule (decided).** The spec hash is computed on the normalised EXPANDED spec:
`evidence/spec-hash` (evidence.clj:137-142) is applied to `(core/normalize (family/expand
spec))`, and the `:family` declarations themselves are not hashed. A family declaration and its
hand-written flat equivalent therefore have the same spec hash, share certificates, and the
family is pure notation. Reason: every proof obligation, every model-check run and every
generated record is computed from the expansion, so the expansion is the whole semantic content;
hashing the family form as well would make two declarations with identical obligations disagree
on currency, which is a false `:stale`, and it buys no soundness, because a change in the
family that changes the expansion changes the hash anyway. The one risk, two different family
declarations with the same expansion, is not a soundness problem: they denote the same machine.
`family/expand` must be deterministic (generated fields and transitions in index order, maps
canonicalised by `evidence/canonical-form`), and a golden test pins that the todo written with
families and written flat hash equally.

Certificates are per expanded member: `no-reminder-for-removed-1` and `-2` are separate laws
with separate obligations and certificates, and no member's certificate stands for another's,
even when the members are identical up to the index.

Changing `:over [1 2 3]` to `[1 2 3 4]` changes the expansion (new fields `slot-4`, new
transitions `add-4`, ..., new laws `...-4`), hence the spec hash, hence every certificate of the
machine is `:stale` (they are keyed to the whole spec hash, not to individual laws; reuse of a
certificate of an unchanged law across the change would need per-obligation hashing, which is
not designed). The bounds that depend on the index (`next` up to 5, `live` and `done` up to 4)
are not adjusted by `family/expand`: the user changes them, and an omission is caught by the
kernel (an obligation refused at the out-of-type successor) or by
`:enabled-transition-leaves-finite-state-domain`.

The proto counterpart is a `repeated`-style index option on the rpc; it belongs to the proto
behaviour options (`proto/hive/domain/v1/options.proto`) and is not designed here.

### 2.3 The complete todo x reminder declaration (component side)

What each component adds to its own DomainSpec beyond the definitions of 1.0 (family form; `r`
is the family index):

```clojure
;; todo/list gains :emits on three transition families
:todo/add          :emits [{:type :todo.v1/Requested :fields {:id [:var :r]}}]
:todo/remove-open  :emits [{:type :todo.v1/Cancelled :fields {:id [:var :r]}}]
:todo/remove-done  :emits [{:type :todo.v1/Cancelled :fields {:id [:var :r]}}]
;; reminder/outbox gains :consumes on three entry transition families
:reminder/request     {:consumes :todo.v1/Requested :input :todo.v1/Requested
                       :input-domain [{:id r}]       ; r literal after expansion
                       :guard [:= [:get [:var :state] [:req [:var :r]]] :none]}
:reminder/cancel      {:consumes :todo.v1/Cancelled :input :todo.v1/Cancelled
                       :input-domain [{:id r}]
                       :guard [:and [:= [:get [:var :state] [:req [:var :r]]] :queued]
                                    [:= [:get [:var :state] [:sent [:var :r]]] 0]]}
:reminder/cancel-late {:consumes :todo.v1/Cancelled :input :todo.v1/Cancelled
                       :input-domain [{:id r}]
                       :guard [:not [:and [:= [:get [:var :state] [:req [:var :r]]] :queued]
                                          [:= [:get [:var :state] [:sent [:var :r]]] 0]]]
                       :updates {}}               ; consumed, nothing changes
```

(`:input-domain [{:id r}]` alone selects the id; the guards need no `[:= [:get [:var :input]
:id] r]` conjunct because the input domain of the expanded `request-1` is exactly `[{:id 1}]`.)
`cancel-r` and `cancel-late-r` partition the consumer's states for a `Cancelled(r)` (1.2).
`cancel-late` exists because a FIFO consumer must accept every message it can be sent
(interface-automata compatibility, 1.2): a `Cancelled` that arrives after the reminder was sent
is consumed and ignored. Without it the derivation refuses `:uncovered-message` at the
`cancels` link, naming a consumer state with `req-r = :sent`. That refusal is the design telling
the user about a case integration tests usually find late.

The system part is the 8 lines of 1.1 plus one hand-written law, complete as a LawDef
(schema.cljc:42-54 requires `:params` and `:targets`):

```clojure
:pg/no-reminder-for-removed   ; P1, per id r
{:kind    :invariant
 :family  {:index :r :over [1 2 3]}
 :params  {}                  ; a machine invariant reads [:var :state], no parameters
 :targets #{:ansatz :stateful :recife}
 :assert  [:implies [:and [:= [:get [:var :reminder] [:req [:var :r]]] :queued]
                          [:= [:get [:var :reminder] [:sent [:var :r]]] 0]
                          [:= [:get [:var :todo] [:slot [:var :r]]] :gone]]
                    [:in-flight :requests :todo.v1/Cancelled {:id [:var :r]}]]
 :doc     "A removed todo whose reminder is queued and unsent has its Cancel in flight."}
```

`[:in-flight link type fields]` is a **macro of the system front end**, not a new Expr operator;
`system/product` replaces it before any lowering sees the law. With the field names of 3.2, for
link `requests` of capacity 2 and r = 1 it expands to

```clojure
[:or [:and [:>= [:get [:var :state] :link.requests.len] 1]
           [:= [:get [:var :state] :link.requests.kind-1] :todo.v1/Cancelled]
           [:= [:get [:var :state] :link.requests.id-1] 1]]
     [:and [:>= [:get [:var :state] :link.requests.len] 2]
           [:= [:get [:var :state] :link.requests.kind-2] :todo.v1/Cancelled]
           [:= [:get [:var :state] :link.requests.id-2] 1]]]
```

which uses only `:or`, `:and`, `:>=`, `:=` over enum and bounded integer fields, the operators
the staging kernel lowering accepts. A `fields` map naming a field the message type lacks is
refused `:unknown-message-field`.

## 3. Channels

### 3.1 Declaration

A channel is the medium `:medium/fifo` of section 5. `:emits` on a producing transition appends;
a derived consume move pops the head and fires the consuming transition whose `:consumes` names
the head's type and which is enabled for its payload (exactly one, by the partition rule of 1.2).
A channel is only declared through a link; a hand-written machine that wants a queue declares its
fields itself.

### 3.2 Lowering of a bounded FIFO to kernel fields

**One naming scheme** for every generated field and move (used in every example of this note):

| what | name | example (link `requests`, capacity 2) |
|---|---|---|
| component field | `<role>.<field>` | `todo.slot-1`, `reminder.req-1` |
| channel length | `link.<id>.len` | `link.requests.len` |
| message type at position p (p = 1..n) | `link.<id>.kind-<p>` | `link.requests.kind-1` |
| payload field f at position p | `link.<id>.<f>-<p>` | `link.requests.id-1` |
| ghost counters per payload value v | `link.<id>.emitted-<v>`, `link.<id>.consumed-<v>` | `link.requests.emitted-1` (v is the printed value of the payload's fields in declaration order; `1` for `{:id 1}`) |
| lifted component move | `<role>.<transition>` | `reminder.deliver-1` |
| producer move at length c | `<role>.<transition>@<c>` | `todo.add-1@0` |
| consume move | `link.<id>.consume.<consuming transition>` | `link.requests.consume.request-1` |

A `:same-as` group of links has one channel, named after the link that holds the
`MediumModel` (here `requests`; the `cancels` link pushes onto `link.requests.*`).

For capacity n and the message types T1..Tm carried by the channel, whose payload fields are
f1..fk (union over the types, each with a finite schema), the product gains:

| field | type | why |
|---|---|---|
| `link.<id>.len` | `[:int {:min 0 :max n+1}]` | one above capacity, so a defective push (F3) lands inside the type instead of being excluded by it, which would make the overflow invisible to the kernel |
| `link.<id>.kind-<p>` | `[:enum :none T1 .. Tm]` (the message type keywords themselves) | type of the message at position p; `:none` when empty |
| `link.<id>.<f>-<p>` | the field's schema widened by a filler: `:none` added to an enum; an int range extended to include 0 | payload at position p; filler when empty or when the type at p has no field f |
| `link.<id>.emitted-<v>`, `consumed-<v>` | `[:int {:min 0 :max m+1}]`, `{:ghost true}` | conservation witness (P3, section 7); m is the largest value the counter takes on the reachable set, computed by `system/product` from the search of 1.4 (run with the counters unbounded), plus one of headroom for the same reason as `len`; a counter that grows without bound makes that search hit the limit, which is the refusal `:product-too-large` |

Push of message M by a producer step at length c (c < n): the step's updates gain
`len := c+1`, `kind-<c+1> := type(M)`, `<f>-<c+1> := M.f`, `emitted-<v> := emitted-<v> + 1`.
Pop (in the consume move): `kind-<p> := kind-<p+1>` and `<f>-<p> := <f>-<p+1>` for p < n,
`kind-<n> := :none`, `<f>-<n> := filler`, `len := len - 1`, `consumed-<v> := consumed-<v> + 1`.

**Without `:if`**: the staging kernel lowering refuses `:if` (pinned as `:unsupported-operator`
in lowering_agreement_test.clj:125), so "write at position len" is not one update, and each
producer transition is split per current length: `todo.add-1@0`, `todo.add-1@1`, with the extra
guard conjunct `[:= link.requests.len c]`. That is generated, not written; it multiplies the
producer moves by n. On todo x reminder (MEASURED, 9.3): 45 product moves, of which 18 are the
length splits (c in 0..1) of 9 producing transitions (`add-r`, `remove-open-r`, `remove-done-r`).
Once a kernel fragment with `:if` lands, one move per transition remains with updates such as
`kind-1 := [:if [:= len 0] type kind-1]`. The widened fragment is NOT required; the length split
is exact (the split moves' guards partition the producer's guard by the value of `len`) and
costs moves.

Consume needs no `:if`: the head is always position 1, and the shift is unconditional.

**`:on-full`.** With `:block` (default) the producer's moves exist only for c < n, so the
producer is disabled while the channel is full (back-pressure); P4 holds by construction. With
`:drop` there is also a move at c = n that performs the producer's own updates and pushes
nothing; that is the F3 variant (9.1) and it violates P3.

**What bounds the capacity.** There is no fixed capacity limit. The type of the product is never
enumerated (1.4), so the type's size, which grows with n, is irrelevant. What grows with n is:
the reachable set, bounded by the 10000-state refusal of 1.4; the producer moves, n per
producing transition without `:if`; and the kernel obligations, one per move per interfering
law (4.3). A capacity is refused only through `:product-too-large`, with the count reached.

Refused, never approximated:

| declaration | refusal |
|---|---|
| a `:medium/fifo`, `:medium/topic` or `:medium/outbox` without `:capacity` | `:unbounded-channel` |
| a message field without a finite schema | `:non-finite-payload` naming the field (checked with the backend-neutral enumerator `values`, today `hive-domain.lower.tla/values`, tla.cljc:201-207, which moves to a backend-neutral namespace, 13) |
| `:order :none` on a `:medium/fifo` | `:order-conflicts-with-medium` |
| a producing transition that emits more messages on one link in one step than the capacity | `:emit-exceeds-capacity` |
| a reachable product (or variant) above 10000 states | `:product-too-large` with `:reached` |

### 3.3 Model checking lowering

hive-domain prints no TLA+ text for the channel or for anything else. The channel is part of the
flat product state, so `emit/recife` carries it as ordinary state: its `advance` (recife.clj:
175-194) calls `transition/step` and stores the next state in the recife db. Recife generates a
module in which every step and invariant is a Java operator override that calls this Clojure
code, and TLC explores it. What the two backends cover differs, as 0.1 says:

- the kernel proves each invariant by induction over the declared state TYPE (every typed state
  satisfying the invariants, whether reachable or not);
- TLC, through recife and hive-recife, explores the REACHABLE state graph of the Clojure step
  function from the initial state, at the declared bounds (capacity, ids, counter ranges).

A `:model-checked` stamp means exactly the second, with backend `:recife` and the distinct-state
count; it is not a TLA+ proof, and recife's module is not standalone TLA+. The flat encoding is
shared, so both backends read the same fields and the same Expr; they do not check the same
state space. On an invariant both report, the kernel's `:proven` implies TLC's `:ok`, never the
converse.

## 4. Cross-machine addressing, interleaving and the compositional proof

### 4.1 Addressing and the product state

The product state is the disjoint union of component fields, renamed `<role>.<field>`, plus medium
fields `link.<id>.<field>`. A system law reads `[:get [:var :todo] :slot-1]`; the front end rewrites
it to `[:get [:var :state] :todo.slot-1]`. A component law (`[:get [:var :state] :live]`) is
rewritten with its role prefix. After that rewrite every law and every update is an ordinary
single-machine Expr, so `inductive/successor` (inductive.cljc:116-121) substitutes per component
without change: a product move's `:updates` map names only flat fields, and `rewrite`
(inductive.cljc:63-80) replaces exactly those.

`binder-symbol` flattens non-alphanumerics to `_` (ansatz.cljc:76-83), so `todo.slot-1` and
`todo-slot.1` would collide; the front end refuses `:field-name-collision` before lowering (the
kernel lowering also reports `:colliding-binders`, ansatz.cljc:95-104, but later and less clearly).

### 4.2 Interleaving

A product move is one of: (a) a component step not linked to anything, with the other components
UNCHANGED; (b) a producer step plus its push; (c) a consume: pop plus the consumer's step. There is
no synchronous step of two components (section 14). Frame rule: a move's `:updates` names only the
fields of its owner plus the medium fields of its link; every other field is unchanged. In the flat
lowering the frame rule is automatic: `transition/step` merges updates into the old state
(transition.cljc:26-38) and `inductive/successor` leaves unnamed fields as they are.

Every product move carries `:owner` (the role whose transition it lifts; for a consume move, the
consumer's role), `:lifts` (the component transition id) and `:link` (for kinds b and c). A
consume move `link.<id>.consume.<t>` has `t`'s `:input` and `:input-domain` and, besides `t`'s
renamed guard, the conjuncts `[:>= len 1]`, `[:= kind-1 T]` and one `[:= <f>-1 [:get [:var :input]
f]]` per payload field, which bind the head payload to the input.

### 4.3 The compositional proof (interference freedom)

Write `W(m)` for the fields move m updates and `R(φ)` for the fields law φ reads (the read paths
`lower/ansatz/paths` already computes, ansatz.cljc:85-91). Let a component law φ of component C be
proven inductive for C: an `:inductive-init` obligation plus one `:inductive-step` obligation per
transition and input of C, with C's invariants as hypotheses (inductive.cljc:241-266). When some
of them failed, the certificate rests on the others alone; the argument below needs no more.

**Rule (Owicki-Gries interference freedom, specialised to flat interleaving).** φ, rewritten with
C's prefix, is inductive in the product, with no new obligation, when every product move m
satisfies one of:

1. `W(m) ∩ R(φ) = ∅` (m does not interfere with φ), or
2. m is a *lifted* move of C at transition t and input i, as defined by the check below.

Why condition 2 suffices (the argument, in prose; it is not mechanised): φ reads only C's
fields, so φ's successor under m equals its successor under t (m's updates on C's fields are
t's). The product obligation of φ at (m, i) is `Inv ∧ guard(m) ∧ bounds ⇒ φ'`; the C-obligation
at (t, i) is `Inv_C ∧ guard(t) ∧ bounds_C ⇒ φ'` with C's fields renamed. The product's hypotheses
contain C's invariants (renamed), all conjuncts of `guard(t)` (condition b), and the same bounds
on C's fields (the product keeps C's field schemas). So the product obligation is the
C-obligation with more hypotheses, and its truth follows from the C certificate. What is reused
is the certificate of the C-obligation at (t, i), which exists only if i is in t's input domain
(condition d). The kernel does not check this implication; what is checked, as data, is the
precondition of the argument.

**The lifted-move check** (`system/check`, run on every move of every generated product, fixed
system and variants alike). A product move m with `:owner` C and `:lifts` t is lifted when all
of the following hold, each decided syntactically on the declarations:

| | condition | how it is decided |
|---|---|---|
| a | m's updates on C's fields are exactly t's updates, renamed | equality of the two maps restricted to C's renamed fields: same keys, same Expr after renaming |
| b | t's guard is a conjunct of m's guard | the top-level conjuncts of t's renamed guard (flattened through nested `:and`, as `conjuncts` does at inductive.cljc:92-96) are a sub-multiset of m's top-level conjuncts; the remaining conjuncts of m are the *extra* conjuncts |
| c | m writes no field of another component | every key of m's `:updates` is a field of C or a medium field of m's own link (`link.<id>.*`, including its ghost counters) |
| d | for a consume move: every payload the link can carry is in the consumer's input domain | the subset fact of 2.1, and m's input domain equals t's |

A failed check is handled by who produced the move:

- **a move of the fixed system's product** (other than a `:medium/call` fused move, 5, which
  always loses reuse) fails only if the declaration is outside what the
  derivation supports (for example a payload outside every input domain, or a medium that writes
  a component field). It is **refused** `:not-a-lifted-move`, naming the move, the condition (a to
  d) and the offending key or conjunct. Reason: the whole cost model rests on these moves being
  lifted; silently falling back to re-proof would hide a derivation error and make the fixed
  system's obligation count depend on it.
- **a move of a fault variant or a component twin** (section 9) is non-lifted on purpose. It
  **loses reuse**: every component invariant whose read set meets the move's write set is
  re-proven at that move, with the variant's own obligations (`:reused` lists exactly the
  certificates still reused). Refusing would make every interesting cell of the matrix
  unanswerable.

Removing **a conjunct of t's guard** from m makes condition b fail, so the move is no longer lifted
(the step-2 gate tests this). Removing an *extra* conjunct (a medium conjunct such as `[:= len c]`)
leaves m lifted: the component invariants are still reused, and any effect shows up in the cross
laws, which are proven at m anyway.

Every move of kinds (a), (b) and (c) is generated lifted: push and pop add conjuncts and updates
on medium fields only. So, given the check, **every component-local invariant stays proven
without re-proof**, and the only new obligations are those of laws that read fields of more than
one component or of a medium: the cross laws. For a cross law ψ the obligations are `init` plus
one per move m with `W(m) ∩ R(ψ) ≠ ∅`; for the other moves the obligation is discharged by the
frame (the successor of ψ under m is ψ itself, syntactically, since `successor` rewrites
nothing). The hypotheses of a cross obligation are all component invariants (already proven) and
all cross laws (proven together, as `obligations` already does for one machine,
inductive.cljc:250-257).

What else breaks the rule: a medium that writes a component field (only `:medium/row` does,
section 5, so a law reading a shared row is a cross law by definition), and a component spec
whose bundle is not `:current` (section 11): then nothing is reused.

**Cross-check on the toy (step-2 gate).** Once, on todo x reminder, the naive obligation set
(every law of the product at every move, 2162 obligations, 4.4) is also proven, and the verdict
per law must equal the compositional run's verdict per law. That is the test that the reuse rule
is sound on a case we can afford; it is not a proof that it is sound in general.

### 4.4 Obligation counts, todo x reminder

Laws counted: todo has 25 invariants on the staging fragment (`free-iff-unallocated-r`, two
implications per id: 6; `next-in-range`, `live-bounded` (the limit), `done-le-live`: 3;
`live-counts-slots` and `done-counts-slots`, 8 implications each over the open/done patterns of
the three slots: 16). The reminder has 9 (`sent-at-most-once-r` = P2, `cancelled-sent-nothing-r`,
`sent-only-when-queued-or-sent-r`, per id). Every move has one input, so one step obligation per
law per move.

Marks: MEASURED = reproduced by the committed model (9.3, command there); TARGET = arithmetic on
the declaration, or a number the implementation must produce and explain.

| | laws | moves | obligations |
|---|---|---|---|
| todo alone | 25 | 15 | 25 x 16 = 400 (TARGET) |
| reminder alone (with `confirm`, `cancel`, `cancel-late`) | 9 | 21 | 9 x 22 = 198 (TARGET) |
| product, naive (every law at every move) | 25 + 9 + 13 = 47 | 45 (MEASURED) | 47 x 46 = **2162** (TARGET, arithmetic on the measured 45) |
| product, compositional, new obligations | 13 cross: P1, P3, port, allocated (x3 each), P4 | 45 | see below: **331** (TARGET) |
| product, compositional, reused | 34 component laws | | 400 + 198 = 598 certificates from the component bundles, checked by hash, not re-run (TARGET) |

The cross obligations: one init per law plus one per interfering move (`W(m) ∩ R(ψ) ≠ ∅`).
MEASURED with the read sets of the model, per id: P3 27, port 28, allocated 11 interfering
moves; P1 30 for the read set of the plan's original P1 (`slot-r`, `req-r`, the channel), which
is what the model's script counts. That gives 12 x 1 + 3 x (30 + 27 + 28 + 11) = **300**
(MEASURED, the script's line `cross obligations (Owicki-Gries) 300`). The restated P1 (1.0, 9.2)
also reads `sent-r`, which one more move writes (`reminder.deliver-r`), so P1 has 31 interfering
moves per id: 303 (TARGET). P4 reads only `len`: the 18 producer moves at c < 2 and the 9 consume
moves write it, plus init: 28 (TARGET). Total **331** (TARGET).

So about 331 kernel calls instead of 2162, and the 598 component obligations are run once per
component version, not once per system that uses it. The ratio grows with the number of
components, because component laws never re-enter. Whether it holds is decided by the step-2
cross-check (4.3): the naive 2162 must give the same verdict per law.

## 5. Medium models: a library of named assumptions

A medium is the part between two systems that nobody here proves: the broker, the database, the
network. Each catalogue entry is a small machine (fields, transitions, declared properties) plus a
set of faults it admits. It is the network semantics of Verdi (Wilcox et al., PLDI 2015): the user
chooses the fault model; the proof holds for that model and says so. The catalogue is data in
`hive_domain/medium.cljc`, one entry per kind, versioned, and its hash enters the system bundle.

| kind | fields (per link) | moves | properties assumed | kernel lowering |
|---|---|---|---|---|
| `:medium/call` in-process | none | producer step and consumer step fused into one move | atomic, no loss | one move; the only synchronous case, allowed because one process does both. The fused move writes two components, so it fails condition c of 4.3 by design: it is the one generated fixed-product move that is not refused but loses reuse (the component invariants of both roles that read its writes are re-proven at it) |
| `:medium/fifo` queue | `len`, `kind-<p>`, payload per position (3.2) | push (in producer), pop+consume | FIFO order, capacity n, no loss, no duplication | section 3.2 |
| `:medium/topic` log | per key: `len`, positions; consumer `offset` | append, deliver (does not remove), commit-offset | order per key, at-least-once, retention ≥ the bound | per-key arrays; redelivery = deliver without commit |
| `:medium/request-reply` lossy network | `req-state` `[:enum :none :in-flight :served :reply-in-flight :lost]`, `reply` | send, serve, reply, receive, timeout | bounded in-flight | enum fields; timeout is a consumer move enabled while in flight (a nondeterministic move, never a duration) |
| `:medium/row` database row at an isolation level | the row's fields, a `version`, per transaction a snapshot copy | begin (copy snapshot), write (to own copy), commit (check), abort | `:serializable`: commit iff version unchanged; `:snapshot`: commit iff no write-write conflict on the same row; `:read-committed`: every read sees the last commit; a unique constraint is a guard on insert | snapshot fields; version counter bounded by the number of transactions |
| `:medium/outbox` table plus relay | outbox rows (bounded), `relayed` flag per row, then a `:medium/topic` | write row in the producer's transaction, relay (copy to topic, set flag) | the row and the business write commit together; relay is at-least-once | row array + topic fields |

### 5.1 Faults: one vocabulary

Five faults, everywhere in this note: `:lose`, `:duplicate`, `:reorder`, `:delay`,
`:crash-restart`. Each is a **medium flag** of `MediumModel :fault` where the table says so; a
flag adds fault moves (transitions guarded by a literal flag in the generated spec), never removes
or edits a declared move. A fault variant is the same declaration with one flag added, so it has
its own spec hash.

| fault | `:medium/call` | `:medium/fifo` | `:medium/topic` | `:medium/request-reply` | `:medium/row` | `:medium/outbox` |
|---|---|---|---|---|---|---|
| `:lose` | not applicable (one process, no transit) | flag: a move removes the head without a consume | flag: a move drops an appended record before delivery | flag: lose-request and lose-reply moves; **default on** | not applicable (a committed row is durable by assumption; a lost commit is `:crash-restart`) | flag on the topic part |
| `:duplicate` | not applicable | flag: a move re-pushes a copy of the head | flag: redelivery after a consumer crash before commit; **default on** | flag: duplicate-reply; **default on** | not applicable | flag: relay crash after publish before the flag is set; **default on** |
| `:reorder` | not applicable | not a flag: FIFO forbids it (`:order-conflicts-with-medium`); reordering is shown by the declaration edit "two links instead of `:same-as`" (9) | inherent across keys (not a flag); within a key not applicable | inherent across requests (not a flag) | not applicable | as topic |
| `:delay` | not applicable | **not a flag in any medium**: time is not modelled (`:timing-not-modelled`); in an interleaving model every message is already arbitrarily delayed, so delay adds no behaviour | same | same; a timeout is the nondeterministic move that stands for it | same | same |
| `:crash-restart` | not applicable | flag: the consumer may crash between pop and effect (a pop move without the consumer's updates) | flag: consumer crash before commit-offset (gives redelivery; implied by `:duplicate`) | flag: the server crashes after serving and before replying | flag: a transaction crashes between write and commit (= abort); **default on** | flag: relay crashes between publish and flag |

A crash-restart of a COMPONENT (losing its own state) is not a medium flag; it is a
**component twin** (9).

**Defaults and precedence.** A `MediumModel` without `:fault` gets its kind's defaults (bold
above; `:medium/fifo` and `:medium/call` have none). A `MediumModel` with `:fault` gets exactly
that set: an explicit set replaces the defaults, it is not merged, so `:fault #{}` means "no
fault" and is how the fixed toy declares a perfect FIFO. An explicit flag that the kind marks
not applicable is refused `:fault-not-applicable` naming the kind and the flag. Every stamp
names the effective set (5.2), so a default can never be in force silently.

Not in the catalogue, refused by name: unbounded queues (`:unbounded-channel`), time and clocks
(`:timing-not-modelled`; a timeout is a nondeterministic move, never a duration), Byzantine
media (`:byzantine-not-modelled`).

### 5.2 How assumptions appear in the evidence: a separate `:assumptions` set

Decision: `:assumed` is **not** a status word. A system entry keeps the status vocabulary
(evidence.clj:43, `[:enum :proven :model-checked :tested :unproven]`) and gains a required
`:assumptions` set naming every medium entry, with its fault flags and catalogue hash, that the
result depends on:

```clojure
{:status :proven
 :assumptions #{{:medium :medium/fifo :link :requests :capacity 2 :faults #{}
                 :fault-bound {}              ; per fault flag, e.g. {:duplicate 1}; twins too
                 :catalogue "sha256:..."}}}
```

Reason: assumptions are orthogonal to strength. A law can be proven, or only model-checked, given
the same assumptions; a status word `:assumed` would have to sit somewhere in the order
`:proven > :model-checked > :tested > :unproven` and would lose either the strength or the
assumption. The rule "a stamp never claims more than was established" is kept by two checks in
`system/audit`: (1) an entry's `:assumptions` must equal the set computed from the links its
obligations read, so an assumption cannot be dropped silently; (2) a stamp with a non-empty
`:assumptions` is printed and serialised as "`:proven` given A1..An", never as bare `:proven`.
An entry with an empty set is a statement about the components alone (component laws reused).

## 6. Adapters, and assume-guarantee

### 6.1 The adapter is a declared machine too

Between a component and the medium sits a library: a consumer that deduplicates by idempotency
key, a producer that writes through an outbox, a repository with an optimistic lock. Each is a
DomainSpec machine in a shared adapter library (`hive_domain/adapter/*.cljc`, examples first), with
its own laws proven against the medium model it sits on:

| adapter | medium it assumes | guarantee it proves (law) | used by toy |
|---|---|---|---|
| idempotent consumer | topic or fifo with `:duplicate` | each key's effect is applied at most once: `applied-k <= 1` | reminder (`confirm-r` is this adapter inlined) |
| outbox producer | `:medium/outbox` | every committed business write has exactly one row; a row is relayed at least once | todo, when the channel is a real broker |
| optimistic repository | `:medium/row` at `:snapshot` | a lost update is impossible: committed version strictly increases per write | caixa (`examples/hive_domain/examples/caixa.cljc`), not this toy |
| request-reply client with retry and key | `:medium/request-reply` | at most one server effect per key, eventually a reply or `:failed` under WF(timeout) | reminder's provider call |

`hive_domain/adapter/*.cljc` is a NEW directory proposed by this note (it does not exist on
staging); each file there is an ordinary DomainSpec example. The handwritten code behind an
adapter (the actual Kafka or JDBC call) is tied to the adapter machine by two kinds of hive-test
conformance: *trace conformance* (replay model traces on the code and compare abstract states;
exists for one implementation) and *refusal conformance* (for every reachable state and every
disabled command, the code refuses or leaves the abstract state unchanged; not yet built), plus a
*multi-implementation* runner for the product (step 6, not yet built). Its stamp is `:tested`
with seeds. It is never stamped `:proven`; `defmachine` already forbids that for handwritten
bodies (machine.clj:389-402, docstring).

### 6.2 The composition rule

Each component C_i proves a guarantee G_i (its invariants) under an assumption E_i about its
environment (what the medium and the other components may do to C_i's ports). The rule used is
the **safety-only** assume-guarantee rule of Abadi and Lamport ("Conjoining Specifications", ACM
TOPLAS 17(3), 1995): if every E_i is a safety property, and each E_i is implied by the initial
condition and the conjunction of the other components' guarantees G_j (j ≠ i) together with the
medium properties, then the composite satisfies the conjunction of all G_i. The circularity
(C1 assumes what C2 guarantees and vice versa) is sound *because* every assumption is safety: a
violation of a safety property is visible in a finite prefix, and induction on the length of the
prefix breaks the cycle (the first step that breaks some G_i would need some E_i already broken
at an earlier step).

Consequences, enforced by the derivation:

- Assumptions used in a compositional step must be invariants (kind `:invariant`, schema.cljc:47).
  A `:leads-to` or `:liveness` law is never used as an assumption; liveness of the composite is
  model-checked on the product, not composed (section 8). A system declaration that names a
  liveness law in an adapter's `:assumes` is refused `:liveness-as-assumption`.
- In the flat lowering of section 4.3 the rule is discharged mechanically: the "environment" of
  C is exactly the set of product moves not owned by C, and interference freedom checks that
  they preserve C's laws. The assume-guarantee form matters when a component is proven against a
  medium model alone (adapter libraries, separately released services): then the system must show
  that the actual other side refines the assumed environment, which is the contract-compatibility obligation
  pair for an operation port and a port-type check plus `:uncovered-message` for a message port.
- No well-founded order between components is needed and none is used; if liveness ever has to
  be composed, the alternative rule (an order on components) would be required, and that is an
  open question (section 17).

What the composite proof consumes from the adapters: only their invariants (`applied-k <= 1`, one
outbox row per write), as hypotheses of cross obligations. It never consumes an adapter's
liveness.

## 7. Ghost fields

A state field with Malli property `{:ghost true}` (for example `link.requests.emitted-1`) is:

| artefact | ghost present? |
|---|---|
| kernel obligations (`inductive/obligations`) | yes: a ghost is an ordinary field there |
| recife model (model checking) | yes |
| `hive-test.stateful` machine | yes |
| `defmachine` record and its Malli schemas | **no** |
| adapter abstraction function in conformance | **no** |

Erasure condition (makes dropping it sound): no guard reads a ghost, and no update of a non-ghost
field reads a ghost. Then (argued in prose, not mechanised) the projection of every run of the
full machine onto non-ghost fields is a run of the erased machine, and vice versa, so every law
over non-ghost fields holds of the erased machine exactly when it holds of the full one. One
caveat the argument needs: a ghost update must never be what disables a move, so a ghost
counter's type must not bound it below the values the reachable set reaches (3.2 sizes it from
the search, plus one); otherwise `transition/step` returns nil on overflow of the ghost and the
erased machine has a move the full one lacks. The condition itself is checked statically in
`system/check` with the read
sets of section 4.3; a violation is refused `:ghost-read-by-guard` or `:ghost-read-by-update`
naming the transition. Machine.clj today validates the whole state against the declared state
type (`resolved-transitions`, machine.clj:150-172), so the erased record needs the erased type,
generated with the ghost entries removed; that is the only change on the defmachine side.

Ghost fields widen the reachable set: the committed model includes the P3 counters (at most 2
emissions per id: one `Requested`, one `Cancelled`), and its 2780 reachable states (MEASURED,
9.3) include them. How many states the product has without them was not measured.

## 8. Fairness, terminal states and deadlock

- Fairness per composite move: a product move inherits the `:fairness` of its component
  transition (schema.cljc:72). The consume move of a link takes the link's `:medium :fairness`
  (default `:weak`). In recife a move with fairness becomes a process with `:fair` or `:fair+`
  metadata, one process per move (recife.clj:157-173 already does this for one machine).
  Recife's fairness is per process step, not per value of a step argument, which is why one
  process per move is needed.
- P5 (eventual delivery) needs WF(consume), WF(deliver) and SF(ack): a lost ack may recur, and
  only strong fairness (SF: an action enabled infinitely often is eventually taken; WF, weak
  fairness: an action enabled continuously from some point is eventually taken) rules out the
  run that loses every ack. Declared, never inferred.
- Terminal set: the system `:terminal` Expr. Terminal states are declared: a MachineDef's
  `:terminal` is an Expression over the state, the deadlock check is always on, and there is no
  `:terminates?` key (decided for single machines; the product inherits it, and the system's
  `:terminal` becomes the product MachineDef's `:terminal`, 2.1). Deadlock = a reachable state
  with no enabled move outside the terminal set. The deadlock check is a recife run; hive-recife classifies a TLC
  deadlock as its own violation type `:deadlock` (hive-recife, origin/main ac510d0,
  `src/hive_recife/schema.cljc` `violation-types`, and `classify-violation` in
  `src/hive_recife/core.clj`), which is the distinction needed (a terminal state reached is not a
  refuted property). How `:terminal` reaches TLC: recife admits a state whose processes are all
  done as terminal; the product lowering must mark every process done in a `:terminal` state.
  That mapping is designed here and not yet built.
- What stays `:model-checked`: P5, P6 and every `:leads-to`. Bounded, carrying the distinct-state
  count from the hive-recife result `:details :distinct-states` (present only on `:ok`,
  `normalize` in hive-recife `src/hive_recife/core.clj`).
  On the fixed toy (MEASURED by the committed model, 9.3): 2780 reachable states and 8 states with
  no enabled move, every one of them with `next = 4` and `link.requests.len = 0` (the script
  prints no dead state outside that set). So `:terminal [:and [:= next 4] [:= link.requests.len
  0]]` is the candidate terminal set. That the recife run reports `:deadlock` without it and
  passes with it is TARGET (no recife run was made).

## 9. The generated fault matrix (replaces the integration-test matrix)

**The claim, exactly.** The generated matrix replaces the hand-written SINGLE-fault integration
cases, at the declared bounds (here 3 ids, a channel of 2), against the catalogue's medium
models. Pairwise faults are opt-in (`:fault-pairs true` on the system; one variant per unordered
pair of single-fault cells; not designed further, and its cost grows quadratically). A real
broker or database is covered only by adapter conformance against its medium model, which is a
test, not a proof. Timing is not covered at all (15).

**Variant kinds.** Every cell of the matrix is one variant of the fixed declaration, typed:

| `:variant/kind` | what changes | generated? | example |
|---|---|---|---|
| `:fault` | one medium flag of 5.1 added to one link's effective fault set | yes, one per (link, applicable flag not already on) | `[:requests :lose]` |
| `:declaration-edit` | one named edit of the system declaration from a closed list: drop `:same-as` (split a shared channel), `:on-full :drop`, weaken a link's `:fairness` from `:strong` to `:weak` | yes, one per applicable edit | `[:cancels :split]` (F4), `[:requests :on-full-drop]` (F3) |
| `:component-twin` | a component replaced by a declared defective twin of it (a variant spec the component's own examples already declare, such as todo's `id-reuse`) | yes, one per declared twin | `[:todo :id-reuse]` (F7) |
| `:hand-written` | any other edit, written by a human as a variant | no | `[:provider :consume-waits-ack]` (F6) |

Every cell is a full product: it is re-derived from its variant declaration (with its own
reachable domain, 1.4) and goes through the same lifted-move check (4.3), where its non-lifted
moves lose reuse.

**Verdicts.** Each cell ends in exactly one of:

- `:refused`: the kernel refuses a named law at a named move and input (the obligation id of
  `inductive/obligation-id`, inductive.cljc:109-114);
- `:counterexample`: hive-recife returns `:fail` with a counterexample of violation type
  `:safety`, `:liveness` or `:deadlock` (hive-recife `CounterexampleTrace`,
  `src/hive_recife/schema.cljc`);
- `:tolerated`: every law proven and the model check `:ok` (the fault is harmless; a finding, not
  a failure);
- `:unproven` with a named reason: the check answered hive-recife `:skip` (reason carried, one of
  hive-recife's skip reasons such as `:recife-absent` or `:tlc-error`), or the cell exceeded its
  time box (`:reason :time-box`, with the box), or `system/product` refused the variant. An
  `:unproven` cell is never counted as passed and never dropped from the matrix; it fails the
  gate of step 4 unless that gate lists it by name as expected.

**Decision: every refusal is `:unproven`.** Any refusal of `system/product` or of a variant's
derivation (`:product-too-large`, `:product-leaves-type`, `:not-a-lifted-move`, or any other
named refusal) makes the cell `:unproven` with that refusal as its reason. A refusal is never a
pass and never a refutation: the variant was not explored, so nothing about its laws is known.

**Which verdict wins: the whole precedence, in one place.** The kernel and recife both run on a
cell; their answers combine in this order, first match wins:

1. any refusal of the variant's derivation: `:unproven` with that reason (nothing was explored);
2. recife finds a counterexample: `:counterexample`, whatever the kernel said. A refutation
   always wins over a missing proof (a kernel refusal alone may mean "not inductive" rather than
   "false");
3. recife skips or a time box expires: `:unproven` with that reason;
4. the kernel refuses and recife answers `:ok`: the cell is `:refused`, and the refused law's
   status in that cell is `:model-checked` with its bounds (ids, capacity, `:fault-bound`),
   never `:proven`: the law holds on the reachable set at those bounds and is not proven over
   the type;
5. the kernel proves every law and recife answers `:ok`: `:tolerated`.

**`:fault-bound` is an assumption.** The effective `:fault-bound` of every fault in a cell is
recorded in that cell's `:assumptions` (5.2), beside the medium and its flags, so a verdict
obtained at k = 1 can never be read as a verdict for every k.

**Decision: every repeatable fault is bounded.** Each fault of 5.1 that can repeat (`:lose`,
`:duplicate`, `:crash-restart`, and a twin's retry such as a resend) carries a declared bound k
(`:fault-bound k` on the link, default 1; for a twin, the same key on the twin's declaration):
at most k occurrences per message or per id. Every fault variant is then finite BY
CONSTRUCTION, and whether it fits the limit of 1.4 is a measured fact (9.3), not a hope.

**The claim, once more, in plain words.** Two simultaneous faults are outside the claim (pairwise
cells are opt-in), and so is a medium fault together with a component crash. Note that the
provider link's `:lose` is on in every cell, including the fixed system.

**Cells of a `:same-as` group.** Links that share one medium have one fault set, so the cells
`[:requests f]` and `[:cancels f]` are ONE cell, named after the link that holds the
`MediumModel` (`[:requests f]`). Only the `:split` edit treats them separately.

The time box is per cell, declared on the system (`:time-box-ms`, default 300000), and applies to
the kernel run and the recife run of that cell separately; hive-recife itself has no timeout
today, so the box is enforced by the caller.

This is lineage-driven fault injection (Alvaro, Rosen, Hellerstein, SIGMOD 2015) done on the
model instead of the running system: instead of asking which message losses could have prevented
a good outcome in a trace, the generator asks which medium fault refutes which law in the product.

### 9.1 todo x reminder

Links: `requests` and `cancels` share one FIFO (capacity 2, `:fault #{}`); the reminder's
provider call is a `:medium/request-reply` link `provider`. In the toy that link is inlined in
the reminder machine (`deliver`, `confirm`, `ack`, `lose-ack`, 1.0) with `:lose` on for the
reply (`lose-ack`), so its cells below are about that inlined model.

Marks per row: MEASURED = the committed model (9.3) produced this verdict with the command given
there; TARGET = the verdict the implementation must reproduce, not run by anyone. "Expected law"
names the law that must refuse or be violated; no kernel or recife run exists for any row.

| cell | `:variant/kind` | expected verdict | expected law / trace | F | mark |
|---|---|---|---|---|---|
| `[:requests :lose]` | `:fault` | `:refused` | P3 at the lose move; recife: P1 trace add-1, remove-open-1, lose(Cancelled 1), consume(Requested 1) | F3 (as loss) | TARGET |
| `[:requests :duplicate]` | `:fault` | `:refused` | port law (a `Requested(r)` at the head implies `req-r = :none`) at the duplicate move; `:tolerated` if the consumer is the idempotent-consumer adapter | none | TARGET |
| `[:requests :crash-restart]` | `:fault` | open: `:counterexample` `:liveness` expected, law not decided | The consumer pops a message and crashes before its effect. If the pop counts the message as consumed, P3 (emitted = consumed + in flight) still HOLDS, so P3 is not the law that catches it; the effect is simply lost, which is a liveness failure (P5: a `Requested` popped without `req-r := :queued` never leads to a reminder). Whether a safety law should catch it (for example a ghost `effected-v` with `consumed = effected` as an extra derived law) is open for the builder (13) | none | TARGET |
| `[:cancels :split]` (drop `:same-as`) | `:declaration-edit` | `:counterexample` `:safety` | P1: trace add-1, remove-open-1, consume(Cancelled 1) on its own channel, consume(Requested 1) | F4 | TARGET |
| `[:requests :on-full-drop]` (`:on-full :drop`) | `:declaration-edit` | `:counterexample` `:safety` at ids {1 2}; at ids {1 2 3} `:unproven :product-too-large` | restated P1 violated for both ids; P3 refused at the dropping move | F3 | MEASURED for the reachable sets and the P1 violations (9.3): at the declared bound ids 1..3 the variant has 10060 reachable states, over the limit, so the cell is `:unproven :product-too-large`; with the id family reduced to {1 2} (the one declared bound changed) it has 572 states and violates P1 for ids 1 and 2. P3 part TARGET |
| `[:provider :lose]` | already on in the fixed system | `:tolerated` | P2 stays proven: `confirm-r` re-asks by key | F2 is its negation | TARGET |
| `[:reminder :retry-resends]` (`deliver-r` without `sent-r = 0`, `:fault-bound 1`) | `:component-twin` | at ids {1 2}: `:counterexample` `:safety`; at ids {1 2 3}: `:unproven :product-too-large` | P2 `sent-at-most-once-r` at `deliver-r`; trace request, deliver, lose-ack, deliver | F2 | Without a resend bound the twin's state space has no bound (deliver followed by lose-ack repeats, so `sent-r` grows past its type `0..2`): `system/product` refuses it `:product-leaves-type` and the cell is `:unproven` (argued from the guards, not run). MEASURED (9.3): with k = 1 it has 12797 reachable states at ids 1..3 (over the limit: `:unproven :product-too-large`) and 960 at ids {1 2}, where P2 is violated for both ids and no state leaves the type |
| `[:provider :weak-ack]` (SF(ack) to WF(ack)) | `:declaration-edit` | `:counterexample` `:liveness` | P5 lasso: deliver, lose-ack, confirm, lose-ack, ... | F5 | TARGET |
| `[:provider :consume-waits-ack]` (consume also guarded on `ack-r = :none`) | `:hand-written` | `:counterexample` `:deadlock` | P6: full channel, head for r, ack pending | F6 | TARGET |
| `[:todo :id-reuse]` (`add-r` without `next = r`) | `:component-twin` | `:refused` | allocated-r and P1 (a request for a slot the todo calls free again) | F7 | TARGET |

Not in the matrix: `:delay` (not a flag in any medium, 5.1) and `:reorder` on the FIFO (refused
`:order-conflicts-with-medium`; the `:split` edit is how reordering is shown).

Which of F1-F7 the generator finds by itself:

| F | found by the generator? | how |
|---|---|---|
| F1 reminder for a removed todo | yes, as the consequence shown by the `:split` and `:on-full-drop` cells; the fixed product needs no slot check at consume because a `Cancelled` follows its `Requested` in one FIFO | `:declaration-edit` |
| F2 duplicate delivery | yes, as the `retry-resends` twin; the conjunct `sent-r = 0` is also a guard mutant (`mutate/guard-mutants`, mutate.cljc:33-50), so `mutate/unjustified` on the product finds it too | `:component-twin` |
| F3 lost message on overflow | yes, `:on-full-drop` and `:lose` | `:declaration-edit`, `:fault` |
| F4 reordering | yes, `:split` | `:declaration-edit` |
| F5 starvation | yes, the fairness-weakening edit | `:declaration-edit` |
| F6 deadlock | **no**: needs a guard that reads the consumer's state, i.e. a strengthened guard; the generator only weakens or adds fault moves. A guard-strengthening mutator is open question 4 | `:hand-written` |
| F7 id reuse | yes, through the component's declared twin, not as a medium fault | `:component-twin` |

So for one pair of systems the matrix has 10 cells, each with a named law or a trace and a mark,
each re-derived when either declaration changes. No cell verdict comes from the kernel or recife
today; what is MEASURED are the reachable counts and the law violations of two cells in the
explicit-state model. At the declared bound (ids 1..3) both of those cells are over the limit, so
the matrix of the toy as declared has two `:unproven :product-too-large` cells; the gate of step 4
runs them at ids {1 2} as well, and lists the ids 1..3 runs by name as expected `:unproven`.
What the smaller instance shows: a violation found at ids {1 2} is a real trace of the fault
variant (the same moves exist at three ids), but it is no statement that the three-id variant
was explored, and a pass at ids {1 2} would say nothing about three ids.

### 9.2 Finding about P1 as first stated

The first statement of P1 was `req-r ∈ {:queued :sent} ⇒ slot-r ∈ {:open :done} ∨ Cancelled(r)
in the channel`. In the fixed composite it is FALSE (MEASURED, 9.3: violated for all three ids):
a reminder can be sent before the user removes the todo, and then the late `Cancelled` is consumed
and ignored. That is legitimate behaviour (a sent reminder cannot be unsent). The law is restated
as in 1.0 and 2.3 ("queued and nothing sent ⇒ not gone, or Cancel in flight"), which holds on
the reachable set (MEASURED, 9.3: no violation over 2780 states). That is a model-check fact, not
a proof: whether the restated P1 is inductive (provable by the kernel without strengthening) is
TARGET. The design point: hand-written cross laws are exactly where a model finds a wrong
requirement before an integration test does.

### 9.3 The explicit-state model and what was measured

`doc/composition/model/` holds an explicit-state model, committed as documentation (not source,
on no classpath): `todo_reminder.bb` (the product of 1.0 as move maps with guard and update
functions, a breadth-first search, the cross laws with their read sets, the interference count),
`variants.bb` (loads the first, restates P1, explores ONE product per run and prints its
reachable count, whether it passes the 10000 limit, whether any state leaves the reminder's
`sent-r` type `0..2`, and the violated laws), `todo_reminder.edn` (the link declaration of 1.1
and 2.3 as data, not read by the scripts) and `f3.out` (the first author's F3 output, kept as a
record). The scripts are an independent check of the numbers in this note; they do not use
hive-domain. Field names in the scripts are short (`k1`/`i1` for `link.requests.kind-1`/`id-1`).

Every number below was printed by one of these commands, run in `doc/composition/model/` for
this revision, each under `timeout 120` and each finishing in seconds:

```
timeout 120 bb todo_reminder.bb
timeout 120 bb variants.bb
timeout 120 bb variants.bb F3 '{:backpressure? false}'
timeout 120 bb variants.bb F3-ids2 '{:backpressure? false}' '[1 2]'
timeout 120 bb variants.bb F2-k1 '{:idempotent? false :resend-bound 1}'
timeout 120 bb variants.bb F2-k1-ids2 '{:idempotent? false :resend-bound 1}' '[1 2]'
```

| run | moves | reachable states | edges | dead | over 10000 | leaves type | violated |
|---|---|---|---|---|---|---|---|
| fixed (`todo_reminder.bb`) | 45 | 2780 | 13986 | 8 | no | no | first-stated P1, ids 1-3 (9.2) |
| fixed (`variants.bb`) | 45 | 2780 | 13986 | 8 | no | no | none of restated P1, P2, P3, P4, port, allocated, `cancelled-sent-nothing`; no dead state outside `next = 4 ∧ len = 0` |
| F1 variant (consume also checks the slot; `todo_reminder.bb`, its last line) | 45 | 2780 | 13893 | 15 | no | | first-stated P1 |
| F3 `:on-full-drop`, ids 1..3 | 54 | 10060 | 47417 | 65 | **yes** | no | restated P1, ids 1-3 |
| F3 `:on-full-drop`, ids {1 2} | 36 | 572 | 2109 | 13 | no | no | restated P1, ids 1 and 2 |
| F2 twin, resend bound k = 1, ids 1..3 | 42 | 12797 | 61698 | 64 | **yes** | no | P2, ids 1-3 |
| F2 twin, k = 1, ids {1 2} | 28 | 960 | 3788 | 16 | no | no | P2, ids 1 and 2 |

`todo_reminder.bb` also prints the interference counts (per id: P1 30, P3 27, port 28, allocated
11 interfering moves; 300 cross obligations for those read sets) and 444 independent pairs of 990.

Which bound was reduced for the two over-limit variants: the id family, `:over [1 2 3]` to
`[1 2]` (2.2), with the matching type bounds (`next` up to 3). It is the one declared bound
whose reduction keeps every law and every fault meaningful (two ids still show a cancel and a
request in flight together; a channel of 1 would make F3 trivial). The F2 twin without a resend
bound was not run: its guards let deliver and lose-ack repeat with `sent-r` growing each time,
so its reachable set has no bound and leaves the type `0..2` at the third delivery; that is an
argument from the guards (9.1), and the reason the first author's run never finished (it was not
host load).

Not measured: everything about the kernel, recife and TLC; the obligation totals of 4.4; the
other cells of 9.1.

## 10. Cost: computing interference with datalog, reducing exploration

### 10.1 Facts

From each compiled machine and its bundle, one fact set, plain EDN tuples. The first four
relations are the traceability relations a requirements-to-evidence query needs anyway (law,
transition, obligation, stamp); the rest are structural and new:

| relation | source |
|---|---|
| `law(l, kind)` | `:laws` |
| `transition(t, machine)`, `owner(t, role)` | `:transitions`; product move `:owner` (4.2) |
| `obligation(o, l, t)` | `inductive/obligations` |
| `stamp(x, status, spec-hash)` | evidence bundle |
| `writes(t, field)` | keys of `:updates` (the medium fields of its link included) |
| `reads(l, field)`, `reads-guard(t, field)` | `ansatz/paths` over the law's or the guard's Expr (ansatz.cljc:85-91) |
| `owns-law(role, l)` | a component law belongs to its component's role |
| `emits(t, type)`, `consumes(t, type)` | `:emits`, `:consumes` |
| `link(id, producer-t, consumer-t, medium)` | `:links` |
| `assumes(x, medium-entry)` | section 5.2 |

Rules (datalog; recursion only in `enables*`):

```
interferes(L, T)   :- reads(L, F), writes(T, F), owner(T, M), not owns-law(M, L).
reprove(L, T)      :- interferes(L, T).
independent(T, U)  :- transition(T, M), transition(U, N), M != N,
                      not shares-write(T, U), not reads-write(T, U), not reads-write(U, T).
enables(T, U)      :- writes(T, F), reads-guard(U, F).
enables*(T, U)     :- enables(T, U).
enables*(T, U)     :- enables(T, V), enables*(V, U).
weakest(X, S)      :- the minimum status over X's own stamp and the stamps of the
                      component entries its obligations use (11, rule 2); assumes/2 carried along
```

`reprove` is the obligation list of section 4.3. It is an over-approximation of interference
(argued, not mechanised: `writes` and `reads` are read from the Expr, so a move that writes a
field to its own value is still counted, and over-counting only adds obligations). `independent`
drives partial-order reduction (POR: of two independent enabled moves, one order is explored;
Godefroid 1996, 16) in our own explorer. 444 of 990 move pairs of the product have different
owners and disjoint write sets (MEASURED, 9.3; the script's test is that weaker one, without the
read conditions of the rule above, so the rule's count is at most 444, TARGET). POR is used only
by our explorer (mutants, conformance trace generation); it is a reduction, never used to claim
`:proven`. TLC via recife explores without it.

Where the datalog lives: the facts are plain EDN produced by the pure function `system/facts` in
hive-domain; hive-domain adds no datalog engine. It computes `reprove` and `independent` directly
(set intersections) and exports the facts so that any datalog engine (datascript, for example)
can answer cross-repository queries over them.

### 10.2 Dynamic programming

1. **Memoised exploration**: the product exploration keys visited states by value (as
   `mutate/explore` does, mutate.cljc:52-89). A `:fault` variant only adds moves, so its
   reachable set contains the fixed product's; the matrix may seed its search with the fixed
   reachable set and expand from the states where a fault move is enabled. A
   `:declaration-edit` or `:component-twin` can remove moves, so it is searched from init.
2. **Interface summaries**: for a component with many internal moves, its projection onto its
   ports (the set of (port-state, message) pairs reachable, with internal moves hidden) is
   computed once per component version and stored in its bundle. The product of summaries is
   explored instead of the product of full machines. Sound for laws that read only port fields and
   cross fields; laws reading internal fields of a component are component laws and are already
   proven. Refused for a law that reads internal fields of two components: `:law-crosses-internals`.

### 10.3 Counts for todo x reminder

| | states | kernel obligations |
|---|---|---|
| naive product, every law everywhere | 2780 reachable (MEASURED) | 2162 (TARGET, 4.4) |
| compositional (Owicki-Gries filter) | 2780 for TLC (no reduction there; TARGET that TLC's distinct-state count equals it) | 331 new + 598 reused by hash (TARGET, 4.4) |
| with POR in our explorer | fewer than 2780 (not measured) | unchanged |
| fault matrix | 10 variants; `:on-full-drop` 10060 states and the F2 twin (k = 1) 12797 at ids 1..3, both over the limit; 572 and 960 at ids {1 2} (MEASURED, 9.3) | per variant: only the obligations at its changed or added moves (TARGET; the reason is a reported observation, not measured here: a live kernel batch of several hundred obligations was too slow on staging for an earlier example) |

Sound, given the lifted-move check: the interference filter (4.3) and the reuse of component
certificates by hash; the argument is prose, the precondition is checked as data, and the step-2
cross-check tests it once. Sound by citation: the safety-only assume-guarantee rule (6.2).
Reduction only: POR in our explorer, summaries for exploration. Refused: liveness as an
assumption, a law crossing two components' internals, unbounded media, a non-lifted move in the
fixed product.

## 11. The system evidence bundle

One file per system, `<out>/<system>.system-evidence.edn`, next to the component bundles. It never
copies a component certificate; it points at the component bundle by spec hash.

```clojure
{:bundle/version 1
 :system :pg/todo-reminder
 :system-hash "sha256:..."          ; canonical form of the SystemDef, the medium catalogue
                                    ; entries it uses, and the component spec hashes
 :components {:todo     {:machine :todo/list       :spec-hash "sha256:..." :bundle "todo.evidence.edn"}
              :reminder {:machine :reminder/outbox :spec-hash "sha256:..." :bundle "reminder.evidence.edn"}}
 :media {:requests {:kind :medium/fifo :capacity 2 :faults #{} :catalogue "sha256:..."}}
 :entries
 {[:pg/todo-reminder :system :pg/no-reminder-for-removed-1]
  {:status :proven :assumptions #{...} :obligations [...] :reused []}
  [:pg/todo-reminder :todo :todo/live-bounded]
  {:status :proven :assumptions #{} :reused-from {:bundle "todo.evidence.edn" :spec-hash "sha256:..."}}
  [:pg/todo-reminder :system :pg/eventual-delivery-1]
  {:status :model-checked :assumptions #{...} :model-checked {:distinct-states 2780 :tool "hive-recife"}}}
 :fault-matrix
 {[:cancels :split] {:variant/kind :declaration-edit :verdict :counterexample
                     :law :pg/no-reminder-for-removed-1 :violation-type :safety :trace [...]
                     :assumptions #{...}}
  [:reminder :retry-resends] {:variant/kind :component-twin :verdict :counterexample
                              :law :reminder/sent-at-most-once-1 :bounds {:ids [1 2]}
                              :assumptions #{{:twin :retry-resends :fault-bound {:resend 1}} ...}}
  [:requests :on-full-drop] {:variant/kind :declaration-edit :verdict :unproven
                             :reason :product-too-large :reached 10060 :assumptions #{...}}}
 ;; every cell's :assumptions carries its effective :fault-bound (9), so a verdict at k = 1
 ;; is never read as a verdict for every k
 :certificates {...}                ; only the NEW obligations' certificates
 :model-checks {...}}               ; hive-recife ModelCheckResult per run, verbatim
```

Subjects are stable: `[system-id component-role law-id]` for a law, `[link-id fault]` for a matrix
cell, and the obligation id of `inductive/obligation-id` (inductive.cljc:109-114) under the
product machine id. Cell verdicts are the four of section 9: `:refused`, `:counterexample`,
`:tolerated`, `:unproven` (with `:reason`: a hive-recife skip reason, `:time-box`, or
`:product-too-large`). Bundle-level failure reasons: `:component-stale`, `:assumption-mismatch`.
Each fault-matrix entry also carries its `:variant/kind` (9).

Rules, each checked by `system/audit` the way `evidence/audit` recomputes statuses
(evidence.clj:229-238):

1. **Staleness**: the system stamp is `:stale` when the system hash differs, or when any component's
   current `evidence/spec-hash` (evidence.clj:137-142) differs from the recorded one, or when a
   component bundle's `evidence/status` (evidence.clj:364-373) is not `:current`. A change in either
   part therefore withdraws every `:proven` of the system, as for a single machine.
2. **Weakest link**: a system entry's status is at most the minimum, in the order
   `:proven > :model-checked > :tested > :unproven`, of its own evidence and of every component
   entry its obligations use as hypotheses. A cross law proven by the kernel whose proof uses a
   component invariant that is only `:model-checked` is stamped `:model-checked`.
3. **Assumptions**: the `:assumptions` of an entry equal the media its obligations read; a reused
   component entry has none.
4. The system bundle's own certificates are re-verified by `proof/reverify` (proof.clj:242) like any
   bundle; the component certificates are re-verified through their own bundles.

`defsystem` (section 13) stamps the generated system namespace with `:hive/proof` the way
`defmachine` does (machine.clj:106-123), plus `:assumptions`.

## 12. Lowerings

| target | how | new code |
|---|---|---|
| kernel | product MachineDef → `inductive/obligations` (inductive.cljc:241) filtered by `reprove` → `lower/ansatz/lower` (ansatz.cljc:398) → `proof/prove!` (proof.clj:206) | the filter only |
| model checking | product MachineDef → `emit/recife` processes, one per move with fairness, sharing one state slot (recife.clj:157-194) → `model/check!` (model.clj:41-55) → hive-recife `check!` → ModelCheckResult with counterexample | the `:terminal` mapping of 8 and the per-cell time box of 9; the fault matrix is one call per cell |
| `hive-test.stateful` | `stateful/machine` on the product (stateful.cljc:62-84) | none |
| mutants | `mutate/unjustified` on the product (mutate.cljc:177-193) with a check function that, per mutant, recomputes the mutant's own reachable domain and re-merges it before checking | the check function below; nothing in `mutate.cljc` itself |
| conformance | several adapters plus a channel adapter (the multi-implementation runner of 6.1, in hive-test) | in hive-test, below |

**Own domain per mutant and per variant (decision).** A guard mutant and a fault variant each
get their OWN reachable domain. Who computes it: the same pure explorer that builds the product's
domain in `system/product` (1.4), exposed as `(system/reachable-domain machine) → {:state-domain
[..]} | refusal`, called once per mutant and once per variant; its result is re-merged into every
transition of that mutant or variant (as `compile-machine` merges a domain, core.cljc:398-403)
before any obligation is built or any exploration runs. `mutate/unjustified` takes, as its check
function, `(fn [m] (default-check (re-merge m (system/reachable-domain m))))`, where a refusal of
`reachable-domain` is classified `:unproven` with its reason, never as refuted. Why: with the
original's fixed domain, every guard-drop mutant that reaches a new state is "refuted" by
`:left-domain` alone (mutate.cljc:65-89, 148-152), for the wrong reason, so the classifier would
report zero survivors and hide exactly the unprotected conjuncts it exists to find. The
single-machine mutant classification has the same requirement
whenever a machine carries an explicit `:state-domain`. New code, honestly: `reachable-domain`
(shared with 1.4), the re-merge, the check function, and the `:unproven` classification; nothing
in `mutate.cljc`.

**Recife ruling.** The composite is a set of recife processes over one shared state map; recife
interleaves processes natively, and its `:fair` / `:fair+` metadata is per process step, which is
why `emit/recife` already emits one process per move when fairness is explicit (recife.clj:1-11,
157-173). The composite needs nothing more: component moves, push-in-producer moves, consume moves
and fault moves are all moves of the flat product. **No `emit/tla_system.clj`, no INSTANCE module,
no growth of emit/tla.clj.** What the fault matrix needs from hive-recife: per run, `:status`,
`:details :distinct-states` on `:ok`, and on `:fail` the counterexample with `:violation-type`
(`:safety`, `:liveness`, `:deadlock`) and `:states` (hive-recife `ModelCheckResult` and `CounterexampleTrace`, `src/hive_recife/schema.cljc` on origin/main ac510d0). That exists.
Two things it does NOT return today and the matrix wants, filed as findings for hive-recife rather
than worked around:

- the **name of the violated invariant** on a `:safety` failure (TLC prints it; the normalized
  `CounterexampleTrace` has only the violation type and states). Without it a cell must re-evaluate
  every law on the last state to name the law. Minimal reproduction: any spec with two invariants,
  one violated; the result does not say which.
- the **action** taken at each step of the trace (the recife global state carries the process `pc`
  but the normalized states drop the step label). Multi-implementation conformance replay (6.1) needs the move sequence;
  re-deriving it by diffing consecutive states is ambiguous when two moves have the same effect.

Earlier draft text chose "one composite TLA+ module, INSTANCE of the emitted component modules";
that choice is withdrawn by the recife ruling. For the record, an INSTANCE design would also have
been awkward with the existing emitter: `emit/tla` names the module after the machine id and emits
`VARIABLES` per field (tla.clj:169-233), so two instances would need renamed variables through
`WITH` substitutions, and the medium fields would belong to neither module.

Trace conformance of several adapters plus a channel adapter (6.1): a composite trace
from recife or from our explorer is a sequence of product moves, each owned by a role. The
conformance runner takes `{role impl}` plus a channel adapter (an in-memory queue, or a real
broker in a `:tested` drive) and a scheduler that, for each move, calls the owner's command and,
for push/consume, the channel adapter. The abstraction function is the union of the per-role
abstractions plus the channel's. This belongs in hive-test; hive-domain
only supplies the product machine with an `:owner` on every move.

## 13. Namespaces, strata and implementation order

This section is authoritative for names and layout. New namespaces are `.cljc` unless they read
files; none is required by `hive-domain.core`, so core.cljc does not grow and no cycle appears.
Strata, lowest first: **S0** data and pure helpers (no hive-domain dependency beyond `expr`,
`schema`); **S1** the existing compiler (`core`, `lower.*`, `transition`, `stateful`, `mutate`);
**S2** the system front end (pure, reads compiled data); **S3** effects and macros (files, kernel,
recife). A namespace may depend only on its own stratum or lower ones.

| namespace | file | stratum | may depend on | public API (each with a Malli function schema) | step |
|---|---|---|---|---|---|
| `hive-domain.values` | `src/hive_domain/values.cljc` | S0 | malli | `(values schema) → [value] \| {:status :unsupported :reason ..}`, moved verbatim from `lower.tla/values` (tla.cljc:201-207); `lower.tla` keeps a delegating `values` so its callers (`state-domain`, tla.cljc itself) are unchanged | 1 |
| `hive-domain.family` | `src/hive_domain/family.cljc` | S0 | expr, malli | `(expand spec) → spec` | 1 |
| `hive-domain.system.schema` | `src/hive_domain/system/schema.cljc` | S0 | schema, malli | `Fault`, `MediumModel`, `Medium`, `Endpoint`, `LinkDef`, `SystemDef`, the source-schema lines of 2.1 | 1 |
| `hive-domain.medium` | `src/hive_domain/medium.cljc` | S0 | expr, values, system.schema | `catalogue`, `(model medium link-id) → {:fields :moves :laws :faults}` (step 1: `:medium/call`, `:medium/fifo`; step 3: the rest) | 1, 3 |
| `hive-domain.system` | `src/hive_domain/system.cljc` | S2 | core, family, medium, values, system.schema, lower.ansatz (`paths`) | `(check spec system-id) → {:valid? :errors}` (ports, binding, lifted moves, ghosts); `(candidates spec a b) → [link]`; `(product spec system-id) → MachineDef \| refusal` (with reachable `:state-domain`, 1.4); `(reachable-domain machine) → {:state-domain [..]} \| refusal` (the explorer of 1.4, also used per mutant and per variant, 12); `(derive spec system-id) → spec'` (product under `:machines`, derived laws under `:laws`) | 1 |
| `hive-domain.system.facts` | `src/hive_domain/system/facts.cljc` | S2 | system, lower.ansatz | `(facts compiled) → [fact]`; `(reprove compiled system-id) → #{[law move]}`; `(independent compiled) → #{[move move]}` | 2 |
| `hive-domain.lower.system` | `src/hive_domain/lower/system.cljc` | S2 | lower.inductive, system, system.facts | `(obligations compiled system-id) → {:new {id obligation} :reused {law [certificate-ref]}}`; `(naive-obligations compiled system-id)` for the cross-check | 2 |
| `hive-domain.faults` | `src/hive_domain/faults.cljc` | S2 | system, medium | `(variants spec system-id) → {[subject variant] {:variant/kind .. :spec ..}}` | 4 |
| `hive-domain.emit.recife` (existing) | `src/hive_domain/emit/recife.clj` | S3 | unchanged, plus system | accepts the product machine; `:terminal` mapping (8) | 4 |
| `hive-domain.system-evidence` | `src/hive_domain/system_evidence.clj` | S3 | evidence, system, system.facts | `bundle`, `status`, `audit`, `verify`, `write!`, `read`, shapes as in evidence.clj | 5 |
| `hive-domain.machine` (existing) | `src/hive_domain/machine.clj` | S3 | adds system, system-evidence | `defsystem` macro; erased record type for ghosts (7) | 3 (erasure), 5 (`defsystem`) |

Model checking stays recife processes through hive-recife: no TLA+ printer for the product, no
INSTANCE module, no growth of `emit/tla.clj` or `lower/tla.cljc`. The only function the
composition reuses from `lower/tla.cljc` is the backend-neutral enumerator `values`, which moves
to `hive-domain.values` in step 1. Tests: `test/hive_domain/system_*_test.clj` per step (kernel
tests tagged `^:kernel` as today); recife runs under a separate test root,
`test-recife/hive_domain/`, so the default suite needs neither recife nor TLC.

Implementation order, each step shippable alone with its own gate. Preconditions: none for steps
1 to 3 (they need neither `:if` in the kernel nor any unmerged branch: the length split of 3.2 is
the fallback); step 4 needs hive-recife to name the violated invariant and keep the step label
(12). Gate numbers marked TARGET must be produced, or the difference explained in the commit.

1. **Derivation front end** (`values` moved, `family`, `system.schema`, `medium` for
   `:medium/call` and `:medium/fifo`, `system/check`, `system/candidates`, `system/product`).
   Gate: (a) a two-counter system (two one-field machines, one FIFO link of capacity 1) derives,
   compiles and steps, with a hand-checked reachable set; (b) todo x reminder declared as
   `doc/composition/model/todo_reminder.edn` with the components of 1.0 yields a product with 45
   moves and 2780 reachable states (MEASURED by the model, 9.3) whose `:state-domain` is that
   set; `core/compile-domain` accepts it and every compiled transition carries it; for every
   domain state and move `transition/step` is nil or in the domain (1.4); (c) a product whose
   reachable set exceeds 10000 is refused `:product-too-large` with `:reached` (precondition:
   domain membership by a lookup built once); (d) the todo
   written with families and written flat have the same `evidence/spec-hash` (2.2); (e) every
   refusal named in 1.2, 2.1, 2.2, 3.2 and 1.4 has a test that triggers it.
2. **Compositional obligations** (`system.facts`, `lower.system`, the lifted-move check in
   `system/check`). Gate: (a) every move of the fixed product passes conditions a to d of 4.3;
   (b) the filtered obligation count is 331 and the naive one 2162 (TARGET, 4.4); (c) a live
   kernel test proves the 13 cross laws (restated P1) and reuses the 598 component
   certificates by hash; (d) the cross-check: the naive 2162 obligations are proven once and
   the verdict per law equals the compositional verdict per law; (e) removing a conjunct of t's
   guard from a product move makes condition b fail: in the fixed product it is refused
   `:not-a-lifted-move`, and in a variant the component invariants reading its writes come back
   into the obligation set; removing an extra (medium) conjunct does neither.
3. **Ghost fields and medium catalogue** (`medium` complete, ghost erasure in `system/check` and
   in `defmachine`'s record type). Gate: P3 proven with ghosts; the erased record of the product
   has no ghost field; `:ghost-read-by-guard` and `:ghost-read-by-update` refusals tested; each
   catalogue entry has a stateful test of its own declared properties; every fault flag marked
   not applicable in 5.1 is refused `:fault-not-applicable`.
4. **Fault matrix through recife** (`faults`, `emit/recife` on the product, `model/check!`).
   Gate: the fixed product is `:ok` and its distinct-state count equals the reachable count of
   step 1; each of the 10 cells of 9.1 ends in its expected verdict, or is `:unproven` with a
   named reason and listed as such in the test; no cell is dropped; a cell that exceeds its
   time box is `:unproven :time-box`, tested with a deliberately small box; at ids 1..3 the
   `:on-full-drop` and `retry-resends` (k = 1) cells are `:unproven :product-too-large`, and at
   ids {1 2} they reach 572 and 960 states (MEASURED by the model, 9.3) and end in
   `:counterexample` at the restated P1 and at P2; the F2 twin without a bound is
   `:unproven :product-leaves-type`; every repeatable fault has a `:fault-bound`; mutants of the
   product are classified with their own reachable domain (12).
5. **System evidence** (`system-evidence`, `defsystem`). Gate: staleness drill (todo limit 2 to 3
   without re-proving: system stamp `:stale`; `:on-stale :error` fails naming the system);
   weakest-link rule test; `:assumptions` printed with every `:proven`.
6. **Adapter library and multi-implementation conformance** (`hive_domain/adapter/*.cljc`
   examples; the runner in hive-test). Gate: an in-memory store and an in-memory queue conform
   to the product traces; a consumer without the idempotency key fails with the move and state.

**Open for the builder** (not decidable from this text; each with the step it belongs to; "comp-N"
is step N of the implementation plan, appendix B):

1. The crash-restart cell (9.1): add a derived safety law (a ghost `effected-v` with
   `consumed = effected`) so the fault is `:refused`, or keep it a liveness `:counterexample` at
   P5. Step: comp-3 (media and ghosts).
2. The default of `:fault-bound` (1) and whether it is per message, per id or per link. Step:
   comp-3.
3. Which bound a gate reduces when a cell exceeds the limit at the declared bounds: the id
   family was chosen for the toy (9.3); a general rule is not decided. Step: comp-4 (fault
   matrix).
4. How `:terminal` reaches recife (marking every process done in a terminal state, 8). Step:
   comp-4.
5. Whether the restated P1 is inductive or needs a strengthening invariant. Step: comp-2.
6. Opt-in pairwise faults: the key and its cost limit. Step: comp-4.
7. The `:checked-on` key on lifted laws: whether the product renames it or
   the lifted-move check reads it. Step: comp-2.

## 14. What this design deliberately does not do

| not done | why | what it would need |
|---|---|---|
| synchronous composition (two components step together) | every real medium between services is asynchronous; synchrony hides the interleavings that fail | a joint move with two owners; lifted-move rule extended to both |
| shared memory beyond declared reads | two components writing one field breaks interference freedom by construction | model it as `:medium/row`, which makes every law over it a cross law |
| unbounded channels | the kernel fragment and TLC need finite state | a parameterised proof (induction on capacity), outside the fragment |
| dynamic topology (components or links created at run time) | the product is computed at build time | a parameterised family of components (`:family` on components), then cutoff arguments |
| timing, deadlines, clocks | the fragment has no real time | timed automata or a tick model; refused today as `:timing-not-modelled` |
| liveness composed by assume-guarantee | unsound without an order between components | well-founded order rule; until then liveness is model-checked on the product |

## 15. Limits, stated plainly

| what the conjunction proof does not cover | how it is tracked |
|---|---|
| the medium really behaving as assumed (Kafka really keeping order per key, the database really at snapshot isolation) | an assumption name in every stamp (5.2); a `:tested` drive through the real medium with the same traces (step 6) |
| timing (a reminder arriving late, a timeout too short) | open risk, listed in the system bundle `:not-covered` |
| capacity beyond the declared bound (3 todos, channel of 2) | the bound is part of the declaration and of the hash; a capacity proof is the parameterised extension of section 14; until then `:tested` with larger bounds |
| a third system touching the same medium | refused: a medium used by a link must have exactly the declared producers and consumers; a third party is a new system declaration |
| the handwritten adapter code | trace and refusal conformance, `:tested`, never `:proven` |
| the lowerings themselves (Expr → kernel, Expr → recife) | lowering-agreement tests, as today |
| the abstraction (3 slots stand for N todos) | stated in the example docstring, as caixa does (caixa.cljc:12-27) |

The kernel fragment is small (closed enums, bounded linear integers), so real systems are proven on
an abstraction and tied to code by conformance. The product state space grows fast (2780 reachable states,
MEASURED, for a toy with 3 ids and a channel of 2; 10060 for one fault variant, MEASURED by `variants.bb F3`, 9.3), so the compositional rule
and the reductions decide whether this scales; the toy does not show that it does.

## 16. Prior art and what is different here

The theory exists. What is missing is the cheap, everyday practice: a specification that is the
source of the code, a composite derived instead of written, and stamps that go stale. Established
names are used throughout this note instead of new ones.

| idea in this note | established name | what hive-domain automates |
|---|---|---|
| re-prove only laws whose read set meets another owner's write set (4.3) | interference freedom; Owicki and Gries, "An axiomatic proof technique for parallel programs I", Acta Informatica 6 (1976) 319-340 (checked against the publication by the first author; not re-checked in this revision) | the read and write sets come from the Expr, so the non-interference check is a set intersection, not a hand proof |
| each component proven under an assumption about its environment (6.2) | rely/guarantee; Jones, "Tentative steps toward a development method for interfering programs", ACM TOPLAS 5(4) (1983) 596-619 (checked against the publication by the first author; not re-checked in this revision). Assume-guarantee; Misra and Chandy 1981 (reference to verify) | the environment of a component is the set of product moves it does not own, computed |
| the whole is the conjunction of the parts, and when circular assumptions are sound (6.2) | Abadi and Lamport, "Composing specifications", ACM TOPLAS 15(1) (1993) 73-132; "Conjoining specifications", ACM TOPLAS 17(3) (1995) (both verified) | safety-only assumptions enforced by the schema: a liveness law is refused as an assumption |
| ports must match: every output accepted (1.2) | interface automata; de Alfaro and Henzinger, "Interface automata", ESEC/FSE 2001, 109-120 (checked against the publication by the first author; not re-checked in this revision) | ports read from `:emits`/`:consumes` and the shared proto; `:uncovered-message` is decided over finite message domains |
| the medium as a chosen, unproven fault model (5) | network semantics; Wilcox et al., "Verdi: a framework for implementing and formally verifying distributed systems", PLDI 2015 (checked against the publication by the first author; not re-checked in this revision) | a catalogue of media as data with fault flags; assumptions carried by name in the stamp |
| generate failure scenarios instead of writing integration tests (9) | lineage-driven fault injection; Alvaro, Rosen and Hellerstein, "Lineage-driven fault injection", SIGMOD 2015 (checked against the publication by the first author; not re-checked in this revision). Model-based testing of communicating machines, the P language (reference to verify) | one variant per (link, fault), verdict from the kernel or hive-recife, re-derived on every declaration change |
| explore interleavings without paying for all of them (10) | partial-order reduction; Godefroid, "Partial-Order Methods for the Verification of Concurrent Systems", Springer, 1996 (verified, book); compositional model checking, Clarke, Long and McMillan 1989 (reference to verify) | independence computed from write/read sets; used only in our explorer, never to claim `:proven` |
| program and proof built together | Hoare triples, weakest preconditions (Hoare 1969, Dijkstra 1976: references to verify) | the generated body IS the model Expr (`defmachine`, machine.clj:389-402) |
| composition in TLA+ as conjunction | Abadi and Lamport as above | recife composes processes by interleaving; hive-domain emits processes, not TLA+ text |

Industrial precedents (TLA+ at Amazon, IronFleet, SPARK): references to verify. The difference
claimed here is not new theory. It is that the composite, its obligations and its fault matrix are
derived from two declarations and an eight-line link, and that every stamp names what it rests on.

## 17. Open questions for the owner (each with a recommendation)

1. **`:assumptions` as a set, not a status word.** Recommendation: the set (5.2); the status order
   stays four words. Decide before step 5.
2. **Where the medium catalogue lives.** In hive-domain (`medium.cljc`) or a separate library with
   its own release and hash. Recommendation: hive-domain for now; the catalogue hash in the bundle
   makes a later move safe.
3. **Liveness composition.** Keep liveness model-checked on the product only, or add the
   well-founded-order rule. Recommendation: product only until a real system's product exceeds what
   TLC can check.
4. **Guard-strengthening mutants** (to find F6-like deadlocks automatically). Recommendation: yes,
   as a second mutator in `mutate`, after step 4; today F6 is a human-written column.
5. **P1 restated.** The first-stated P1 is false of the fixed composite (9.2). Recommendation:
   adopt the restated law ("queued and nothing sent ⇒ not gone, or Cancel in flight") wherever
   the toy is built.
6. **hive-recife findings** (violated invariant name, step action labels in the trace).
   Recommendation: file both in hive-recife before step 4; without them the matrix re-evaluates laws
   on the last state, which is correct but slower and does not give the replay order.
7. **Family index in proto.** A `repeated`-style rpc option for families in the proto behaviour
   options (`proto/hive/domain/v1/options.proto`). Recommendation: add after step 1, so a toy
   declared from proto stays one file.
9. **Pairwise faults.** Opt-in today (9). Recommendation: keep opt-in until the single-fault
   matrix of a real service pair runs inside its time boxes.
8. **Cross-service composition by spec hash** (components from two released artefacts).
   Recommendation: support in the schema from step 1 (it is one `:or` branch), implement the
   bundle lookup in step 5.

## Appendix A. Glossary

| term | meaning here |
|---|---|
| DomainSpec | the declaration format of hive-domain: `:types`, `:operations`, `:laws`, `:machines` (schema.cljc:96-104) |
| kernel, kernel fragment | the Ansatz proof kernel reached through `lower/ansatz` and `proof/prove!`; the fragment is the Expr subset it lowers on staging: closed enums, bounded linear integers, `:and :or :not :implies :in :=`, comparisons; `:if`, `:min`, `:max` are refused (lowering_agreement_test.clj:124-125) |
| obligation | one proof goal of `inductive/obligations`: `:inductive-init`, or `:inductive-step` per law, transition and input (inductive.cljc:241-266) |
| certificate | the kernel's proof object for one obligation, stored in an evidence bundle and re-checkable by `proof/reverify` (proof.clj:242) |
| evidence bundle | the EDN file `evidence.clj` writes and audits: spec hash, per-law status, certificates, model checks |
| stamp, currency (`:current`, `:stale`, `:missing`) | the `:hive/proof` metadata `defmachine` puts on generated vars, and whether the bundle matches the declaration (machine.clj:106-123) |
| status words | `:proven > :model-checked > :tested > :unproven` (evidence.clj:43) |
| twin | a deliberately defective variant of a machine, declared beside it in an example (caixa's `defective-spec`, caixa.cljc:310-320), used to show a law refuses it |
| lifted move | a product move that is a component transition plus medium conjuncts and medium updates (4.3) |
| interference freedom | Owicki-Gries: a proof of one component stays valid if no other step changes what it reads (4.3, 16) |
| WF, SF | weak and strong fairness (8) |
| recife, hive-recife, TLC | recife is a Clojure library that runs TLC (the TLA+ model checker) on Clojure step functions; hive-recife is the hive wrapper that normalises its results to `ModelCheckResult` (`:ok`, `:fail`, `:skip`) |
| trace / refusal / multi-implementation conformance | hive-test checks that tie handwritten code to a model (6.1) |
| P1-P6, F1-F7 | properties and failure modes of the toy (1.0) |
| MEASURED, TARGET | reproduced by the committed model with the given command / everything else (9.3) |

## Appendix B. Provenance

Not needed to read the note; listed so a reviewer can trace decisions. In order: the direction
to generate the interactions and the conjunction proof, with the medium as a named assumption;
correctness by construction as the principle; a survey of prior art; the recife ruling (no TLA+
printer, model checking through recife and hive-recife); a first design; a cold read with 14
gaps and 3 objections; notes on what recife can do; an implementation plan (its steps comp-1 to
comp-6 are the steps 1 to 6 of section 13). Later decisions folded in: terminal states are
declared; a second cold read. The toy and P1-P6/F1-F7 come from an earlier plan for a proving
ground, restated in 1.0. The headroom rule for `len` and counters (3.2) and the rule "prove only
the changed transition's obligations" (10.3) are lessons from earlier proofs.
