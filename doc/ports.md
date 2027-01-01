# Ports: one machine, many hosts and dialects

Design note, no code. It says how a machine that is declared once can run in a browser,
behind HTTP, as tools of an AI agent, or in another Clojure dialect, and what may then be
called proven.

> **Status of this note**
>
> - **Exists**: read in the source of this repository or of hive-test 0.6.3, with the
>   namespace named.
> - **Measured**: the table in 1.3. The text there says how.
> - **Designed**: everything called "proposed". Nothing of it is implemented.
> - **Not known**: listed in section 8.

## 0. The rule behind all of it

A proof is made at build time, on the JVM. It is about the declaration. Every host then
runs that declaration, or code generated from it, and is **compared** with it. So a host
can earn `:tested`, with the bounds of the test. It can never earn `:proven`.

An extension may add a host, a language or a tool. It may not change, unseen, what
`:proven` means.

## 1. The ports

### 1.1 What is there

Three ports already have the shape that this note wants for the others:

| Port | Namespace | Contract | How one is added | Its own test |
| --- | --- | --- | --- | --- |
| Types | `hive-domain.core.port` | protocols `TypeLowering` and `TypeChecker` | a method of `resolve-lowering` or `resolve-checker` | `conformance`: refusing and lowering must agree |
| Generated cores | `hive-domain.emit.web.port` | protocol `ICoreEmitter` | a resource `hive_domain/emitters.edn` in the jar of the language | the gate: the generated text must answer every case like the model |
| Checkers | `hive-domain.checker` | a request map and a verdict map | a method of `check-machine-with` **and** one of `strength` | a checker without a strength throws |

The rule they share: the core knows the port and no implementation. An implementation
registers itself. It is held to a test that comes with the port.

### 1.2 The six ports of this note

A dialect needs the first three. The last three are tools of the build and stay on the
JVM, apart from reading evidence.

| Port | Today | Contract, as data | Laws |
| --- | --- | --- | --- |
| **Evaluate** | `expr/evaluate`, portable | expression, environment -> value or fault | Agrees with the corpus of 4.2. An operator outside `expr/operators` is refused. A fault is never read as true. |
| **Step** | `transition/step`, portable | transition, state, input -> `StepAnswer` | Agrees with the exported cases. The next state is in the state domain. A refused step changes nothing. |
| **State domain** | `state-domain/finite-domain`, portable | type -> all its values, or a reason why not | Each value once. Every value passes the validator of the type. |
| **Kernel** | the maps of `tools/ansatz-ports` and `proof/ansatz-backend` | obligation -> certificate or reason; certificate -> true or not | Only exactly `true` counts. A certificate must state the theorem that the lowering gives now. |
| **Model check** | `recife-port/port` | compiled spec, machine id -> `:ok`, `:fail` with a trace, or `:skip` with a reason | A missing tool is `:skip` or unavailable, never `:ok`. A refuted law has a trace that replays. |
| **Evidence** | `evidence/read`, `status`, `audit`, `verify` | bundle, spec -> currency and one status for each law | A bundle for another spec is `:stale`. Without a kernel nobody answers "verified". |

`transition/step` answers nil both for a guard that is false and for a step that leaves the
state domain. The generated cores already answer better, and the port should take their
answer (proposed):

```clojure
(def StepAnswer
  [:multi {:dispatch :outcome}
   [:ok      [:map {:closed true} [:outcome [:= :ok]] [:next :map]]]
   [:refused [:map {:closed true} [:outcome [:= :refused]] [:refusal :qualified-keyword]]]
   [:invalid [:map {:closed true} [:outcome [:= :invalid]]
              [:part [:enum :transition :state :input :next]]
              [:problem :map]]]])
```

The evaluator, the step and the domain are plain functions, not protocols. A dialect does
not plug in a second evaluator beside ours. It runs ours, or it runs a generated core. Both
are tested in the same way.

### 1.3 Which namespaces have to move

Measured with the ClojureScript analyzer, version 1.12.145, on all 145 source files. Each
`.clj` file was read under the name `.cljc`. "Accepted" means that the analyzer gives no
error and no warning. It does not mean that the code runs, or that it compiles: a call of a
Java method, for example, gives no warning. A file also fails when a file that it requires
fails. No other dialect was measured.

| Files | Accepted | With warnings | Refused |
| --- | --- | --- | --- |
| 67 that are `.cljc` | 64 | 2 | 1 |
| 78 that are `.clj` | 20 | 10 | 48 |

- The `.cljc` file that is refused is `hive-domain.mutate.redundancy`: it requires
  `hive-domain.proof`, which is `.clj`. The two with warnings are
  `hive-domain.emit.protocols.port`, which reads a table of the JVM, and an example.
- The 20 accepted `.clj` files are `hive-domain.conformance`, `hive-domain.checker`,
  `hive-domain.failure`, `hive-domain.expr.clojure`, `hive-domain.behaviour`,
  `hive-domain.bootstrap.decisions`, `hive-domain.glue.route` and 13 parts of the emitters.
- `hive-domain.machine` and `hive-domain.evidence` are refused. The first is refused because
  it requires the second, and the second because it reads files.

What this means:

- **Checking a spec, stepping a machine and lowering its laws** are `.cljc` already. The
  macro `defmachine` and the lowering of `defrefined` are not.
- **Proving, model checking, the workspace tasks and the emitters** stay on the JVM. They
  run other programs, read files or load the kernel.
- **Reading evidence should move** (proposed). A browser or a server in another dialect
  should be able to ask: is this bundle for my spec, and what does it say of each law? That
  needs the bundle schema, `status` and the spec hash, but no kernel.
- `hive-domain.conformance` needs Malli and nothing of the JVM. It can be renamed.

One obstacle is not a matter of the file name. There are two canonical printers and two
SHA-256 functions: `hive-domain.evidence` uses the one of the JVM, and
`hive-domain.case-export` has its own, portable one. They also hash different things: the
first the whole spec, the second one machine. The move should keep one printer. A test must
show that the hashes of the stored bundles do not change. Otherwise every bundle turns
`:stale`.

## 2. Extension without silent change

### 2.1 The gap

The lowering turns a law into a theorem. The kernel checks the theorem, not the law. So a
wrong lowering can make a false law `:proven`. Three things guard it today:

1. The operator tables of `hive-domain.lower.ansatz` and `hive-domain.expr` are private
   maps. A test (`no-namespace-can-add-or-replace-an-operator`) checks that these two
   namespaces have no multimethod that another namespace could extend.
2. `hive-domain.lower.version/lowering` is a number that a person raises when a law may lower
   to another theorem. A bundle with another number is `:stale`.
3. `proof/reverify` lowers every law again and compares the theorem with the certificate.

What is missing: only `verify` does the third. `status` and the proof stamp look at the
number, so when nobody raised it, an old bundle stays `:current` for them. And the third one
compares the running lowering with itself. When the same changed code runs in `prove` and in
`verify`, both agree.

### 2.2 A fingerprint of the lowering (proposed)

```clojure
{:lowering/version 4
 :lowering/fingerprint {:library "0.6.0"            ; as in :versions
                        :theorems "sha256:..."      ; what the lowering does
                        :source   "sha256:..."}}    ; what the lowering is
```

- `:theorems` is the hash of what the running lowering answers for a fixed corpus: each
  operator in each position where it may stand, with each kind of type, and each refusal.
  It sees a function that was replaced in the running process. It does not change for a new
  comment. It sees only what the corpus asks.
- `:source` is the hash of the source of the lowering namespaces and of everything of ours
  that they require, found by following the `:require` forms, not from a list by hand. It
  sees every change of the text. It does not see a function replaced at run time.

`status` answers `:stale` when `:theorems` differs. `verify` also compares `:source`, and
refuses with a reason of its own, `:lowering-source-differs`.

The price of `:source`: a corrected docstring in one of these files makes `verify` refuse the
bundles of all users until they run `prove` again. Hashing the forms as read, without
docstrings, removes most of that. **Recommendation:** hash the forms as read, and let
`:source` count in `verify` but not in `status`.

A fingerprint is a guard against accidents, forgotten numbers and unnamed extensions. It is
no guard against code that runs in the same process and wants to lie: that code can change
the check too. Against that, run `verify` in a fresh process, with the published jar.

### 2.3 An extension has a name (proposed)

Every registered implementation that took part in a result is written into the bundle and
into the stamp:

```clojure
{:extensions [{:port :model-check, :id :my.tool/checker, :version "1.2.0"
               :hash "sha256:..."}]}
```

| What is added | How | What its results may be called |
| --- | --- | --- |
| A host or a binding | binding port (section 5) | `:tested` |
| A target language | `ICoreEmitter` | the gate's answer, no status of a law |
| A checker | `check-machine-with` and `strength` | what its strength says; an unknown id is refused by the reader |
| A prover (a search) | the `:prove` half of the kernel port | `:proven`, because the kernel checks its certificate again. A bad prover costs time, not truth |
| An operator of the language, or its lowering | **not from outside** | A change of hive-domain, with a higher `lowering` number |

The last row keeps the closed tables closed. An open table with a recorded name would be
possible. But then `:proven` would mean "proven, if the lowering of somebody else is right",
and each reader would have to judge that. No use for it is known today.

A bundle that names an extension which the reader does not have, or has with another hash,
is `:stale` with the reason `:unknown-extension`.

## 3. re-frame

### 3.1 The mapping

| Machine | re-frame |
| --- | --- |
| state | one declared path in `app-db`, such as `[:todo/list]` |
| transition | one event with the id of the transition |
| input | the second element of the event vector: `[:todo/complete-1 {}]` |
| guard | decides whether the event is refused. A refusal is an effect with a name |
| updates | the new value of the path, as the `:db` effect |
| invariant | nothing at run time in production. An assertion in development |
| derived value | a subscription on the path |
| other effects | declared outputs of the transition: a name and data, no function |

### 3.2 What is generated

The `:cljc` core emitter already writes a machine as a namespace that requires nothing. Its
gate replays the text on the JVM. The generated header says that a ClojureScript host was
not replayed. The browser part needs little beside it (proposed):

```clojure
(ns shop.todo.events
  (:require [re-frame.core :as rf]
            [shop.todo :as todo]))          ; the generated core

(defn- handler [transition outputs]
  (fn [{:keys [db]} [_ input]]
    (let [answer (todo/step transition (get db :todo/list) (or input {}))]
      (if (= :ok (:outcome answer))
        {:db (assoc db :todo/list (:next answer))
         :fx (outputs transition input)}
        {:fx [[:hive-domain/refused (assoc answer :transition transition)]]}))))
```

- **Guard and update stay in one handler.** An interceptor that refuses, with the update in
  the handler behind it, can be left out by mistake. Then the update runs without its guard.
- **A refusal has no `:db` effect.** So it cannot change the state.
- **`defmachine` can serve ClojureScript.** A macro runs on the JVM when the ClojureScript
  compiler does. So it can read the evidence file and compare the spec hash there, as today,
  and put the stamp into the code as data. What it expands to must change: today it uses
  classes and namespaces of the JVM. A compiler that runs in the browser itself is not
  served.

### 3.3 What is proven and what is checked

| Claim | Where | Word |
| --- | --- | --- |
| Every transition keeps the invariants | build, kernel | `:proven`, about the declaration |
| A law on one step | build, kernel | `:proven` |
| Something happens in the end | build | `:proven` or `:model-checked`, and only under the declared fairness. In a user interface that is a statement about a person: "who can finish the task will do so" |
| The generated core answers like the declaration | build, gate on the JVM | every exported case, and a sample outside |
| The same text answers like that in JavaScript | tests, on a JavaScript host | `:tested` |
| The handlers do what the core says | tests, with `hive-test.re-frame` | `:tested` |
| No other handler writes to the path | tests and development | `:tested` |
| The stamp belongs to this code | when the page loads: compare two hashes | a mismatch is shown, not hidden |

`hive-test.re-frame` exists. It runs the registered handlers without running their effects,
and explores the app like a state machine. What is missing is the comparison of that app
with the exported cases.

**The largest hole is the path.** `app-db` is open: any event handler may write to
`:todo/list`. No proof about the machine speaks about that. A global interceptor should
compare the path before and after each event, in tests and in development, and report every
change that did not come from an event of the machine.

### 3.4 The toy

The machine is [todo.cljc](../examples/hive_domain/examples/todo.cljc): three entries, a limit
of two open or done ones, ids that are never used again. It has 15 transitions without
input, such as `:todo/complete-1`.

- The button "done" of entry 2 sends `[:todo/complete-2 {}]`. The subscription asks the
  generated `complete-2-enabled` whether to show it.
- "New" has no single event: `:todo/add-1`, `-2` and `-3` are three transitions, and the
  state decides which one is meant. The binding needs a rule for that; see 5.2.
- The text of an entry is not in the model. It lives beside the machine, at another path,
  and no law speaks about it.

## 4. Dialects

### 4.1 What a dialect has to provide

Reading of the source for ClojureCLR, which takes the reader branch `:cljr`:

- `hive-domain.core.port` has a `:cljr` branch.
- `hive-domain.expr` has only `:clj` and `:cljs` branches in `exact`, `ordered` and the table
  of the arithmetic operators. Without a branch, `:+`, `:-` and `:*` have no function, and
  `exact` answers nil. So **the evaluator does not work there today**.
- `hive-domain.case-export` has the same gap where it reads a character and prints a word in
  hexadecimal.
- `hive-domain.lower.obligation-id/escaped` has the same gap. There it is worse: two different
  ids can become one. It matters only if somebody lowers laws in such a dialect.

**A missing branch must be an error.** `#?(:clj a :cljs b)` is silent for everybody else.
Either every such form has a `:default` that throws, or a check lists the forms without one.
This is the first step, before any port.

A dialect can also take the short way: run the generated `:cljc` core. It requires nothing,
not even Malli, and it needs only integers, keywords, maps and `cond`.

### 4.2 The conformance kit (proposed)

A directory of EDN files, made on the JVM. No code, so a host that is not Clojure can
replay it too.

| File | Holds | Exists |
| --- | --- | --- |
| `kit.edn` | format, spec hash, version of hive-domain, the hash of each other file, the bounds | no |
| `expressions.edn` | expression, environment, value or fault. Every operator, with nil, and at the limits of the integers | no |
| `cases/<machine>.edn` | every reachable state with every input: the next state, or the name of the refusal. And all states of the domain, each marked as valid or not | yes, `case-export/export-cases` |
| `traces/<machine>.edn` | runs of several steps from the first state, with a seed | the shape is in `hive-test.conformance` |
| `excluded.edn` | what a dialect may leave out, each with a reason | no |

Cases find a wrong step. Traces find an implementation that keeps something from earlier
steps. Refusals are part of the cases, but one more rule holds for them: after a refused
step the state must be what it was. `hive-test.conformance.refusal` checks that for an
implementation in Clojure.

The answer of a replay is data too:

```clojure
{:status :tested, :kit "sha256:...", :dialect {:id :my.dialect/clr :version "1.12.0"}
 :traces 40 :steps 1200 :seeds [7]
 :bounds {:cases 420 :expressions 3000}
 :uncovered [], :excluded [{:kind :integer-overflow :count 12 :reason "..."}]}
```

`hive-domain.conformance/entry` already takes such a map. It answers `:tested` only with at
least one trace and one step, and copies `:bounds` and `:uncovered`. It would have to copy
`:kit`, `:dialect` and `:excluded` as well.

### 4.3 What a dialect may claim

- `:tested`, with the bounds and with the number of what was left out.
- Never `:proven` and never `:model-checked`. The intake has no such answer.
- A disagreement is `:failed`, with the one case that shows it. It is not an exclusion. An
  exclusion is written before the run, and it has a reason.

Three places where dialects are known to differ, so the corpus must ask them: an integer
that passes the limit of the host, `1` against `1.0`, and a comparison of three values with
a nil behind a pair that is already false.

## 5. Bindings: REST, MCP, re-frame, gRPC

### 5.1 One port (proposed)

A binding connects the requests of one kind of host with the transitions of one machine. It
is a table, reviewed by a person, and one implementation for each kind of host:

```clojure
(defprotocol IBinding
  (binding-id [this])             ; :rest/ring, :mcp/server, :re-frame/events
  (described [this table])        ; the listing: OpenAPI, the tools, the events
  (decode [this table request])   ; {:transition id :input value} or {:refusal ..}
  (encode [this table answer]))   ; a StepAnswer as a response of the host
```

`decode` and `encode` are pure. They get no state, so they cannot decide anything about the
machine. The host does the rest: read the state, `step`, write the state, as one atomic
action.

A part of this exists. The `:glue` table ([glue.md](glue.md)) lists every transition of a
machine with its direction and its effect. It is pinned by the hash of the spec, and has a
hash of its own. The driver behind it steps one owner, one request at a time, and
refuses a request that was decided on an old state. A binding should be a second table over
the same transitions, with the same two hashes, and should use that driver on the JVM.

### 5.2 One request, one transition

A row names a request and what it means:

```clojure
{:machine :todo/list
 :spec-hash "sha256:..."
 :rows
 [{:request {:method :post :path "/todos"}
   :one-of  [:todo/add-1 :todo/add-2 :todo/add-3]
   :refusal :todo/cannot-add}
  {:request {:method :post :path "/todos/{id}/complete"}
   :by      {:id {1 :todo/complete-1, 2 :todo/complete-2, 3 :todo/complete-3}}}]
 :not-bound {:todo/reopen-1 "no page offers it yet"}}
```

- `:to` names one transition.
- `:by` chooses with a value from the request. An id that is not in the map is "not found".
- `:one-of` lets the state choose. That is allowed only when **at most one** of them is
  enabled in every state of the domain. When none is, the request is refused under the name
  in `:refusal`.
- A transition without a row must stand under `:not-bound`, with a reason. The example is
  shortened: the other eight transitions would need a row or a reason too.

### 5.3 What is generated, checked and tested

| | From | Word |
| --- | --- | --- |
| Routes, tools, events | the table | generated |
| The schema of each input | the type of the input. JSON Schema exists as a facet of `compile-domain` | generated |
| The OpenAPI document, the list of tools | table and schemas. hive-domain has no writer for OpenAPI today | generated |
| The table of refusals with their codes | the named parts of the guards | generated |
| Every row names transitions that exist, every transition has a row or a reason, no two rows take one request | the table | **checked at build time, completely** |
| `:one-of` has at most one enabled transition | every state of the finite domain | **checked at build time, completely** |
| The binding adds no behaviour: an accepted request does exactly one step, a refused one does none | the shape of the port: `decode` sees no state, `encode` changes none | by construction, if the host uses the generated handler |
| `decode` reads real requests correctly: wrong JSON, missing fields, `"2"` against `2` | requests | `:tested` |
| The running host answers like the model | the cases of the kit, sent as requests | `:tested` |

The word "proven" is not in this table. The checks go through all of a finite set, but they
are no proof by the kernel, and the evidence must not call them so. The bundle should say
`:checked`, as the compatibility check does.

### 5.4 The hosts

| | REST | MCP | re-frame | gRPC |
| --- | --- | --- | --- | --- |
| A request | method, path, body | call of a tool, with arguments | event vector | call of an RPC |
| Accepted | 200 with the new state | result | `:db` effect | the response |
| Refused by a guard | 409, with the name of the refusal | result marked as an error, with the name | effect `:hive-domain/refused` | `FAILED_PRECONDITION`, with the name |
| Input of the wrong type | 400, with the field | the same, with the field | the same effect, `:invalid` | `INVALID_ARGUMENT` |
| Not in the table | 404 or 405 | unknown tool | no handler | `UNIMPLEMENTED` |
| Decided on an old state | 412, when the client sent a version | error `:stale-version` | cannot happen: events run one after another | `ABORTED` |
| Today | nothing | nothing | nothing | the options of the `.proto` file make the machine from the service, and the server protocol can be generated. No handler that steps the machine is generated |

A refusal is never a 500, and never an accepted answer with a hint in it.

### 5.5 The toy: todo as REST and as MCP

From one declaration, with the rows of 5.2:

```text
POST /todos                 -> 200 {"next": 2, "live": 1, "done": 0, ...}
POST /todos                 -> 200 {"next": 3, "live": 2, "done": 0, ...}
POST /todos                 -> 409 {"refusal": "todo/cannot-add"}      two are open
POST /todos/2/complete      -> 200
POST /todos/2/complete      -> 409                                     already done
POST /todos/9/complete      -> 404
```

As MCP, the same rows are two tools: `todo_add` without arguments, and `todo_complete` with
`{"id": 1 | 2 | 3}`. The third `todo_add` answers an error that names `todo/cannot-add`, so
the agent learns the rule and not only that something failed.

The test of both is one list, the exported cases: 28 states times 15 transitions, 420 cases
when every transition has a row. For each case the test puts the host into the state, sends the request, and compares the answer and the state
after it. For `:one-of` rows, several cases share one request.

## 6. What is out

- **Proving in the browser.** The browser compares hashes and shows what the build found.
- **A second kernel.** Every `:proven` comes from one kernel. A second one would be a
  second meaning of the word.
- **Operators from outside** (2.3).
- **Exactly-once delivery, storage and the network.** A binding maps requests. What lies
  between two systems is the subject of [composition.md](composition.md).
- **The text of an entry, a user, a session.** What no law reads is not in the machine.

## 7. The steps, smallest first

Each step is useful without the next one, and each has a test that must fail first.

1. **No silent dialect.** A check that finds reader conditionals without a branch for the
   other dialects. The guard test of 2.1 covers every namespace of the lowering.
2. **The fingerprint** (2.2). Test: replace one function of the lowering in the running
   process, prove a false law, and see `verify` refuse the bundle in a fresh process.
3. **The kit** (4.2): `kit.edn` and `expressions.edn` beside the exported cases. First user:
   ClojureScript on node.
4. **Evidence that every dialect can read** (1.3), with one canonical printer.
5. **The binding port** with its complete checks (5.3), and REST as the first host. Test: a
   table with two rows for one request, one with a forgotten transition, and a `:one-of`
   with two enabled transitions are each refused by name.
6. **MCP**, as the proof that the port fits a second host. When it needs a change of the
   port, the port was wrong.
7. **re-frame** (section 3), with the watch on the path.

## 8. What is not known

- Whether the canonical text of `hive-domain.evidence` and that of `hive-domain.case-export`
  are equal for every spec.
- Whether Malli loads on ClojureCLR. `hive-domain.transition` requires it.
- How long a replay of a large kit takes in a browser.
- How large the corpus for `:theorems` must be, so that no operator can change unseen. A
  mutation test of the lowering would tell.
- Whether `:one-of` is enough for machines with real input, where the state chooses a value
  and not a transition.
