# Core emitters: one machine, many languages

A core emitter writes one compiled DomainSpec machine as a file of another
language: the guards, the updates, the named refusals and the invariants, with
nothing to install beside it. A server and a browser can then run the same rules
without hive-domain.

```clojure
(require '[hive-domain.core :as domain]
         '[hive-domain.emit.web :as web])

(def door (domain/compile-domain spec))

(web/render :cljc door :door/m {:namespace 'demo.door})              ; the text, nothing is run
(web/emit!  :cljc door :door/m {:namespace 'demo.door :dir "src"})  ; checked, then written
(web/installed)                                                      ; the languages on the classpath
```

Both answer data. A refusal is `{:status :unsupported :reason ..}`, with nothing
written.

## The languages

| Language | Keyword | Where | The gate needs |
| --- | --- | --- | --- |
| Clojure and ClojureScript | `:cljc` | this library | nothing: the JVM runs it |
| JavaScript and TypeScript | `:js` | `modules/emit-js`, `io.github.hive-agi/hive-domain-emit-js` | node and deno; bun when there is one |
| Elm 0.19 | `:elm` | `modules/emit-elm`, `io.github.hive-agi/hive-domain-emit-elm` | elm and node |
| Python | `:python` | `modules/emit-python`, `io.github.hive-agi/hive-domain-emit-python` | python3, 3.10 or later |
| Go | none yet, `hive-domain.emit.go` | this library | go |

The Go emitter is older and has its own entry ([go-emitter.md](go-emitter.md)).

Every language but CLJC is a jar of its own, so a project resolves only what it
emits, and a change to one language releases one jar. All of them live in this
repository, because a change of the port has to be tested against each of them in
the same commit.

The jars of JavaScript and Python also write the messages and operations of a wire plan,
`hive-domain.emit.wire.js` and `hive-domain.emit.wire.python`. That is no core of a
machine and has no keyword here; see the README of each module.

## What `emit!` has shown when it writes a file

The gate runs the generated text itself, not a description of it, and compares
each answer with the model:

- every exported case: each reachable state of the check scope with each input;
- a sample of cases outside the check scope, counted by `:drawn`: from exported
  cases, each field a comparison reads is moved by the gap between its two sides, and by
  the gap divided by the factor of the field and rounded to both sides, then one
  less and one more; the search starts again from each point it found, so a threshold
  behind another one or a sum of fields is reached, and values are spread over
  each type. It stops at `hive-domain.emit.web.probe/near-cases-limit` points, and
  `:capped? true` in the gate answer says the limit was reached. The points beside
  the starting points are all asked, also then;
- each invariant on its own, for every state of the validity table and for the
  drawn states;
- steps out of the state type, which the text must answer as `:invalid` with part
  `:next`. `:exits` in the answer counts them. At 0 there was none to ask, and the
  check of the next state was never seen to refuse;
- the limits of every field, and for every record each kind of value outside its
  type.

It does not show that the model is right: `prove` and the model check do that.
Outside the check scope it asks a sample, not every state. A sample still misses
a text that is wrong only between two drawn values, a comparison solved by a
product of two fields, and a wrong constant that only the search past the cap
would reach (`:capped? true`). A check scope in which every comparison goes both
ways leaves nothing of this to the sample.

`render` runs nothing and shows nothing.

## Adding a language

1. Write a value of `hive-domain.emit.web.port/ICoreEmitter`. Six methods:

   | Method | Decides |
   | --- | --- |
   | `emitter-id` | the name in every answer, `:js/core`; its namespace is the language |
   | `target` | how names and operators are spelled, and which words are reserved |
   | `described` | which options the language needs; refuses the others |
   | `texts` | every text the gate has to see, by key; pure |
   | `files` | which of them are written, and under which path |
   | `gate!` | runs the texts and compares them with the model |

   The plan, the export of the cases, the refusals as data and the writing are in
   `hive-domain.emit.web`, once.
2. Run the tools of the language through `hive-domain.emit.web.host`: a directory
   of its own for each run, a lookup before the start, a bound on each process.
   A missing tool is `:<language>/gate-unavailable`, never a pass.
3. Ask for what the exported cases do not show with
   `hive-domain.emit.web.evidence`.
4. Name the var in `resources/hive_domain/emitters.edn`:
   `{:js hive-domain.emit.web.js/emitter}`.
5. Test the gate with WRONG texts. Take the right text, change one thing, and
   expect a refusal: a guard, its refusal, an update, the limit of a type, two
   invariants swapped, one invariant that holds the rules of both, the next state
   not checked, an invalid next state called the state. Take one machine whose
   constants lie outside its check scope, like `walk-spec` in the fixtures, and
   change a constant there. A gate that has only seen
   right texts has shown nothing. `modules/emit-js/test` has the list.
6. Make it a module: `modules/emit-<language>/` with its own `deps.edn`,
   `version.edn` and `VERSION`, an alias `:emit-<language>` in the `deps.edn` of
   the root, a job in `.github/workflows/test.yml` that runs
   `scripts/emitter-tests.sh <language>`, and a release workflow like
   `release-emit-js.yml`.

## Tests

```sh
clojure -M:test                                        # the core and CLJC
clojure -M:test:emit-js -d modules/emit-js/test        # one language: js, elm or python
scripts/emitter-tests.sh js                            # the same, and a skipped test fails
```

## Releases

The core is released by `release.yml` with tags `v*`. A module is released when
its `VERSION` changes on main, with tags `emit-<language>-v*`. The module names
a version of the core, so a core that a module needs is released first.
