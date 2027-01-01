# hive-domain-emit-js

One compiled DomainSpec machine as an ES module that imports nothing: plain
JavaScript with JSDoc types, or TypeScript.

```clojure
;; deps.edn: io.github.hive-agi/hive-domain-emit-js {:mvn/version "0.1.1"}
(require '[hive-domain.core :as domain]
         '[hive-domain.emit.web :as web])

(web/emit! :js (domain/compile-domain spec) :counter/m
           {:module "generated/counter" :form :ts :dir "web/src"})
;; => {:status :emitted :emitter :js/core :written ["web/src/generated/counter.ts"]
;;     :gate {:hosts {:js "node 22.22.1" :ts "deno 2.9.9" :bun "bun 1.4.5"}
;;            :types :checked :cases 18 :drawn 6 :exits 0 :checks 556} ..}
```

`emit!` needs `node` and `deno` on PATH, since it runs the module against every
exported case of the model before it writes the file. Without them it refuses with
`:js/gate-unavailable` and writes nothing. `web/render` needs neither and proves
nothing.

With `bun` on PATH it runs both forms there too, and a wrong answer refuses the
file like any other. node and deno share an engine, V8. bun has the engine of
Safari. Without bun the answer says `:bun :absent`.

What the module exports is in the docstring of `hive-domain.emit.web.js`. How the
emitters work together is in [doc/core-emitters.md](../../doc/core-emitters.md).

## Contracts of a wire plan

`hive-domain.emit.wire.js` writes a plan of `hive-domain.wire.plan` as one ES module
that imports nothing: a type for each message and enum, a strict codec, and a client
for each service over a transport function. It needs hive-domain 0.6.0 or later.

```clojure
(require '[hive-domain.emit.wire.js :as contracts]
         '[hive-domain.wire.plan :as plan])

(contracts/emit! (plan/plan spec) {:module "shop/offers" :form :ts} "web/src")
;; => {:status :emitted :emitter :js/contracts :written ["web/src/shop/offers.ts"]
;;     :gate {:hosts {:js "node v22.22.1" :ts "deno 2.9.9"} :types :checked ..} ..}
```

```ts
const read = decode(Offer, text);    // { outcome: "ok", value: an Offer }, or
                                     // { outcome: "invalid", problem: { path, reason } }
const text = encode(Offer, offer);   // the same, checked on the way
const client = offerServiceClient(send); // send(path, text) -> Promise {status, body}
```

A value is a plain object with camel case keys, and an enum is the name of the spec
as a text, so a state read from the wire feeds the core of a machine.

`emit!` writes the file only after the module answered every case of
`hive-domain.wire.vectors` for the plan. `:js` needs node, and the answer says
`:types :not-checked`. `:ts` needs deno too, which replays the TypeScript and checks
the types of both forms. bun is not asked.

## Numbers of a machine

Every number is an integer within the limits of its field. Round what a browser
measures before it goes in.

Tests, and what one call costs, from the root of the repository. The
tests of the contracts need `protoc`:

```sh
clojure -M:test:emit-js -d modules/emit-js/test
deno bench --no-lock modules/emit-js/bench/counter.bench.mjs
```
