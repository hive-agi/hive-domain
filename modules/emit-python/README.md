# hive-domain-emit-python

One compiled DomainSpec machine as a Python module that imports the standard
library only: frozen slotted dataclasses, enums and pure functions. Python 3.10
or later.

```clojure
;; deps.edn: io.github.hive-agi/hive-domain-emit-python {:mvn/version "0.1.1"}
(require '[hive-domain.core :as domain]
         '[hive-domain.emit.web :as web])

(web/emit! :python (domain/compile-domain spec) :counter/m
           {:module 'demo.counter :dir "py/src"})
;; => {:status :emitted :emitter :python/core :written ["py/src/demo/counter.py"]
;;     :gate {:host :python :version "3.10.16" :cases 18 :drawn 6 :exits 0 :checks 525} ..}
```

`emit!` needs `python3` on PATH, since it runs the module against every exported
case of the model, cases drawn outside the check scope and steps out of the state
type before it writes the file. Without it, or with a Python older than 3.10, it
refuses with `:python/gate-unavailable` and writes nothing. `web/render` needs no
Python and proves nothing.

The annotations of the text are not checked by the gate (no type checker is part
of it); `mypy --strict` was run by hand on 16 texts and found no error.

Measured: the whole test suite (27 tests, 294 assertions) on Python 3.10.16,
3.11.15, 3.12.8, 3.13.1 and 3.15.3; the text of the five machines of
`python-live-test` (counter, horizon, publish, gate, odd) on 3.10.16, 3.11.15,
3.12.8, 3.13.1, 3.14.11 and 3.15.3; the nesting limit (200 brackets read, 201
refused) on 3.10.16, 3.11.15, 3.12.8, 3.13.1 and 3.15.3. Python 3.8 does not load
the text and the gate refuses it as too old.

What the module declares is in the docstring of `hive-domain.emit.web.python`. How
the emitters work together is in
[doc/core-emitters.md](../../doc/core-emitters.md).

## Contracts of a wire plan

`hive-domain.emit.wire.python` writes a plan of `hive-domain.wire.plan` as one module
of the standard library: a frozen dataclass for each message, an enum for each enum, a
strict codec, and for each service a `Protocol` with a client and a server over a
transport function. It needs hive-domain 0.6.0 or later.

```clojure
(require '[hive-domain.emit.wire.python :as contracts]
         '[hive-domain.wire.plan :as plan])

(contracts/emit! (plan/plan spec) {:module 'shop_contracts.offers} "py/src")
;; => {:status :emitted :emitter :python/contracts
;;     :written ["py/src/shop_contracts/offers.py"] :gate {:host :python ..} ..}
```

```python
offer = decode(Offer, text)          # an Offer, or Problem(path, reason)
text = encode(offer)                 # checked on the way: a str, or a Problem
client = OfferServiceClient(send)    # send(path, text) -> (status, body)
send = OfferServiceServer(service)   # the same function, answered by a service
```

`emit!` writes the file only after python3 answered every case of
`hive-domain.wire.vectors` for the plan.

Tests, from the root of the repository. The tests of the contracts need `protoc`:

```sh
clojure -M:test:emit-python -d modules/emit-python/test
scripts/emitter-tests.sh python
```
