# hive-domain-emit-elm

One compiled DomainSpec machine as an Elm 0.19 module that imports nothing.

```clojure
;; deps.edn: io.github.hive-agi/hive-domain-emit-elm {:mvn/version "0.1.1"}
(require '[hive-domain.core :as domain]
         '[hive-domain.emit.web :as web])

(web/emit! :elm (domain/compile-domain spec) :counter/m
           {:module 'Generated.Counter :dir "frontend/src"})
;; => {:status :emitted :emitter :elm/core :written ["frontend/src/Generated/Counter.elm"]
;;     :gate {:host :elm :version "0.19.3" :node "v22.22.1"
;;            :cases 18 :drawn 6 :exits 0 :checks 69} ..}
```

`emit!` needs `elm` and `node` on PATH, since it compiles the module and runs it
against every exported case of the model before it writes the file. Without them it
refuses with `:elm/gate-unavailable` and writes nothing. `web/render` needs neither
and proves nothing.

elm takes `elm/core` and `elm/json` from its own cache, and downloads them once
when they are not there. The generated module itself needs `elm/core` alone.

What the module exposes is in the docstring of `hive-domain.emit.web.elm`. How the
emitters work together is in [doc/core-emitters.md](../../doc/core-emitters.md).

Tests, from the root of the repository:

```sh
clojure -M:test:emit-elm -d modules/emit-elm/test
```
