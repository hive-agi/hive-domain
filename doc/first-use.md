# Small helps for the first domain

## Which input breaks a law

The [tutorial](tutorial.md) tries every input in a loop of its own.
`hive-domain.counterexample/counterexamples` does this for you: it runs your function
on every input its operation takes, and answers the inputs for which the law does not
hold. Here it takes the hall of the tutorial and the function that sells seats that do
not exist. Save the program as `dev/broken_requests.clj` in a clone of this repository:

<!-- program: broken-requests -->
```clojure
(ns broken-requests
  (:require [hive-domain.counterexample :refer [counterexamples]]
            [hive-domain.examples.first-domain :as hall]))

(defn -main [& _]
  (let [broken (counterexamples hall/spec :tickets/seats-add-up hall/careless-sell)]
    (println (count broken) "requests break the law")
    (run! println (take 3 broken))))
```

Run it from the root of the clone:

```sh
clojure -M:dev -m broken-requests
```

It prints:

<!-- output of: broken-requests -->
```text
15 requests break the law
{:free 0, :wanted 1}
{:free 0, :wanted 2}
{:free 0, :wanted 3}
```

`[]` means that no input breaks the law. A function of several arguments is called
with all of them, and the input is shown as the vector of arguments. Four things to
know:

- The input types must be finite and give at most 10000 inputs. Otherwise the call
  throws and says what cannot be listed, and why.
- In an operation of several methods an input counts for the first method that
  accepts it, as in dispatch. Only the methods that name the law are tried.
- Only the law is asked. Whether an answer has the output type is not.
- It takes laws between an input and an output, not the invariants of a machine.
  For those, use `prove`.

## A spec you wrote by hand

`prove`, `verify` and the tasks that write code find a module by its
`domain-gen.edn`. In the [tutorial](tutorial.md#from-a-test-to-a-proof) this file names a
namespace and a source directory, and the spec must be in a `.cljc` file at that path.
Or name the file of the spec, relative to the directory of `domain-gen.edn`. Then its
place and its ending are yours to choose:

```edn
{:spec-file "src/shop/rules.clj"}
```

- The path is a string and relative. It may start with `../`, so the file may be
  outside the directory of `domain-gen.edn`. An absolute path is refused.
- The file is read as data and never run. It must hold `(def spec {...})` with the
  map written out, not a call that builds it.
- `prove` writes its evidence to `:output-dir`, which is `src-generated` by default.
- A task that writes a namespace beside the spec also needs `:namespace`.
- `gen`, and `check`, which starts with it, make a spec from `.proto` files. They
  are not for a spec written by hand.

Without `:spec-file` the spec is read from the file that `gen` writes: `:namespace`
as a path under `:output-dir`.

## Two names for one field

The JSON Schema of a type describes the **Clojure value**. The `.proto` facts
describe the **wire**. For a field `order_id`:

| Where | Name |
|---|---|
| the Clojure value, and `[:types <id> :malli :json-schema]` | `order-id` |
| the `.proto` file, and `:name` under `:wire :proto :fields-by-number` | `order_id` |
| the JSON form of Protobuf, and `:json-name` in the same place | `orderId` |

So do not use this JSON Schema to check JSON that a Protobuf library wrote: the names
differ. Use it for Clojure data written as JSON with its own keys.
