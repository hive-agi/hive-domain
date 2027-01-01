# Examples

Start at the top. The examples in this first table are small. Run the commands
from the root of the repository.

| Example | What it shows | Run it |
|---|---|---|
| [order](order/proto/order/v1/order.proto) | One `.proto` file with rules, and the [code](order/generated) made from it in Go, TypeScript, Elm, Python and Clojure. [order.clj](hive_domain/examples/order.clj) writes the code. | See [the main README](../README.md#run-it). |
| [first_domain.cljc](hive_domain/examples/first_domain.cljc) | Two shapes, one operation, one law. A function that breaks the law, and the request that shows it. | `clojure -M:dev -m hive-domain.examples.first-domain` |
| [state_machine.cljc](hive_domain/examples/state_machine.cljc) | A machine with declared ends. What `check` says when an end is forgotten. | `clojure -M:dev -m hive-domain.examples.state-machine` |
| [box-office](box-office/README.md) | `prove`, the evidence bundle, and how to read it. | See its README. It needs the prover. |
| [one_spec.clj](hive_domain/examples/one_spec.clj) | One spec, three contracts. hive-domain writes the JSON Schema. It has no writer for OpenAPI or Proto: the example contains two short functions that do it. | `clojure -M:dev -m hive-domain.examples.one-spec` |
| [evidence.clj](hive_domain/examples/evidence.clj) | How a law gets the status `tested`. | `clojure -M:dev -m hive-domain.examples.evidence` |

The larger examples are models of real services. Each one has a long text at the
top of its file that explains the model and what the proofs do not cover.

| Example | What it models |
|---|---|
| [todo.cljc](hive_domain/examples/todo.cljc) | A todo list with a limit, where an id is never used twice. |
| [todo_n.cljc](hive_domain/examples/todo_n.cljc) | The same list for any number of entries: one theorem, proven by induction in the kernel. It says that the limit holds, that the two counters are right, and that the next id is the number of entries plus one. It is written for this machine; `prove` does not make it. Two things are tested, not proven: that the Clojure function `step` takes the steps of the theorem, and that the example takes the same steps as the three-slot `todo.cljc`. |
| [caixa.cljc](hive_domain/examples/caixa.cljc) | A cash register. A payment request that is sent twice counts once. (*Caixa* is Portuguese for cash register.) |
| [parcela.cljc](hive_domain/examples/parcela.cljc) | The life of an installment. Once it is paid it stays paid. (*Parcela* is Portuguese for installment.) |
| [outbound.cljc](hive_domain/examples/outbound.cljc) | A queue of outgoing messages with a limit and retries. |
| [bazaar.cljc](hive_domain/examples/bazaar.cljc) | A payment on an installment, with Proto field numbers. |

Every example has a test. The small ones are tested in
[examples_first_steps_test.clj](../test/hive_domain/examples_first_steps_test.clj)
and
[examples_box_office_prove_test.clj](../test-recife/hive_domain/examples_box_office_prove_test.clj),
`order` in
[examples_order_test.clj](../test/hive_domain/examples_order_test.clj) and
[examples_order_prove_test.clj](../test-recife/hive_domain/examples_order_prove_test.clj),
and `bazaar` in [core_test.cljc](../test/hive_domain/core_test.cljc). The other
large ones have files of their own, `examples_<name>_test.clj`.
