# Coming from 0.5.3: which answers to ask for again

Version 0.5.3 and older could give a wrong answer in some cases. This page lists the
cases that this version repairs, says which answers were right, and what to run
again. The [changelog](../CHANGELOG.md) has the details and the rewrites.

## In short

1. Upgrade everything that reads evidence bundles before, or together with, what
   writes them. 0.5.3 refuses a bundle of the new version.
2. Run `prove` again for every module. A bundle written by 0.5.3 or older is `:stale`,
   and none of its rows counts. Only `defrefined` still takes such a bundle, after it
   has compared it (see the end of this page).
3. Compile every `defrefined` again, now with `:vars`.
4. If you use the TLA+ export, export the modules again and run TLC again. The table
   says for which laws the old result can be wrong.

## Answers that could be wrong

| Where | What 0.5.3 could say | When | What to do |
|---|---|---|---|
| `defrefined` | `:proven` for a function that returns a wrong value | An argument is named like something the generated code calls, such as `:min` or `:not` | Compile again |
| `defrefined` | the same | A value is written into a variable whose type is too narrow for it | Take the bundle from `all-obligations` and prove the new condition, or widen the type |
| `defrefined` | the same | The tree, a contract or the type of a variable changed after the proof | Give `:vars`. A bundle that does not fit is refused: prove again |
| `defrefined` | the same | A called contract writes a variable with a namespace, such as `:order/count` | Write its old value as `:old.order/count`, and prove again |
| `defrefined` | the same | A variable is read before the tree writes it | The tree is refused. Write the variable on every way to the read |
| `defrefined` | a function that computes with nil | An argument has a namespace, such as `:m/a` | The tree is refused. Rename the argument |
| `defrefined` | `:proven` for a function that returns nil or a wrong value | A value is read from a place that can be empty: an optional field, a field below one, an element that can be nil. Or a type of the domain has the name of a Malli schema, or another meaning in a local `:registry` | The tree is refused. Make the field required, or give the function the value itself as an argument. Give the type a name of its own in the domain |
| `defrefined` | a function that calls the wrong operation | Two called operations differ only in their namespace, and their contracts name no `:impl` | The tree is refused. Give each contract its `:impl` |
| `check`, `run-verdict` | valid, `:verified` | A machine lists a step law under `:invariants`, and nothing model-checked it | `check` refuses it. Declare an invariant of its own |
| `check` | valid | A step law has no value at a step that the machine takes, for example because a field is nil | `check` refuses it. Say in the law what holds without the field |
| `check` | valid | An invariant is false in a state that the machine reaches, or a step law is false at a step that it takes. Only a model check or a proof found that | `check` refuses it, as `:reachable-violates-invariant` or `:step-violates-law`, with the state. Repair the guard, the update or the law. For a machine with more than 10000 states, give a larger `:exploration-limit`: a law that `check` could not decide is `:law-not-decided`, which is not valid. **A machine without finite states can still be called valid**, for example one with a field `:int` without limits and no `:state-domain`: `check` does not walk it, and names it in `:exploration`, `{:status :partial :not-explored [..]}`. Give the field limits, or the machine a `:state-domain` |
| `check` | valid | A law of an operation reads a field that its types do not have, for example a misspelt one. The law reads nil there | `check` refuses it, as `:unknown-field`. Correct the name of the field, or add the field to the type |
| `check` | valid | A list stands where a vector belongs, for example the answer of `map` in a `:state-domain` | `check` refuses it. Write a vector, or call `vec` |
| `check` | valid | A Float stands where a Double belongs, for example `(float 0.5)` in the `:state-domain` of a transition. The step from that state was not followed, so a dead end behind it was not found | `check` refuses it, as `:float-not-double`. Write a Double, `0.5` |
| `prove`, and the TLC checker | `:model-checked` for a false law that something happens (`:liveness`, `:leads-to`, `:always-eventually`) | The machine declares `:fairness`, and two moves lead from one state to the same next state | Run `prove` again. Compile the `defmachine` again with the new bundle: until then it keeps its old stamps |
| The TLC checker (`check-machine-with`, `:checker :tlc`) | `:holds`, `:ok? true` | `:properties` names a law that TLC did not get: a misspelt id, or a law that is no invariant and no liveness law of the machine, such as a step law | Ask again. The answer for such a law is `:not-proven` now: correct the id |
| `prove` | evidence for a law that says nothing | The premise of the law never holds, and another law of the spec has a large premise | Run `prove` again. The law is `unproven` then: repair the premise |
| `run-verdict` | `:verified` | The bundle was read from a file, copied or edited | Call `verify`, which checks the certificates again |
| Compatibility of two contracts | `:compatible? true` | Asked with `:lower` or `:model`, so without a proof | Ask with a proof backend |
| Compatibility of two contracts | `:compatible? true`, also with a proof | A name of the state was taken for the result, a field of something without a type was read as an integer, the provider changes a name that its own `:frame` leaves out, or its promise can never hold | Ask again. Each of these is refused by name now |
| TLA+ export, then TLC | no error for a false law | A `:not` stands directly under `:in`, a comparison, arithmetic, `:min`, `:max` or `:nth` | Export and check again |
| TLA+ export, then TLC | an answer about another law | A `:quot` has a negative dividend | Export and check again |
| TLA+ export, then TLC | no error | `:count` of a text field | The export refuses it. Declare a `:vector` |
| `layer-stamp` | `:current` | A second `defmachine` in the namespace took a method name of the first | Give the transitions different names |
| Core emitters | the gate passes | A limit stands behind another limit, or on a field with a factor, as in `3 * a <= 30000` | Emit again. The gate now asks on both sides of the limit |
| Core emitters | `close-enabled`, or its name in another language, answers true | The input or the state is missing or outside its type, and the guard does not read what is wrong. The step itself was refused | Emit again. The Elm core is not affected |

## Answers that were right

- **The kernel.** We know of no wrong proof that the kernel accepted. The wrong answers
  came from the code around it: from what it was asked, or from what was concluded
  from its answer.
- **`prove` and `:quot`.** The fault in the export is not in `prove`, which does not
  read that text.
- **The steps of the core emitters.** The gate could miss a wrong constant. But this
  version writes the same text as 0.5.3 for every language, except the guard functions
  of the table above.
- **Bundles of `defrefined` that still fit.** You need no new proof when the tree, the
  contracts and the types are the ones of the proof, no written value can leave its
  type, and no condition reads the old value of a variable with a namespace. `defrefined`
  compares them for you, and refuses the others by name.

A row that you recorded as `:tested` does not say for which tree or which types it was
tested. It is not compared. Run those tests again if the tree changed.
