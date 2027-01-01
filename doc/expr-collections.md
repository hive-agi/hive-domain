# Bounded collections in Expr

Use `[:vector {:max 2} [:int {:min 0 :max 2}]]` for a finite state field `:xs`. Its read is `[:get [:var :state] :xs]`; in a refinement the program variable is `[:var :xs]`. Wrap vector literals in `[:literal [0 2]]` because a bare vector is an application.

| Expr | Meaning |
| --- | --- |
| `[:count xs]` | Length of a sequence |
| `[:nth xs i]` | Element at zero-based integer index `i` |
| `[:every [:x xs] p]` | `p` for all elements, read as `[:var :x]` |
| `[:some [:x xs] p]` | `p` for at least one element |
| `[:every [:k lo hi] p]`, `[:some [:k lo hi] p]` | As above over integers `lo <= k < hi` |

The keyword binder must not be an operator. It scopes only the body, not the source or bounds. Substitution, including the inductive successor rewrite, is simultaneous and capture-avoiding. Quantifiers stop at the first decisive Boolean (`false` for every, `true` for some). Otherwise a `nil` body leaves the result undecided. On an empty sequence or range every is true and some is false. In the evaluator, a non-sequence, non-integer bound or index, or out-of-range index returns a typed fault. Both Clojure emitters throw `ExceptionInfo` with the evaluator's fault data rather than coercing the operand. Both write `:and` and `:or` as plain Clojure where no operand can be nil, and otherwise preserve `nil` through Boolean folds; both search sequence elements by equality (`[:in x xs]`), including `false` and `nil`. Literal data, including quoted lists, is not executed.

## Cost and evidence

An enumerable vector needs an explicit maximum length and a finite scalar alphabet. For alphabet size `a`, the number of vectors is the sum of `a^k` over the declared lengths, starting at zero unless `:min` is given. Boolean vectors through length 0, 1, 2, 3 and 4 give **1, 3, 7, 15 and 31** values. Other state fields multiply this cost. Enumeration refuses over 10,000 values or a maximum length above 10,000; it does not sample or truncate. The expression evaluator itself has no schema and expects finite inputs.

TLA+ uses `Len`, one-based indexing, and quantification over tuple indices (or over the half-open range translated to an inclusive interval). For membership, it projects tuple elements into a set. This works for literal sequences, substituted input values, and state fields declared as vectors; a dynamic RHS with no known representation is refused. `:count` takes the same sources, sequences only, and refuses any other as `:unsupported-count-source`: TLC's `Len` also accepts a string, where the evaluator faults. TLA+ does not model Expr's undecided `nil`: a `nil` literal, element, or substituted input is refused, never dropped. Keywords are encoded with their leading colon and full namespace; string values use a separate `s:` prefix. TLC checks the finite model, not arbitrary sequences. A TLA+ refusal emits no model for the module. With `:tla` enabled, the proof bundle and gate report the refusal without changing independent Recife or kernel evidence.

`:state` and `:input` are reserved binder roots in this lowering. Full machine emission also rejects field identifiers `expr_q` followed by digits, even without a quantifier, to avoid collision with generated binders. A module that uses `Len` extends `Sequences`, so it also rejects the fields `Seq`, `Len`, `Append`, `Head`, `Tail`, `SubSeq` and `SelectSeq`. An explicit state slice with a field declared `:any` opts out of the declared vector-length check; it does not give TLA+ a vector declaration or make the `:any` schema enumerable.

Ansatz has no sequence sort here. Literal sequence counts and in-range literal indices expand statically; literal quantifiers become conjunctions/disjunctions after substitution. A bound index can thus become static inside its instance. Expansion shares a budget of 64 instances across the expression, including nested quantifiers. The expanded proposition must still pass all existing kernel checks. Dynamic sources, indices or range bounds, invalid indices and excessive expansions are refused, not axiomatized. An empty static range is an exception only for its unreachable body: `[:every [:k 0 0] ...]` expands to true even if that body would be unsupported when reached.

See `test/hive_domain/expr_collection_test.clj`, `prefix-sum`: the loop accumulates the first `i` elements. Two guarded summands describe the prefix for the declared maximum of two; a range quantifier checks the visited elements. The six side conditions are checked on their full finite products (13, 195, 195, 195, 195 and 585 valuations); the generated function has **tested** stamps, not a universal proof. TLC and Ansatz separately check concrete prefixes of `[0 2]`. Mutating the quantified comparison from `>= 0` to `> 0` fails as soon as the prefix includes zero.
