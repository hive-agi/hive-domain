# Domain exits

A machine declares a finite state domain: `:state-domain`, or a state schema
small enough to enumerate. A step is the pair of a transition's guard holding at
a state and one of its input-domain elements. A step **leaves the domain** when
its next state is not a declared state.

`hive-domain.transition/step` answers `nil` for such a step, so the guard that
takes effect can be stronger than the declared one and the step is invisible to
an evaluator: no successor, and `nil` counted as a move, so no dead end either.
Only a model check or a proof would see it.

## The rule

`hive-domain.core/check` refuses a machine whose enabled step leaves the finite
state domain, when that step starts from a state reachable from `:initial`
through steps that stay in the domain. The refusal is

```clojure
{:kind :machine
 :subject [<machine-id> :transition <transition-id>]
 :reason :enabled-transition-leaves-finite-state-domain
 :state <starting state> :input <input> :next <next state>}
```

`:valid?` is false, and `validate!` and `compile-domain` throw it. It is the
step the TLA+ `StaysInDomain` invariant and the recife
`hive-domain-stays-in-domain` invariant report.

From a state that is not reachable the same step stays data, not a refusal:
`check` counts such pairs per transition under `:machines <id>
:implicitly-disabled`, and `hive-domain.transition/domain-exits` lists the exits
from every declared state.

## A machine with no finite state domain

A machine with neither `:state-domain` nor an enumerable state schema is not
judged by this row, because there is nothing to compare a next state against.
The rows that enumerate states skip it and say so under `:bounded-checks`; the
rule returns as soon as the machine carries a domain.

## Plain Clojure checkers

`hive-domain.deadlock/successors` still drops the `nil` of an out-of-domain
step, and `hive-domain.deadlock/moves-on?` still counts it as a move. A consumer
that runs no model check and no proof therefore needs this row; a consumer that
runs `prove` gets the same verdict from the kernel and from TLC.

## Fixing a refused machine

Two ways, by which side is wrong:

- The domain is right and the step should stay inside it: bound the step with a
  guard, so the edge of the domain has no successor. In the fixture below
  `[:< level 1]` stops `bump` at level 1 and the machine is valid.
- The step is right and the domain is too narrow: widen the state type (or the
  `:state-domain`) so the next state is a declared state, and move the
  invariant down if the new state breaks it.

The example is the `leaving` fixture of
`test/hive_domain/check_machine_exits_test.clj`: the type admits level 2, the
domain stops at level 1, and `bump` writes `level + 1` from level 1.

```clojure
:types {:m/state {:schema [:map {:closed true} [:level [:int {:min 0 :max 2}]]]}
        :m/input {:schema [:map {:closed true} [:go :boolean]]}}
:machines {:m/machine
           {:initial {:level 0}
            :state-domain [{:level 0} {:level 1}]   ; level 2 is in the type only
            :transitions {:m/bump {..., :guard true       ; enabled at level 1
                                   :updates {:level [:+ level 1]}}}}}  ; -> level 2
```

`check` refuses it with `:state {:level 1}`, `:input {:go true}`,
`:next {:level 2}`. With `:guard [:< level 1]` it is valid.
