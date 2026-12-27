/// Fixture behaviour model for the Quint checker: a counter that climbs from
/// zero to the bound of 3 and then stays there.
///
/// `bounded` holds on every reachable state; `tooLow` is false on the initial
/// state, so TLC reports a violation; `settles` is a liveness property that
/// holds once the single action is treated as weakly fair.
///
/// `advance` rather than `next`: Quint reserves the name `next`.
module counter {
  var value: int

  action init = all {
    value' = 0,
  }

  action step = all {
    value < 3,
    value' = value + 1,
  }

  action stay = all {
    value == 3,
    value' = value,
  }

  action advance = any {
    step,
    stay,
  }

  val bounded = value <= 3

  val tooLow = value < 2

  temporal settles = weakFair(advance, value) implies eventually(value == 3)
}
