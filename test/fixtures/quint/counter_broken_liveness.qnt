/// Fixture with a broken liveness property: the counter tops out at 3, so
/// `eventually(value == 9)` is false and TLC must report a stuttering
/// counterexample. Everything else matches counter_behaviour.qnt.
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

  temporal settles = weakFair(advance, value) implies eventually(value == 9)
}
