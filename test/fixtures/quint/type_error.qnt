/// Fixture with a deliberate type error: `value` is an int and `bounded`
/// compares it with a string, so `quint typecheck` refuses the module before
/// any check can run.
module broken {
  var value: int

  action init = all {
    value' = 0,
  }

  action step = all {
    value' = value + 1,
  }

  val bounded = value <= "three"
}
