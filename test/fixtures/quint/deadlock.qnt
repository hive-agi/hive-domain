/// Fixture that DEADLOCKS: the only action needs `value < 3`, so from the
/// initial state 0 the first step is enabled, but once `value` reaches 3
/// nothing is enabled and TLC's trace stops with a deadlock.
///
/// `bounded` still holds on every reachable state, so `verify --invariant
/// bounded` is green and says nothing about the deadlock: Quint has no
/// deadlock check on the TLC path.
module deadlock {
  var value: int

  action init = all {
    value' = 0,
  }

  action step = all {
    value < 3,
    value' = value + 1,
  }

  val bounded = value <= 3
}
