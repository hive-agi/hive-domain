// -*- mode: Bluespec; -*-

/// Smallest model that exercises the CI toolchain: a counter that climbs from
/// zero to MAX and then sticks. Nothing here is a domain model; it exists so
/// `quint typecheck` and `quint verify` have something bounded and fast, and
/// so the job can assert a counterexample exit status as well as a green one.
///
/// `invBounds` holds on every reachable state. `invNeverTwo` is violated as
/// soon as the counter reaches 2.
module counter {
  /// Small on purpose: the whole state space is MAX + 1 states.
  pure val MAX = 4

  var n: int

  action init = n == 0
  action step = all { n < MAX, n' = n + 1 }

  /// Holds: the counter never leaves [0, MAX].
  val invBounds = and { n >= 0, n <= MAX }

  /// Violated at n = 2: the counter really does reach 2 on the way up.
  val invNeverTwo = n != 2
}
