# API rationale: Lemma 10.60.13

The chapter names use `add_one` and orient the equality as `dim R = dim (R/(x)) + 1`.  They are
kept as deprecated bridges because four downstream files currently call the equality directly.
The ReasLib owner instead follows Mathlib's `succ` naming and the established orientation
`dim (R/(x)) + 1 = dim R`.

The source's maximal-ideal hypothesis is a local-ring presentation of the more general condition
`x ∈ Ring.jacobson R`.  ReasLib therefore owns the Jacobson-radical theorem first, then exposes a
short local specialization.  Minimal-prime avoidance is also split into its own one-sided bound;
that direction requires neither Noetherianity nor locality and is useful independently of the
equality case.
