module

public import Mathlib.AlgebraicGeometry.Pullbacks

@[expose] public section

namespace AlgebraicGeometry.Scheme.Pullback

/-- Compatibility alias for the general categorical pullback API. -/
@[deprecated CategoryTheory.IsPullback.of_hasPullback (since := "2026-11-20")]
alias isPullback := CategoryTheory.IsPullback.of_hasPullback

end AlgebraicGeometry.Scheme.Pullback
