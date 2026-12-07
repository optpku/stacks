module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

@[expose] public section

/-!
# Finite neighborhoods from finite fibers

This module gives a criterion for a proper morphism to become finite over an open neighborhood.
-/

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- Compatibility alias for the mathlib theorem with the historical `Scheme.Hom` name. -/
alias exists_isFinite_morphismRestrict_of_finite_preimage_singleton :=
  AlgebraicGeometry.exists_isFinite_morphismRestrict_of_finite_preimage_singleton

end AlgebraicGeometry.Scheme.Hom
