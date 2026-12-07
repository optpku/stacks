module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale

@[expose] public section

universe u

namespace AlgebraicGeometry

namespace Scheme.Hom

/-- A morphism of schemes is étale exactly when it is smooth of relative dimension zero. -/
alias etale_iff_smoothOfRelativeDimension_zero := Etale.iff_smoothOfRelativeDimension_zero

end Scheme.Hom

end AlgebraicGeometry
