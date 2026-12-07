module

public import Mathlib.RingTheory.RingHom.LocallyStandardSmooth

/-!
# Standard smoothness criterion for étale ring homomorphisms
-/

@[expose] public section

universe u

namespace RingHom

/-- A commutative ring homomorphism is étale exactly when it is standard smooth of relative
dimension zero. -/
@[deprecated RingHom.etale_iff_isStandardSmoothOfRelativeDimension_zero
  (since := "2026-11-19")]
theorem etale_iff_standardSmooth_zero {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) :
    f.Etale ↔ RingHom.IsStandardSmoothOfRelativeDimension 0 f :=
  RingHom.etale_iff_isStandardSmoothOfRelativeDimension_zero

end RingHom
