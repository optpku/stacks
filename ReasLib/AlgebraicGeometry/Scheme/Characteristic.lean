module

public import Mathlib.AlgebraicGeometry.Scheme

/-!
# Characteristic of scheme sections

This leaf records the vanishing of the characteristic in sections of affine schemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- If a commutative ring has characteristic `p`, then `p` vanishes in the section ring
on every open of its spectrum. The section ring need not have exact characteristic `p`:
in particular, the section ring on the empty open is the zero ring. -/
theorem charP_opens_spec (R : Type u) [CommRing R] (p : ℕ) [CharP R p] :
    ∀ U : (Spec (CommRingCat.of R)).Opens, (p : Γ(Spec (CommRingCat.of R), U)) = 0 := by
  intro U
  let f := ((ΓSpecIso (CommRingCat.of R)).inv ≫
    (Spec (CommRingCat.of R)).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom
  simpa only [map_natCast, map_zero] using congrArg f (CharP.cast_eq_zero R p)

end AlgebraicGeometry.Scheme
