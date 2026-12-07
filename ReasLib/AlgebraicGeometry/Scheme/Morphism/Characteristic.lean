module

public import ReasLib.AlgebraicGeometry.Scheme.Characteristic.Prime

/-!
# Characteristic along scheme morphisms

This leaf records that a natural number vanishing on the target scheme also
vanishes on the source of a scheme morphism.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A morphism to a scheme of characteristic `p` gives its source scheme characteristic `p`. -/
theorem isCharP_of_target {p : ℕ} {X S : Scheme.{u}} (f : X ⟶ S)
    [Scheme.IsCharP S p] : Scheme.IsCharP X p where
  cast_eq_zero U := by
    let g := f.appTop ≫ X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
    rw [← map_natCast g.hom p, Scheme.IsCharP.cast_eq_zero (X := S) ⊤, map_zero]

end AlgebraicGeometry.Scheme.Hom
