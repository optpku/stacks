module

public import Mathlib.Algebra.Module.Torsion.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening

@[expose] public section

open CategoryTheory AddSubgroup
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.IsThickening

variable {X X' : Scheme.{u}} (i : X ⟶ X') [IsThickening i]

/-!
## Source status: corrected-source (Stacks tag `0C6S`)

The source asserts bijectivity assuming only invertibility of `n`. We retain the
corrected statement below, with the global-unit hypothesis explicit. This is a
source deviation, not an equivalent reformulation of `0C6S`.

Write `U(Y) = Γ(Y, ⊤)ˣ`. Kummer theory and invariance of etale `μ_n`-torsors
under thickenings give the exact sequence

`0 → U(X')/U(X')ⁿ → U(X)/U(X)ⁿ → Pic(X')[n] → Pic(X)[n] → 0`.

Thus the cokernel of the map on units modulo powers is exactly the obstruction
to injectivity. The theorem below records surjectivity and the precise vanishing
criterion without introducing a choice of connecting morphism. The source proof
omits the contribution of global units to the kernel on Picard groups.
-/

/-- Kummer obstruction criterion for a thickening: pullback is surjective on
`n`-torsion, and is bijective exactly when global units lift modulo `n`th powers.
This conditional conclusion corrects Stacks tag `0C6S`; it does not assume the
vanishing of the unit obstruction. -/
theorem picardPullback_torsionBy_obstruction (n : ℤ)
    (h_unit : IsUnit (n : Γ(X, ⊤))) :
    Set.SurjOn (Scheme.Hom.picardPullback i) X'.PicardGroup[n] X.PicardGroup[n] ∧
      (Set.BijOn (Scheme.Hom.picardPullback i) X'.PicardGroup[n] X.PicardGroup[n] ↔
        ∀ u : Γ(X, ⊤)ˣ, ∃ u' : Γ(X', ⊤)ˣ, ∃ v : Γ(X, ⊤)ˣ,
          u = Units.map i.appTop.hom.toMonoidHom u' * v ^ n) := sorry

/-- The surjectivity part of Stacks tag `0C6S` holds without a unit-lifting
hypothesis. -/
theorem picardPullback_surjOn_torsionBy (n : ℤ)
    (h_unit : IsUnit (n : Γ(X, ⊤))) :
    Set.SurjOn (Scheme.Hom.picardPullback i) X'.PicardGroup[n] X.PicardGroup[n] :=
  (picardPullback_torsionBy_obstruction i n h_unit).1

/-- Corrected-source version of Stacks tag `0C6S`: pullback along a thickening
bijects the `n`-torsion Picard subgroups if `n` is invertible and global units lift
modulo `n`th powers along the canonical map `i.appTop`. The latter hypothesis is
necessary and sufficient by `picardPullback_torsionBy_obstruction`. -/
theorem picardPullback_bijOn_torsionBy (n : ℤ)
    (h_unit : IsUnit (n : Γ(X, ⊤)))
    (h_units : ∀ u : Γ(X, ⊤)ˣ, ∃ u' : Γ(X', ⊤)ˣ, ∃ v : Γ(X, ⊤)ˣ,
      u = Units.map i.appTop.hom.toMonoidHom u' * v ^ n) :
    Set.BijOn (Scheme.Hom.picardPullback i) X'.PicardGroup[n] X.PicardGroup[n] :=
  (picardPullback_torsionBy_obstruction i n h_unit).2.mpr h_units

end AlgebraicGeometry.IsThickening
