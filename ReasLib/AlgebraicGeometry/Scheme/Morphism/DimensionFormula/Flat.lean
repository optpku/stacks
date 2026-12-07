module

import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DeltaDimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension.FiniteType

/-!
# Dimension formulas for flat morphisms

This file records dimension formulas for inverse images under flat morphisms of constant
relative dimension.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom.DimensionFormula

/-- A flat morphism sends a point of codimension at most one to a point of
codimension at most one. This only uses lifting of generalizations, so no
Noetherian, finite-type, or relative-dimension hypothesis is needed. -/
theorem coheight_image_le_one
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    (x : X) (hx : Order.coheight x ≤ 1) :
    Order.coheight (f x) ≤ 1 := by
  refine (Order.coheight_le_coe_iff (n := 1)).mpr ?_
  intro y hy
  obtain ⟨z, hz, hfz⟩ := Flat.generalizingMap f hy.le
  have hxz : x < z := by
    refine lt_iff_le_not_ge.mpr ⟨hz, ?_⟩
    intro hzx
    exact hy.not_ge (by
      simpa only [hfz] using f.continuous.specialization_monotone hzx)
  have hzmax : IsMax z := Order.coheight_eq_zero.mp
    (Order.lt_one_iff.mp ((Order.coheight_le_coe_iff (n := 1)).mp hx z hxz))
  have hymax : IsMax y := by
    intro y' hyy'
    change y' ⤳ y at hyy'
    have hspec : y' ⤳ f z := by rw [hfz]; exact hyy'
    obtain ⟨z', hzz', hfz'⟩ := Flat.generalizingMap f hspec
    simpa only [hfz, hfz'] using f.continuous.specialization_monotone (hzmax hzz')
  rw [Order.coheight_eq_zero.mpr hymax]
  exact zero_lt_one

/-- The two image branches needed for flat pullback of principal divisors:
a codimension-one point maps either to the generic point of the irreducible
target or to a codimension-one point. In particular this applies under the
original hypotheses of `AlgebraicCycle.flatPullback_principal`. -/
theorem image_eq_genericPoint_or_coheight_eq_one
    {X Y : Scheme.{u}} [IrreducibleSpace Y] (f : X ⟶ Y) [Flat f]
    (x : X) (hx : Order.coheight x = 1) :
    f x = genericPoint Y ∨ Order.coheight (f x) = 1 := by
  rcases Order.le_one_iff.mp (coheight_image_le_one f x hx.le) with h | h
  · have hspec : f x ⤳ genericPoint Y :=
      (Order.coheight_eq_zero.mp h) (genericPoint_specializes (f x))
    exact Or.inl (hspec.antisymm (genericPoint_specializes (f x))).eq
  · exact Or.inr h

/-- In the nongeneric image branch, a codimension-one point under a flat
morphism to an irreducible scheme has codimension-one image. -/
theorem coheight_image_eq_one_of_ne_genericPoint
    {X Y : Scheme.{u}} [IrreducibleSpace Y] (f : X ⟶ Y) [Flat f]
    (x : X) (hx : Order.coheight x = 1) (hy : f x ≠ genericPoint Y) :
    Order.coheight (f x) = 1 :=
  (image_eq_genericPoint_or_coheight_eq_one f x hx).resolve_left hy

/-- Every irreducible component of the inverse image of an irreducible closed subset under a
flat morphism of constant relative dimension dominates that subset. -/
theorem componentOfPreimageMapsTo
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X Y : Over S) [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (r : ℕ) [Flat f.left] [RelativeDimension f.left r]
    (Z : IrreducibleCloseds Y.left) (Z' : IrreducibleCloseds X.left)
    (hZ' : Maximal (fun W : IrreducibleCloseds X.left ↦
      (W : Set X.left) ⊆ f.left ⁻¹' (Z : Set Y.left)) Z') :
    IrreducibleCloseds.map f.left f.left.continuous Z' = Z := sorry

/-- Every irreducible component of the inverse image of an irreducible closed subset under a
flat morphism of relative dimension `r` has `δ`-dimension shifted by `r`. -/
theorem componentOfPreimageDeltaDimension
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X Y : Over S) [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (r : ℕ) [Flat f.left] [RelativeDimension f.left r]
    (Z : IrreducibleCloseds Y.left) (Z' : IrreducibleCloseds X.left)
    (hZ' : Maximal (fun W : IrreducibleCloseds X.left ↦
      (W : Set X.left) ⊆ f.left ⁻¹' (Z : Set Y.left)) Z') :
    X.hom.deltaDimension δ Z' = Y.hom.deltaDimension δ Z + (r : ℤ) := sorry

/-- For a flat morphism of relative dimension `r`, the `δ`-dimension of a nonempty
closed inverse image equals the `δ`-dimension of the closure of the intersection of
the closed subset with the morphism's range, plus `r`. -/
theorem closedPreimageDeltaDimension
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X Y : Over S) [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (r : ℕ) [Flat f.left] [RelativeDimension f.left r]
    (Z : Closeds Y.left) (hZ : Nonempty (Z.preimage f.left.continuous)) :
    X.hom.closedSubschemeDeltaDimension δ
        (IdealSheafData.vanishingIdeal (Z.preimage f.left.continuous)) =
      Y.hom.closedSubschemeDeltaDimension δ
        (IdealSheafData.vanishingIdeal (Closeds.closure ((Z : Set Y.left) ∩ Set.range f.left))) +
        (r : EInt) := sorry

/-- For a flat morphism of relative dimension `r`, the `δ`-dimension of a nonempty
closed inverse image is at most the `δ`-dimension of the closed subset plus `r`. -/
theorem closedPreimageDeltaDimension_le
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X Y : Over S) [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (r : ℕ) [Flat f.left] [RelativeDimension f.left r]
    (Z : Closeds Y.left) (hZ : Nonempty (Z.preimage f.left.continuous)) :
    X.hom.closedSubschemeDeltaDimension δ
        (IdealSheafData.vanishingIdeal (Z.preimage f.left.continuous)) ≤
      Y.hom.closedSubschemeDeltaDimension δ (IdealSheafData.vanishingIdeal Z) +
        (r : EInt) := sorry

/-- A surjective flat morphism of relative dimension `r` shifts the `δ`-dimension
of a closed subset with nonempty inverse image by `r`. -/
theorem closedPreimageDeltaDimension_of_surjective
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X Y : Over S) [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (r : ℕ) [Flat f.left] [RelativeDimension f.left r] [Surjective f.left]
    (Z : Closeds Y.left) (hZ : Nonempty (Z.preimage f.left.continuous)) :
    X.hom.closedSubschemeDeltaDimension δ
        (IdealSheafData.vanishingIdeal (Z.preimage f.left.continuous)) =
      Y.hom.closedSubschemeDeltaDimension δ (IdealSheafData.vanishingIdeal Z) +
        (r : EInt) := sorry

end AlgebraicGeometry.Scheme.Hom.DimensionFormula
