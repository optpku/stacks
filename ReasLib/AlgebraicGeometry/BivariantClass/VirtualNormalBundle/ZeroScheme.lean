module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.VirtualNormalBundle.ZeroScheme
public import ReasLib.AlgebraicGeometry.BivariantClass.ZeroScheme
public import ReasLib.AlgebraicGeometry.BivariantClass.VirtualNormalBundle.ClosedImmersion

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle

/-- The Gysin bivariant class of the zero scheme of a section of an invertible module
equals the degree-one virtual-normal class associated to the pulled-back module. -/
theorem gysin_eq_ofZeroScheme
    {S : Scheme.{u}} [UniversallyCatenary S]
    (δ : S → ℤ) [IsDimensionFunction δ]
    (X : Over S) [LocallyOfFiniteType X.hom]
    (ℒ : X.left.Modules) [Scheme.Modules.Invertible ℒ] (s : ℒ.sections)
    (D : ClosedDeformation (zeroSchemeι ℒ s ≫ X.hom) X.hom
      (zeroSchemeι ℒ s) rfl (ofZeroScheme ℒ s)) :
    BivariantClass.gysin δ X ℒ s =
      globalClassOfRankWithDeformation δ (zeroSchemeι ℒ s ≫ X.hom) X.hom (zeroSchemeι ℒ s) rfl
        (ofZeroScheme ℒ s) D 1 := sorry

/-- The zero-section Gysin class equals the canonical degree-one class. -/
theorem canonicalGysin_eq_ofZeroScheme
    {S : Scheme.{u}} [UniversallyCatenary S]
    (δ : S → ℤ) [IsDimensionFunction δ]
    (X : Over S) [LocallyOfFiniteType X.hom]
    (ℒ : X.left.Modules) [Scheme.Modules.Invertible ℒ] (s : ℒ.sections)
    :
    BivariantClass.gysin δ X ℒ s =
      globalClassOfRank δ (zeroSchemeι ℒ s ≫ X.hom) X.hom
        (zeroSchemeι ℒ s) rfl (ofZeroScheme ℒ s) 1 := by
  exact gysin_eq_ofZeroScheme δ X ℒ s
    (ClosedDeformation.canonicalClosedDeformation (zeroSchemeι ℒ s ≫ X.hom) X.hom
      (zeroSchemeι ℒ s) rfl (ofZeroScheme ℒ s))

end AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle
