module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.RingTheory.KrullDimension.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DualizingModule
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.IdealSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.InternalHom.AffineComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Dualizing
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Resolution.Minimal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Koszul.PrincipalOpen
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Noetherian
public import ReasLib.RingTheory.Normal.Local
public import ReasLib.RingTheory.Normal.Nagata
public import ReasLib.RingTheory.Normal.RationalSingularity

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.RingedSpace.ModuleDerived
open AlgebraicGeometry.Scheme.Hom.NormalizedDualizingComplex
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

-- Project the properness supplied by a resolution directly. The scoped property
-- instance also serves facades that already open the AlgebraicGeometry scope.
scoped instance resolutionFiniteType {X Y : Scheme.{u}} [IsNoetherian Y] [IsIntegral Y]
    (f : X ⟶ Y) [h : IsResolution f] : Scheme.Hom.FiniteType f := by
  letI : UniversallyClosed f := h.toIsModification.toIsProper.toUniversallyClosed
  exact
    { toLocallyOfFiniteType := h.toIsModification.toIsProper.toLocallyOfFiniteType
      toQuasiCompact :=
        { isCompact_preimage := fun U hU hUc ↦
            (Scheme.Hom.isProperMap f).isCompact_preimage hUc } }

end AlgebraicGeometry

namespace IsRationalSingularity

/-- A dualizing module represented by an effective exceptional Cartier divisor on a resolution
of a two-dimensional normal local Nagata domain implies a rational singularity. -/
theorem ofExceptionalDualizingModule
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A] [IsDomain A]
    [IsNormalRing A] [NagataRing A] (h_dimension : ringKrullDim A = 2)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A)) [IsResolution f]
    (ωA : ModuleCat.{u} A) (hωA : ModuleCat.IsDualizingModule ωA)
    (ωX : X.Modules)
    (hωX : @Scheme.IsDualizingModule X
      (Scheme.Hom.FiniteType.isNoetherian f).toIsLocallyNoetherian ωX)
    (h_relative : @ProperRelativeTo (Spec (CommRingCat.of A)) X inferInstance
      (Scheme.Hom.FiniteType.isNoetherian f) f inferInstance
      ((AlgebraicGeometry.RingedSpace.ModuleDerived.Koszul.affineDerivedTilde A).obj
        ((ModuleCat.single0 ωA)⟦(2 : ℤ)⟧))
      (((DerivedCategory.singleFunctor X.Modules 0).obj ωX)⟦(2 : ℤ)⟧))
    (E : X.IdealSheafData) [IsEffectiveCartierDivisor E.subschemeι]
    (hE_support : (E.support : Set X) ⊆
      Set.range (f.fiberι (IsLocalRing.closedPoint A)))
    (hωX_iso : IsIsomorphic ωX E.associatedSheaf) :
    IsRationalSingularity A := sorry

/-- On a minimal resolution, an effective exceptional Cartier divisor representing the dualizing
module is the zero divisor. -/
theorem effectiveDivisor_eq_zero_of_minimal
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A] [IsDomain A]
    [IsNormalRing A] [NagataRing A] (h_dimension : ringKrullDim A = 2)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A)) [IsResolution f]
    (ωA : ModuleCat.{u} A) (hωA : ModuleCat.IsDualizingModule ωA)
    (ωX : X.Modules)
    (hωX : @Scheme.IsDualizingModule X
      (Scheme.Hom.FiniteType.isNoetherian f).toIsLocallyNoetherian ωX)
    (h_relative : @ProperRelativeTo (Spec (CommRingCat.of A)) X inferInstance
      (Scheme.Hom.FiniteType.isNoetherian f) f inferInstance
      ((AlgebraicGeometry.RingedSpace.ModuleDerived.Koszul.affineDerivedTilde A).obj
        ((ModuleCat.single0 ωA)⟦(2 : ℤ)⟧))
      (((DerivedCategory.singleFunctor X.Modules 0).obj ωX)⟦(2 : ℤ)⟧))
    (E : X.IdealSheafData) [IsEffectiveCartierDivisor E.subschemeι]
    (hE_support : (E.support : Set X) ⊆
      Set.range (f.fiberι (IsLocalRing.closedPoint A)))
    (hωX_iso : IsIsomorphic ωX E.associatedSheaf)
    (h_minimal : AlgebraicGeometry.IsMinimalResolution f) :
    E = (⊤ : X.IdealSheafData) := sorry

end IsRationalSingularity
